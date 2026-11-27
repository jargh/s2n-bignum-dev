(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_supported_versions_send_spec.ml: the   *)
(* two bytes of the version, computed by the multiplication by 0xcccccccd    *)
(* that divides by 10 (UMULL and UBFX or LSR, then the remainder by ADD and  *)
(* SUB), and the two calls of s2n_stuffer_write_uint8, with the return of -1 *)
(* after the first one if it fails and the sign of the result of the second  *)
(* one.                                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_supported_versions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_supported_versions_send"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: chains of zero extensions and a conversion that removes them; the *)
(* value of a byte zero-extended; the two bytes of the version as the code   *)
(* computes them, checked for all 256 values of the byte p; the code of the  *)
(* version as two bytes; the high water mark after the two calls; and two    *)
(* bytes in memory as a list.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_ZX_CONV =
  SIMP_CONV[S2N_SERVER_SUPPORTED_VERSIONS_SEND_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_VAL_ZX = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_DIV10 = prove
 (`!p:byte.
     word_subword (word_subword (word_zx (word_subword
       (word (val p * 3435973837):int64) (35,8):int64):int32) (0,16):int16)
       (0,8):byte =
     word(val p DIV 10)`,
  let lemma = prove
   (`!n. n < 256
         ==> word_subword (word_subword (word_zx (word_subword
               (word (n * 3435973837):int64) (35,8):int64):int32)
               (0,16):int16) (0,8):byte =
             word(n DIV 10)`,
    CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
             WORD_REDUCE_CONV)) in
  GEN_TAC THEN MATCH_MP_TAC lemma THEN
  MP_TAC(ISPEC `p:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_MOD10 = prove
 (`!p:byte.
     word_subword (word_subword (word_sub (word_zx p:int32)
       (word_shl (word_add
          (word_zx (word_ushr (word (val p * 3435973837):int64) 35):int32)
          (word_shl (word_zx (word_ushr (word (val p * 3435973837):int64)
                                        35):int32) 2)) 1))
       (0,16):int16) (0,8):byte =
     word(val p MOD 10)`,
  let lemma = prove
   (`!n. n < 256
         ==> word_subword (word_subword (word_sub (word_zx (word n:byte):int32)
               (word_shl (word_add
                  (word_zx (word_ushr (word (n * 3435973837):int64)
                                      35):int32)
                  (word_shl (word_zx (word_ushr (word (n * 3435973837):int64)
                                                35):int32) 2)) 1))
               (0,16):int16) (0,8):byte =
             word(n MOD 10)`,
    CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
             WORD_REDUCE_CONV)) in
  GEN_TAC THEN MP_TAC(SPEC `val(p:byte)` lemma) THEN REWRITE_TAC[WORD_VAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPEC `p:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_VERSION = prove
 (`!p:byte.
     tls_supported_versions_server
      (word(256 * (val p DIV 10) + val p MOD 10)) =
     [word(val p DIV 10); word(val p MOD 10)]`,
  GEN_TAC THEN
  MP_TAC(ISPEC `p:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  ABBREV_TAC `q = val(p:byte) DIV 10` THEN
  ABBREV_TAC `r = val(p:byte) MOD 10` THEN
  SUBGOAL_THEN `q < 256 /\ r < 256` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["q"; "r"] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`val(p:byte)`; `10`] MOD_LT_EQ) THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_supported_versions_server; tls_u16; tls_uint;
              ARITH_RULE `2 = SUC(SUC 0)`; bytelist_of_num; REVERSE;
              APPEND] THEN
  SUBGOAL_THEN `val(word (256 * q + r):int16) = 256 * q + r` SUBST1_TAC
  THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(256 * q + r) DIV 256 = q /\ (256 * q + r) MOD 256 = r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r:num`;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num`] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]]);;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_MAX = prove
 (`!(h:int32) w.
     w + 2 <= 2 EXP 32
     ==> word(MAX (val(word(MAX (val h) (w + 1)):int32)) ((w + 1) + 1)):int32 =
         word(MAX (val h) (w + 2))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `val(word(MAX (val(h:int32)) (w + 1)):int32) =
                MAX (val h) (w + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32; MAX] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[MAX] THEN ARITH_TAC]);;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_BYTELIST2 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,2)) s =
     [read (memory :> bytes8 a) s;
      read (memory :> bytes8 (word_add a (word 1))) s]`,
  REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; BYTES8_ELEMENT; READ_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The callee is used with the fields of the stuffer in the state *)
(* of the call as its ghost values. The cases of the frame are split first,  *)
(* then that of a NULL address of the first byte, which is substituted.      *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_EXEC in
  let w8 = S2N_SUBROUTINE_SIM_TAC
            (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
             S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  (* The byte u in W1 at the call at step k, from the assumptions         *)
  let utac k u =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`; u,`u:byte`]
                   `read (W1 :> bottom_16 :> bottom_8) s = u`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN
      CONV_TAC(S2N_SERVER_SUPPORTED_VERSIONS_SEND_ZX_CONV THENC
               REWRITE_CONV[S2N_SERVER_SUPPORTED_VERSIONS_SEND_VAL_ZX;
                            ADD_CLAUSES]) THEN
      REWRITE_TAC[S2N_SERVER_SUPPORTED_VERSIONS_SEND_DIV10;
                  S2N_SERVER_SUPPORTED_VERSIONS_SEND_MOD10];
      ALL_TAC] in
  let call k u =
    utac k u THEN
    w8 [`out:int64`; u;
        `read (memory :> bytes64 (out:int64)) s`;
        `read (memory :> bytes32(word_add (out:int64) (word 8))) s`;
        `read (memory :> bytes32(word_add (out:int64) (word 28))) s`;
        `read (memory :> bytes32(word_add (out:int64) (word 32))) s`;
        `read (memory :> bytes8(word_add (out:int64) (word 36))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  let first =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--13) THEN
    call 14 `word(val(p:byte) DIV 10):byte`
  and second =
    ARM_STEPS_TAC ex (16--22) THEN
    call 23 `word(val(p:byte) MOD 10):byte` THEN ARM_STEPS_TAC ex (24--28)
  and finish =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_SERVER_SUPPORTED_VERSIONS_SEND_BYTELIST2;
                S2N_SERVER_SUPPORTED_VERSIONS_SEND_VERSION] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_SIMP_TAC[CONS_11; S2N_SERVER_SUPPORTED_VERSIONS_SEND_MAX] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  let error = ARM_STEPS_TAC ex (15--21) THEN finish in
  (* After the first call, the case of a NULL address of the first byte,  *)
  (* which is substituted, or the second call                             *)
  let rest =
    ASM_CASES_TAC `bdata:int64 = word 0 /\ wc:int32 = word 0` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
                    check (is_cond o concl)) THEN
      error;
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[EQF_INTRO(ASSUME
          `~(bdata:int64 = word 0 /\ wc:int32 = word 0)`)] o
        check (is_cond o concl)) THEN
      ARM_STEPS_TAC ex [15] THEN second THEN finish] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `p:byte`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  (* A NULL stuffer: the error of the first call *)
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [first THEN error; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Not even one byte fits: the error of the first call *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    first THEN error;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(wc:int32) + 1 <= val(bsize:int32) /\ val wc + 1 < 2 EXP 32 /\
    val(word_add wc (word 1):int32) = val wc + 1 /\
    ~(word_add wc (word 1):int32 = word 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `val(word_add wc (word 1):int32) = val wc + 1` ASSUME_TAC
    THENL
     [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32; VAL_WORD_1] THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Only the first byte fits *)
    SUBGOAL_THEN
     `~bit 1 (fl:byte) /\ val(bsize:int32) < (val(wc:int32) + 1) + 1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ALL_TAC] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    first THEN rest;
    ALL_TAC] THEN
  (* Both bytes fit *)
  SUBGOAL_THEN `~(val(bsize:int32) < (val(wc:int32) + 1) + 1) /\
                val wc + 2 <= 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  first THEN rest);;
