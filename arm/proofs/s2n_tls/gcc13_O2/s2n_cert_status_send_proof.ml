(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_cert_status_send_spec.ml: the error report    *)
(* for a NULL connection; otherwise the loads of the pointer to the chain    *)
(* and key, the calls of s2n_stuffer_write_uint8 for the byte 1,             *)
(* s2n_stuffer_write_uint24 for the size and s2n_stuffer_write for the blob  *)
(* of the OCSP response, with the cases of the bytes fitting or not for each *)
(* call (and of a size that is too large for 3 bytes, and of an empty        *)
(* response, for which the last call writes nothing), and the sign of the    *)
(* last result (ASR).                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cert_status_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CSTATUS_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_cert_status_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a read of bytes as the concatenation of two reads, and one byte   *)
(* as a byte list.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CSTATUS_APPEND = prove
 (`!m (a:int64) n s.
     read (memory :> bytelist(a,m + n)) s =
     APPEND (read (memory :> bytelist(a,m)) s)
            (read (memory :> bytelist(word_add a (word m),n)) s)`,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
              APPEND; WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1; ADD_SYM]);;

let S2N_CSTATUS_BYTELIST1 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,1)) s = [read (memory :> bytes8 a) s]`,
  REWRITE_TAC[ONE; READ_COMPONENT_COMPOSE; bytelist_clauses;
              BYTES8_ELEMENT; READ_ELEMENT]);;

(* The high water mark after the writes of 1 and 3 bytes, and after the     *)
(* write of n more bytes: the larger of itself and the new write cursor      *)
(* (the sums do not wrap around as the bytes fit in the blob).               *)

let S2N_CSTATUS_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
  ASM_REWRITE_TAC[DIMINDEX_32]);;

let S2N_CSTATUS_HWM2 = prove
 (`!(hwm:int32) (wc:int32).
     val wc + 4 < 2 EXP 32 /\ val hwm < 2 EXP 32
     ==> word(MAX (val(word(MAX (val hwm) (val wc + 1)):int32))
                  ((val wc + 1) + 3)):int32 =
         word(MAX (val hwm) (val wc + 4))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 1)):int32) =
                MAX (val hwm) (val wc + 1)` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_CSTATUS_VAL_WORD32 THEN REWRITE_TAC[MAX] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAX] THEN ASM_ARITH_TAC);;

let S2N_CSTATUS_HWM3 = prove
 (`!(hwm:int32) (wc:int32) n.
     val wc + 4 + n < 2 EXP 32 /\ val hwm < 2 EXP 32
     ==> word(MAX (val(word(MAX (val(word(MAX (val hwm) (val wc + 1)):int32))
                                ((val wc + 1) + 3)):int32))
                  ((val wc + 4) + n)):int32 =
         word(MAX (val hwm) (val wc + 4 + n))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 1)):int32) =
                MAX (val hwm) (val wc + 1)` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_CSTATUS_VAL_WORD32 THEN REWRITE_TAC[MAX] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(MAX (MAX (val(hwm:int32)) (val(wc:int32) + 1))
                             ((val wc + 1) + 3)):int32) =
                MAX (MAX (val hwm) (val wc + 1)) ((val wc + 1) + 3)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_CSTATUS_VAL_WORD32 THEN REWRITE_TAC[MAX] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAX] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CERT_STATUS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CERT_STATUS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CSTATUS_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` in
  (* The bytes x of the blob as a number, from the assumption of the state  *)
  let bytes_tac =
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
      check (fun th -> is_eq(concl th) && rand(concl th) = `x:byte list`)) in
  (* The arguments in W1 of the callees: the byte 1 and the size           *)
  let w1u8 k =
    let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
    SUBGOAL_THEN
     (subst [s,`s:armstate`] `read (W1 :> bottom_16 :> bottom_8) s = word 1`)
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]
  and w1sz z k =
    let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
    SUBGOAL_THEN (subst [s,`s:armstate`] (mk_eq(`read W1 s`,z)))
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] in
  (* The three calls, for the size z and the bytes x of the blob            *)
  let call1 =
    ARM_STEPS_TAC ex (1--10) THEN w1u8 11 THEN
    sim S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`out:int64`; `word 1:byte`; `bdata:int64`; `bsize:int32`; `wc:int32`;
      `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] 11
  and call2 z =
    ARM_STEPS_TAC ex (12--15) THEN w1sz z 16 THEN
    sim S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`out:int64`; z; `bdata:int64`; `bsize:int32`;
      `word_add wc (word 1):int32`;
      `word(MAX (val(hwm:int32)) (val(wc:int32) + 1)):int32`;
      `fl:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 16
  and call3 z x =
    ARM_STEPS_TAC ex (17--20) THEN
    sim S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`out:int64`; `word_add ck (word 16):int64`; `od:int64`; z;
      `bdata:int64`; `bsize:int32`; `word_add wc (word 4):int32`;
      `word(MAX (val(word(MAX (val(hwm:int32)) (val(wc:int32) + 1)):int32))
                ((val wc + 1) + 3)):int32`;
      `fl:byte`; x; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 21 in
  let start = preserve THEN ENSURES_INIT_TAC "s0" THEN
              S2N_PCREL_MEMORY_TAC THEN bytes_tac in
  let finish = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
               TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
               TRY(CONV_TAC WORD_RULE THEN NO_TAC) in
  (* The frame region of the bytes after the cursor has a symbolic length:  *)
  (* abbreviate it, with the number k of bytes that the callees wrote       *)
  let abbrev_m k =
    ABBREV_TAC `m = val(bsize:int32) - val(wc:int32)` THEN
    SUBGOAL_THEN (mk_comb(mk_comb(`(<=):num->num->bool`,k),`m:num`))
    ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_ARITH_TAC; ALL_TAC] in
  (* The facts about the cursors of a path in which the first call fits    *)
  let fits1 =
    SUBGOAL_THEN `val(word_add wc (word 1):int32) = val(wc:int32) + 1`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(wc:int32) + 1 <= val(bsize:int32)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC]
  and fits4 =
    SUBGOAL_THEN `val(word_add wc (word 4):int32) = val(wc:int32) + 4`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `ck:int64`; `od:int64`;
    `sz:int32`; `x:byte list`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL connection: the error report *)
    preserve THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(out:int64) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The first byte does not fit *)
    SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    start THEN call1 THEN ARM_STEPS_TAC ex (12--17) THEN finish;
    ALL_TAC] THEN
  ASM_CASES_TAC `2 EXP 24 <= val(sz:int32)` THEN ASM_REWRITE_TAC[] THENL
   [(* The size is too large for 3 bytes *)
    SUBGOAL_THEN `~(val(sz:int32) < 2 EXP 24)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    fits1 THEN
    start THEN call1 THEN call2 `sz:int32` THEN ARM_STEPS_TAC ex (17--22) THEN
    abbrev_m `1` THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(sz:int32) < 2 EXP 24` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  fits1 THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 4 + val(sz:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The length or the blob does not fit *)
    SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 4` THENL
     [SUBGOAL_THEN `val(bsize:int32) < (val(wc:int32) + 1) + 3`
      ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      start THEN call1 THEN call2 `sz:int32` THEN
      ARM_STEPS_TAC ex (17--22) THEN abbrev_m `1` THEN finish;
      fits4 THEN
      SUBGOAL_THEN `val(wc:int32) + 4 <= val(bsize:int32) /\
                    ~(val(bsize:int32) < (val(wc:int32) + 1) + 3) /\
                    val(bsize:int32) < (val(wc:int32) + 4) + val(sz:int32)`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(sz:int32 = word 0)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC
         `val(bsize:int32) < (val(wc:int32) + 4) + val(word 0:int32)` THEN
        REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(od:int64 = word 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      start THEN call1 THEN call2 `sz:int32` THEN
      call3 `sz:int32` `num_of_bytelist(x:byte list)` THEN
      ARM_STEPS_TAC ex (22--25) THEN abbrev_m `4` THEN finish];
    ALL_TAC] THEN
  fits4 THEN
  SUBGOAL_THEN `val(wc:int32) + 4 <= val(bsize:int32) /\
                ~(val(bsize:int32) < (val(wc:int32) + 1) + 3) /\
                ~(val(bsize:int32) < (val(wc:int32) + 4) + val(sz:int32))`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `sz:int32 = word 0` THENL
   [(* An empty response: the last call writes nothing *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES]) THEN
    REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN
    SUBGOAL_THEN `val(word 0:int32) < 2 EXP 24 /\
                  ~(2 EXP 24 <= val(word 0:int32))` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
    start THEN call1 THEN call2 `word 0:int32` THEN
    call3 `word 0:int32` `read (memory :> bytes(od,val(word 0:int32))) s` THEN
    ARM_STEPS_TAC ex (22--25) THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
           CONV_TAC WORD_RULE THEN NO_TAC;
           MATCH_MP_TAC S2N_CSTATUS_HWM2 THEN
           MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
           REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
           (* The 4 bytes of the data for an empty response *)
           FIRST_X_ASSUM(SUBST_ALL_TAC o REWRITE_RULE[LENGTH_EQ_NIL] o
             check (fun th -> concl th = `LENGTH(x:byte list) = 0`)) THEN
           MP_TAC(SPECL [`1`; `word_add bdata (word(val(wc:int32))):int64`;
                         `3`; `s25:armstate`] S2N_CSTATUS_APPEND) THEN
           CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
           REWRITE_TAC[s2n_cert_status_data_gcc13_O2; tls_vector; LENGTH;
                       APPEND_NIL; S2N_CSTATUS_BYTELIST1; GSYM WORD_ADD_ASSOC;
                       GSYM WORD_ADD] THEN
           ASM_REWRITE_TAC[CONS_11; APPEND; VAL_WORD_0]];
    (* The bytes fit and are not empty *)
    SUBGOAL_THEN `~(od:int64 = word 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    start THEN call1 THEN call2 `sz:int32` THEN
    call3 `sz:int32` `num_of_bytelist(x:byte list)` THEN
    ARM_STEPS_TAC ex (22--25) THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE;
      MATCH_MP_TAC S2N_CSTATUS_HWM3 THEN
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
      REWRITE_TAC[s2n_cert_status_data_gcc13_O2; tls_vector;
                  ARITH_RULE `4 + val(sz:int32) = 1 + (3 + val sz)`] THEN
      REWRITE_TAC[SPEC `1` S2N_CSTATUS_APPEND] THEN
      REWRITE_TAC[SPEC `3` S2N_CSTATUS_APPEND] THEN
      REWRITE_TAC[S2N_CSTATUS_BYTELIST1; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                  ARITH_RULE `val(wc:int32) + 1 + 3 = val wc + 4`] THEN
      ASM_REWRITE_TAC[CONS_11; APPEND] THEN
      AP_TERM_TAC THEN
      ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[];
      CONV_TAC WORD_RULE]]);;
