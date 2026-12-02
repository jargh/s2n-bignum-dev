(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_cookie_send_spec.ml: the error report for a   *)
(* NULL connection; otherwise the 16-bit load of the size, the call of       *)
(* s2n_stuffer_write_uint16, the call of s2n_stuffer_write for the blob of   *)
(* the cookie (split on an empty cookie, for which it writes nothing), and   *)
(* the bytes of the cookie from the two parts.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cookie_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CKS_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_cookie_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the low half of a 32-bit field as a 16-bit load, the length of    *)
(* the cookie modulo 2 EXP 16, and the bytes of a list in two parts.         *)
(* ------------------------------------------------------------------------- *)

let S2N_CKS_BYTES16 = prove
 (`!(a:int64) (x:int32) s.
     read (memory :> bytes32 a) s = x
     ==> read (memory :> bytes16 a) s = word_zx x`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes16; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD; DIMINDEX_16; DIMINDEX_32] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `MIN 32 16 = 16`] THEN
  REWRITE_TAC[ARITH_RULE `16 = 8 * 2`; READ_BYTES_MOD;
              ARITH_RULE `MIN 2 2 = 2 /\ MIN 4 2 = 2`]);;

let S2N_CKS_COOKIE = prove
 (`!(csize:int32) cv.
     LENGTH cv = val csize
     ==> APPEND (tls_u16 (word_zx csize)) cv = tls_cookie cv`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_cookie; tls_vector; tls_u16; tls_uint] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM BYTELIST_OF_NUM_MOD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_CKS_APPEND = prove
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

(* The 16-bit argument u in W1 at the call of s2n_stuffer_write_uint16      *)

let S2N_CKS_U16_TAC u k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`; u,`u:int16`]
                 `read (W1 :> bottom_16) s = u`)
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf;
                READ_SUBWORD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_COOKIE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_COOKIE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CKS_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  (* The calls of s2n_stuffer_write_uint16 for the 16 bits u of the size   *)
  (* and of s2n_stuffer_write for the blob of the size z and bytes x       *)
  let calls u z x =
    ARM_STEPS_TAC ex (1--9) THEN S2N_CKS_U16_TAC u 10 THEN
    sim S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`out:int64`; u; `bdata:int64`; `bsize:int32`; `wc:int32`;
      `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 10 THEN
    ARM_STEPS_TAC ex (11--14) THEN
    sim S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`out:int64`; `word_add conn (word 4064):int64`; `cdata:int64`;
      z; `bdata:int64`; `bsize:int32`; `word_add wc (word 2):int32`;
      `word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32`; `fl:byte`;
      x; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 15 THEN
    ARM_STEPS_TAC ex (16--19) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `cdata:int64`;
    `csize:int32`; `cv:byte list`; `bdata:int64`; `bsize:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL connection: the error report *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32) /\
                ~(val bsize < val wc + 2) /\
                val(word_add wc (word 2):int32) = val wc + 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(UNDISCH_TAC
      `val(wc:int32) + 2 + val(csize:int32) <= val(bsize:int32)` THEN
      ARITH_TAC) THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY UNDISCH_TAC
     [`val(wc:int32) + 2 + val(csize:int32) <= val(bsize:int32)`;
      `val(bsize:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(out:int64) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ASM_CASES_TAC `csize:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* An empty cookie: only its length *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES]) THEN
    REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CKS_BYTES16 o check (fun th ->
      is_eq(concl th) && rand(concl th) = `word 0:int32`)) THEN
    calls `word_zx(word 0:int32):int16` `word 0:int32`
     `read (memory :> bytes(cdata,val(word 0:int32))) s` THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `cv:byte list`)) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_EQ_NIL] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`word 0:int32`; `[]:byte list`] S2N_CKS_COOKIE) THEN
    REWRITE_TAC[LENGTH; VAL_WORD_0; APPEND_NIL];
    ALL_TAC] THEN
  (* A cookie that is not empty: its length, then its bytes *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(csize:int32 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(wc:int32) + 2 <= val(bsize:int32) /\
                ~(val(bsize:int32) < (val(wc:int32) + 2) + val(csize:int32))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(wc:int32) + 2 + val(csize:int32) <= val(bsize:int32)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CKS_BYTES16 o check (fun th ->
    is_eq(concl th) && rand(concl th) = `csize:int32`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
    check (fun th -> is_eq(concl th) && rand(concl th) = `cv:byte list`)) THEN
  calls `word_zx(csize:int32):int16` `csize:int32` `num_of_bytelist cv` THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add bdata (word(val(wc:int32))),
                             2 + val(csize:int32))) s19 = tls_cookie cv`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_CKS_APPEND] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `val(wc:int32) + 2 = 2 + val wc`] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `2 + val(wc:int32) = val wc + 2`] THEN
    ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    SUBGOAL_THEN
     `read (memory :> bytelist(word_add bdata (word(val(wc:int32) + 2)),
                               val(csize:int32))) s19 = cv`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES];
      ASM_SIMP_TAC[S2N_CKS_COOKIE]];
    ALL_TAC] THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE;
    AP_TERM_TAC THEN
    SUBGOAL_THEN `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32) =
                  MAX (val hwm) (val wc + 2)` SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(bsize:int32) < 2 EXP 32`;
        `val(wc:int32) + 2 + val(csize:int32) <= val(bsize:int32)`] THEN
      REWRITE_TAC[MAX] THEN ARITH_TAC;
      REWRITE_TAC[MAX] THEN ARITH_TAC];
    CONV_TAC WORD_RULE]);;
