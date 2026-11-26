(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_finish_header_spec.ml: the error    *)
(* report for fewer than 4 bytes between the cursors, and otherwise the      *)
(* calls of s2n_stuffer_rewrite, s2n_stuffer_skip_write (1 byte at the write *)
(* cursor 0), s2n_stuffer_write_uint24 (at the write cursor 1) and           *)
(* s2n_stuffer_skip_write (the body, at the write cursor 4), with the return *)
(* of -1 after s2n_stuffer_write_uint24 if it fails. The errors of           *)
(* s2n_stuffer_rewrite and of the two calls of s2n_stuffer_skip_write cannot *)
(* happen.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_finish_header_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_finish_header"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The statements of the callees for the write cursors at which they are     *)
(* called (0 for the first s2n_stuffer_skip_write, 1 for                     *)
(* s2n_stuffer_write_uint24, 4 for the second s2n_stuffer_skip_write).       *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_FINISH_HEADER_NUMS = prove
 (`val(word 0:int32) = 0 /\ val(word 1:int32) = 1 /\ val(word 4:int32) = 4 /\
   word_add (word 0:int32) (word 1) = word 1 /\
   word_add (word 1:int32) (word 3) = word 4 /\
   0 + 1 = 1 /\ 1 + 3 = 4`,
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HANDSHAKE_FINISH_HEADER_SKIP1 =
  let th = S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = SPECL [`stuffer:int64`; `word 1:int32`; `size:int32`;
                   `word 0:int32`] th in
  GENL [`stuffer:int64`; `size:int32`]
   (REWRITE_RULE[S2N_HANDSHAKE_FINISH_HEADER_NUMS; LE_0] th1);;

let S2N_HANDSHAKE_FINISH_HEADER_SKIP4 =
  let th = S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = SPECL [`stuffer:int64`; `n:int32`; `size:int32`;
                   `word 4:int32`] th in
  GENL [`stuffer:int64`; `n:int32`; `size:int32`]
   (REWRITE_RULE[S2N_HANDSHAKE_FINISH_HEADER_NUMS] th1);;

let S2N_HANDSHAKE_FINISH_HEADER_UINT24 =
  let th = S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = SPECL [`stuffer:int64`; `n:int32`; `bdata:int64`; `bsize:int32`;
                   `word 1:int32`] th in
  GENL [`stuffer:int64`; `n:int32`; `bdata:int64`; `bsize:int32`]
   (REWRITE_RULE[S2N_HANDSHAKE_FINISH_HEADER_NUMS] th1);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the condition HI after a CMP with 3; the high water mark after    *)
(* the three calls that raise it; and the bytes of the message as the type,  *)
(* the three bytes of the length and the body.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_FINISH_HEADER_HI3 = prove
 (`!a:int32.
     (&(val a) - &3:int = &(val(word_sub a (word 3))) /\
      ~(val(word_sub a (word 3)) = 0)) <=> 3 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 3:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HANDSHAKE_FINISH_HEADER_MAX = prove
 (`!(h:int32) d.
     4 <= d /\ d < 2 EXP 32
     ==> word(MAX (val(word(MAX (val(word(MAX (val h) 1):int32)) 4):int32))
                  (4 + (d - 4))):int32 =
         word(MAX (val h) d)`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(MAX (val(h:int32)) 1):int32) = MAX (val h) 1`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[MAX] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(MAX (MAX (val(h:int32)) 1) 4):int32) =
                MAX (MAX (val h) 1) 4`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[MAX] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MAX] THEN ASM_ARITH_TAC]);;

let S2N_HANDSHAKE_FINISH_HEADER_APPEND = prove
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

let S2N_HANDSHAKE_FINISH_HEADER_BYTELIST = prove
 (`!(a:int64) m n s t l body.
     m = n + 4 /\
     read (memory :> bytes8 a) s = t /\
     read (memory :> bytelist(word_add a (word 1),3)) s = l /\
     read (memory :> bytelist(word_add a (word 4),n)) s = body
     ==> read (memory :> bytelist(a,m)) s = CONS t (APPEND l body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `n + 4 = SUC(3 + n)`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
              S2N_HANDSHAKE_FINISH_HEADER_APPEND] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT;
                              READ_ELEMENT]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The cases that decide the frame and the precondition of        *)
(* s2n_stuffer_write_uint24 are split first, that of a NULL data pointer of  *)
(* the blob after the call of s2n_stuffer_write_uint24, from its             *)
(* postcondition. The callees' statements are used with the high water mark  *)
(* in the state of the call as its ghost value.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rw = sim S2N_STUFFER_REWRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sk1 = sim S2N_HANDSHAKE_FINISH_HEADER_SKIP1
  and sk4 = sim S2N_HANDSHAKE_FINISH_HEADER_SKIP4
  and w24 = sim S2N_HANDSHAKE_FINISH_HEADER_UINT24 in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)])
  and wtac k tm =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] tm) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]
  and hwm = `read (memory :> bytes32(word_add (stuffer:int64) (word 32))) s`
  and len = `word_sub (word_sub wc rc) (word 4):int32`
  and branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_HANDSHAKE_FINISH_HEADER_HI3]
  and finish = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE
  and preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  (* The path up to the return of s2n_stuffer_write_uint24 *)
  let pre24 =
    ARM_STEPS_TAC ex (1--6) THEN branch THEN ARM_STEPS_TAC ex (7--10) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    rw [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 11 THEN
    ARM_STEPS_TAC ex (12--15) THEN wtac 16 `read W1 s = word 1` THEN
    sk1 [`stuffer:int64`; `bsize:int32`; hwm; `fl:byte`; `pc:num`;
         `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
         `el:num`; `ev:num`] 16 THEN
    ARM_STEPS_TAC ex (17--20) THEN wtac 21 (mk_eq(`read W1 s`,len)) THEN
    w24 [`stuffer:int64`; len; `bdata:int64`; `bsize:int32`; hwm; `fl:byte`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
         `ea:int64`; `el:num`; `ev:num`] 21 in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `t:byte`;
    `body:byte list`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  (* Fewer than 4 bytes: the error report *)
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + 4` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(3 < val(wc:int32) - val(rc:int32))` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    preserve THEN run THEN branch THEN run THEN finish;
    ALL_TAC] THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `3 < val(wc:int32) - val(rc:int32) /\
    val(word_sub (word_sub wc rc) (word 4):int32) = val wc - val rc - 4 /\
    ~(val(bsize:int32) < 1) /\ ~(val bsize < 4) /\
    1 <= val bsize /\ 4 <= val bsize /\
    ~(val bsize < 4 + (val wc - val rc - 4)) /\
    4 <= val wc - val rc /\ val wc - val rc < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `4 < 4294967296`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* A body too long for the 3-byte length: the error of            *)
  (* s2n_stuffer_write_uint24                                        *)
  ASM_CASES_TAC `2 EXP 24 <= val(wc:int32) - val(rc:int32) - 4` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(val(wc:int32) - val(rc:int32) - 4 < 2 EXP 24)`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    preserve THEN pre24 THEN ARM_STEPS_TAC ex (22--27) THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) - val(rc:int32) - 4 < 2 EXP 24`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  preserve THEN pre24 THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THENL
   [(* A NULL data pointer of the blob: the error of                *)
    (* s2n_stuffer_write_uint24                                      *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
                  check (is_cond o concl)) THEN
    ARM_STEPS_TAC ex (22--27) THEN finish;
    ALL_TAC] THEN
  (* The skip over the body, and the message *)
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[EQF_INTRO(ASSUME `~(bdata:int64 = word 0)`)] o
    check (is_cond o concl)) THEN
  ARM_STEPS_TAC ex (22--25) THEN wtac 26 (mk_eq(`read W1 s`,len)) THEN
  sk4 [`stuffer:int64`; len; `bsize:int32`; hwm; `fl:byte`; `pc:num`;
       `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
       `el:num`; `ev:num`] 26 THEN
  ARM_STEPS_TAC ex (27--30) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `body:byte list`)) THEN
  S2N_FINAL_TAC THEN
  ASM_SIMP_TAC[S2N_HANDSHAKE_FINISH_HEADER_MAX; tls_handshake; tls_vector] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_HANDSHAKE_FINISH_HEADER_BYTELIST THEN
         EXISTS_TAC `val(wc:int32) - val(rc:int32) - 4` THEN
         ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
         CONV_TAC WORD_RULE]);;
