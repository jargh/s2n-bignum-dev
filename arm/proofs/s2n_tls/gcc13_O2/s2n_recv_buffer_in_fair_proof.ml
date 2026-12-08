(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_recv_buffer_in_fair_spec.ml: that of          *)
(* s2n_recv_buffer_in_proof.ml (s2n_stuffer_resize_if_empty through          *)
(* S2N_FRI_RESIZE below, proved from its code for a stuffer with its data,   *)
(* the comparison of the bytes left with msz, the test of the room after the *)
(* write cursor, which the precondition decides, and the call of             *)
(* s2n_read_in_bytes, whose two outcomes give the result), with the fair     *)
(* variant of s2n_read_in_bytes as callee: its outcomes carry that the bytes *)
(* sent are as they were and that, if fair holds and the code is IO_BLOCKED, *)
(* the input of the callback is empty; this function returns the result of   *)
(* the callee, and the paths that do not call it leave the region of the     *)
(* callback alone.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_in_bytes_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_recv_buffer_in"; "s2n_stuffer_resize_if_empty";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_resize_if_empty(stuffer, n) for a stuffer with its data (not  *)
(* NULL): after s2n_blob_validate it returns 0 and changes nothing. It uses *)
(* 32 bytes of stack and 16 for its callee.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_FRI_RESIZE = prove
 (`!stuffer data pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(data = word 0) /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word_sub stackpointer (word 48),48;
          tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_resize_if_empty) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`,
  let ex = S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `data:int64`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0) /\ ~(val(data:int64) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--7) THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 8 THEN
  ARM_STEPS_TAC ex (9--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE));;


(* ------------------------------------------------------------------------- *)
(* The carry flag of a 32-bit CMP.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_FRI_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The codes CLOSED and IO differ from IO_BLOCKED.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_FRI_NUM_FACTS = prove
 (`~(word S2N_ERR_IO:int32 = word S2N_ERR_IO_BLOCKED) /\
   ~(word S2N_ERR_CLOSED:int32 = word S2N_ERR_IO_BLOCKED)`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_EXEC in
  let start =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--10) THEN
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_FRI_RESIZE)
     [`word_add conn (word 1672):int64`; `bdata:int64`; `pc:num`;
      `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`] 11 THEN
    ARM_STEPS_TAC ex (12--17) THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; GSYM NOT_LE] THEN
    ARM_STEPS_TAC ex (18--22) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `msz:int64`; `bdata:int64`;
    `bsize:int32`; `brc:int32`; `bwc:int32`; `bhwm:int32`; `bfl:byte`;
    `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`;
    `st:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
    `intr:num->num`; `outp:num->byte list`; `fair:bool`] THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC errc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(word_add conn (word 1672):int64 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1672 < 18446744073709551616`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_sub bwc brc:int32) = val bwc - val brc /\
    val(word_zx(word_sub bwc brc:int32):int64) = val bwc - val brc /\
    val(word_zx(msz:int64):int32) = val msz`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_SUB_CASES; DIMINDEX_32;
                DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `bwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* Enough bytes left to read *)
  ASM_CASES_TAC `val(msz:int64) <= val(bwc:int32) - val(brc:int32)` THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THENL
   [start THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  (* The room after the write cursor, which the precondition gives *)
  SUBGOAL_THEN `val(brc:int32) + val(msz:int64) <= val(bsize:int32)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
      rand(concl th) =
      `val(brc:int32) + val(msz:int64) <= val(bsize:int32)`)) THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add brc (word_zx(msz:int64)):int32) = val(brc:int32) + val msz`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32;
                ASSUME `val(word_zx(msz:int64):int32) = val msz`] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `val(brc:int32) + val(msz:int64) <= val(bsize:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_sub (word_add brc (word_zx(msz:int64))) bwc:int32) =
    (val(brc:int32) + val msz) - val(bwc:int32) /\
    val(word_sub bsize bwc:int32) = val(bsize:int32) - val bwc /\
    (val brc + val msz) - val bwc <= val bsize - val bwc`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES;
      ASSUME `val(word_add brc (word_zx(msz:int64)):int32) =
              val(brc:int32) + val msz`] THEN
    SUBGOAL_THEN `val(bwc:int32) <= val(brc:int32) + val(msz:int64) /\
                  val(bwc:int32) <= val(bsize:int32)`
     (fun th -> REWRITE_TAC[th]) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  (* No s2n_stuffer_shift; the call of s2n_read_in_bytes *)
  start THEN ARM_STEPS_TAC ex [23] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_FRI_CS] THEN
  ARM_STEPS_TAC ex (24--27) THEN
  SUBGOAL_THEN `read W2 s27 = word_zx(msz:int64):int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_READ_IN_BYTES_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `word_add conn (word 1672):int64`;
    `word_zx(msz:int64):int32`; `bdata:int64`; `bsize:int32`; `brc:int32`;
    `bwc:int32`; `bhwm:int32`; `bfl:byte`; `cfl:int32`; `recvf:int64`;
    `ctx:int64`; `wb:int64`; `rcl:int32`; `st:num`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `errf:int64`; `eloc:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
    `inp:num->byte list`; `intr:num->num`; `outp:num->byte list`;
    `fair:bool`] 28 THEN
  (* Its two outcomes *)
  ASM_CASES_TAC `val(brc:int32) + val(msz:int64) <= val(bwc:int32) + m` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC ex [29] THEN S2N_PC_TAC[WORD_ZX_0] THEN
  ARM_STEPS_TAC ex (30--34) THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[S2N_FRI_NUM_FACTS] THEN
  (* The code IO_BLOCKED: the input of the callee is empty *)
  TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        is_conj(lhand(concl th)) && lhand(lhand(concl th)) = `fair:bool`)) THEN
      ASM_REWRITE_TAC[]));;
