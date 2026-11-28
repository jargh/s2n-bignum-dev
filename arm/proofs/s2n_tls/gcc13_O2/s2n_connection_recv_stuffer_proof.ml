(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_recv_stuffer_spec.ml: the error    *)
(* reports for a NULL callback and those of s2n_stuffer_reserve_space, then  *)
(* __errno_location through the PLT and the loop of the calls of the         *)
(* callback, proved by induction on the measure of the interruptions         *)
(* (S2N_CRS_LOOP): a call that receives bytes ends the loop through          *)
(* s2n_stuffer_skip_write, a failure with errno EINTR goes round the loop    *)
(* again, and a failure with another errno ends it with an error report.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_RECV_STUFFER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_recv_stuffer"; "plt_tls_get_addr";
                         "plt_errno_location"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: zero extensions of 32-bit values and the result of the callback.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CRS_ZX_LEMMA = prove
 (`!x:int32. word_zx(word_zx(word_zx(word_zx x:int64):int32):int64):int32 =
             x`,
  GEN_TAC THEN SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_CRS_BIT31 = prove
 (`!k. k < 2 EXP 31 ==> ~bit 31 (word k:int32)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[BIT_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[DIV_LT; ARITH]);;

let S2N_CRS_VAL_WORD32 = prove
 (`!k. k < 2 EXP 31 ==> val(word k:int32) = k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CRS_ZX_WORD = prove
 (`!k. k < 2 EXP 31
       ==> word_zx(word_zx(word_zx(word k:int32):int64):int32):int64 =
           word k`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[word_zx] THEN ASM_SIMP_TAC[S2N_CRS_VAL_WORD32]);;

(* The fact tm about a W register, from the X register by the zero          *)
(* extensions                                                                *)

let S2N_CRS_WREG_TAC tm =
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]; ALL_TAC];;

(* The term tm with the state s replaced by the state sk                     *)

let S2N_CRS_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

(* ------------------------------------------------------------------------- *)
(* The loop, from its header (at s2n_connection_recv_stuffer_loop1, where    *)
(* x20 is conn, x21 the stuffer, x22 the address of errno and w23 len, and   *)
(* the saved registers are in the frame at sp) to the return, for the        *)
(* states st of the callback whose measure intr is below m and whose input   *)
(* is inp0.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CRS_LOOP_STMT =
 `!stuffer conn len recvf ctx bdata size wc hwm fl inp0 pc sp
   tga tlsb ea el ev eloc io iol inp intr
   x29v x30v x19v x20v x21v x22v x23v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
      tga tlsb ea el ev eloc ctx io iol inp intr /\
     ~(stuffer = word 0) /\ val wc + val len <= val size /\
     ALL (nonoverlapping (word_sub sp (word 256),320))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          word_add conn (word s2n_connection__recv),24] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          io,iol; word_add conn (word s2n_connection__recv),24] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; io,iol;
          word_add conn (word s2n_connection__recv),24] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          word_add conn (word s2n_connection__recv),24] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word_sub sp (word 256),320;
          tlsb,libs2n_tls_size; eloc,4; io,iol] /\
     ALL (nonoverlapping (word_add bdata (word(val wc)),val len))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub sp (word 256),320; tlsb,libs2n_tls_size;
          ea,el; eloc,4; io,iol;
          word_add conn (word s2n_connection__recv),24; stuffer,40]
     ==> !m st.
           intr st < m /\ inp st = inp0
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s =
                     word(pc + s2n_connection_recv_stuffer_loop1) /\
                     read SP s = sp /\
                     read X20 s = conn /\ read X21 s = stuffer /\
                     read X22 s = eloc /\ read X23 s = word_zx(len:int32) /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__recv))) s = recvf /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__recv_io_context))) s =
                     ctx /\
                     read (memory :> bytes64 stuffer) s = bdata /\
                     read (memory :> bytes32(word_add stuffer (word 8))) s =
                     size /\
                     read (memory :> bytes32(word_add stuffer (word 28))) s =
                     wc /\
                     read (memory :> bytes32(word_add stuffer (word 32))) s =
                     hwm /\
                     read (memory :> bytes8(word_add stuffer (word 36))) s =
                     fl /\
                     read (memory :> bytes(io,iol)) s = st /\
                     read (memory :> bytes64 sp) s = x29v /\
                     read (memory :> bytes64(word_add sp (word 8))) s =
                     x30v /\
                     read (memory :> bytes64(word_add sp (word 16))) s =
                     x19v /\
                     read (memory :> bytes64(word_add sp (word 24))) s =
                     x20v /\
                     read (memory :> bytes64(word_add sp (word 32))) s =
                     x21v /\
                     read (memory :> bytes64(word_add sp (word 40))) s =
                     x22v /\
                     read (memory :> bytes64(word_add sp (word 48))) s =
                     x23v /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = x30v /\
                     read SP s = word_add sp (word 64) /\
                     read X29 s = x29v /\ read X30 s = x30v /\
                     read X19 s = x19v /\ read X20 s = x20v /\
                     read X21 s = x21v /\ read X22 s = x22v /\
                     read X23 s = x23v /\
                     ((?k. k <= val len /\ k <= LENGTH inp0 /\
                           k < 2 EXP 31 /\
                           read X0 s = word k /\
                           read (memory :> bytelist
                                  (word_add bdata (word(val wc)),k)) s =
                           SUB_LIST(0,k) inp0 /\
                           read (memory :> bytes32
                                  (word_add stuffer (word 28))) s =
                           word(val wc + k) /\
                           read (memory :> bytes32
                                  (word_add stuffer (word 32))) s =
                           word(MAX (val hwm) (val wc + k)) /\
                           inp(read (memory :> bytes(io,iol)) s) =
                           SUB_LIST(k,LENGTH inp0 - k) inp0) \/
                      (read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_RECV_STUFFER_FROM_CONN /\
                       ~(read (memory :> bytes32 eloc) s = word 4) /\
                       read (memory :> bytes32(word_add stuffer (word 28)))
                            s = wc /\
                       read (memory :> bytes32(word_add stuffer (word 32)))
                            s = hwm /\
                       inp(read (memory :> bytes(io,iol)) s) = inp0)))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X19; X20; X21; X22; X23; X29; X30; SP] ,,
                 MAYCHANGE [memory :> bytes(word_sub sp (word 256),320);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add bdata (word(val wc)),
                                            val len);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)])`;;

let S2N_CRS_LOOP = prove
 (S2N_CRS_LOOP_STMT,
  let ex = S2N_CONNECTION_RECV_STUFFER_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  (* The W0 result of the callback as the low half of X0 = r *)
  let w0_tac =
    RULE_ASSUM_TAC(fun th ->
      if can (find_term ((=) `W0`)) (concl th)
      then REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                        READ_ZEROTOP_32] th
      else th) THEN
    ABBREV_TAC `r = read X0 s9` in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let rc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "recv"
     (REWRITE_RULE[s2n_connection_recv_stuffer_recv_contract_gcc13_O2] rc) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `val(wc:int32) <= val(size:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(wc:int32) + val(len:int32) <= val(size:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  X_GEN_TAC `st:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The call of the callback with the buffer and the length *)
  ARM_STEPS_TAC ex (1--8) THEN
  S2N_CRS_WREG_TAC `read W2 s8 = (len:int32)` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read X1 s8`)) THEN
  REWRITE_TAC[word_zx] THEN DISCH_TAC THEN
  REMOVE_THEN "recv" (fun th ->
    MP_TAC(SPECL [`word_add bdata (word(val(wc:int32))):int64`; `len:int32`;
                  `st:num`; `word(pc + 385308):int64`; `sp:int64`] th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    ARM_BIGSTEP_TAC ex "s9" THEN
    LABEL_TAC "recv" th) THEN
  ABBREV_TAC `st1 = read (memory :> bytes(io,iol)) s9` THENL
   [(* k bytes received: s2n_stuffer_skip_write and the return of k *)
    w0_tac THEN ARM_STEPS_TAC ex (10--11) THEN
    S2N_PC_TAC[MATCH_MP S2N_CRS_BIT31 (ASSUME `k < 2 EXP 31`)] THEN
    SUBGOAL_THEN
     `val(word k:int32) = k /\ ~(val(size:int32) < val(wc:int32) + k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_CRS_VAL_WORD32] THEN
      UNDISCH_TAC `k <= val(len:int32)` THEN
      UNDISCH_TAC `val(wc:int32) + val(len:int32) <= val(size:int32)` THEN
      ARITH_TAC; ALL_TAC] THEN
    ARM_STEPS_TAC ex (12--14) THEN
    S2N_CRS_WREG_TAC `read W1 s14 = word k:int32` THEN
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`stuffer:int64`; `word k:int32`; `size:int32`; `wc:int32`;
      `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 15 THEN
    ARM_STEPS_TAC ex (16--22) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISJ1_TAC THEN EXISTS_TAC `k:num` THEN
      ASM_SIMP_TAC[S2N_CRS_ZX_WORD] THEN CONV_TAC WORD_RULE;
      S2N_MONOTONE_MAYCHANGE_TAC];
    (* A failure: errno decides between another call and an error *)
    ABBREV_TAC `e1 = read (memory :> bytes32 eloc) s9` THEN
    w0_tac THEN ARM_STEPS_TAC ex (10--11) THEN
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (12--14) THEN
    ASM_CASES_TAC `e1:int32 = word 4` THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THENL
     [(* EINTR: the loop again, by the induction hypothesis *)
      FIRST_X_ASSUM(MP_TAC o SPEC `st1:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "ensures"))
            (concl th))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `intr(st:num) < SUC m` THEN
        UNDISCH_TAC `e1:int32 = word 4 ==> intr(st1:num) < intr(st:num)` THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      ARM_BIGSTEP_TAC ex "s15" THENL
       [S2N_FINAL_TAC THEN
        DISJ1_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
        S2N_FINAL_TAC];
      (* Another errno: the error report *)
      run THEN S2N_FINAL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_RECV_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_RECV_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_RECV_STUFFER_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let rs = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
             S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  (* The paths with an error report, with the arguments args of          *)
  (* s2n_stuffer_reserve_space (len is the low half of x2)               *)
  let runf args = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_reserve_space",
    (fun k -> S2N_CRS_WREG_TAC
                (S2N_CRS_AT `read W1 s = word_zx(x2:int64):int32` (k - 1)) THEN
              rs args k)]) in
  let rsargs = [`stuffer:int64`; `word_zx(x2:int64):int32`; `size:int32`;
                `wc:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let run = runf rsargs
  and run0 = runf
   [`word 0:int64`; `word_zx(x2:int64):int32`;
    `read (memory :> bytes32 (word_add (word 0) (word 8))) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 28))) s`;
    `read (memory :> bytes8 (word_add (word 0) (word 36))) s`;
    `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let preserve =
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `len:int32` `x2:int64`
  and final =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `conn:int64`; `len:int32`;
    `recvf:int64`; `ctx:int64`; `bdata:int64`; `size:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `st:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
    `inp:num->byte list`; `intr:num->num`] THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "errno"
     (REWRITE_RULE[s2n_connection_recv_stuffer_errno_location_contract]
       errc) THEN
    STRIP_ASSUME_TAC rest) THEN
  (* A NULL callback *)
  ASM_CASES_TAC `recvf:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN final; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(recvf:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(recvf:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* A NULL stuffer *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run0 THEN final; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(stuffer:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The bytes do not fit *)
  ASM_CASES_TAC `val(size:int32) < val(wc:int32) + val(len:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN final; ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) + val(len:int32) <= val(size:int32)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) =
    `val(wc:int32) + val(len:int32) <= val(size:int32)`)) THEN
  ASM_REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  (* The bytes fit: up to the header of the loop, then the loop *)
  preserve THEN
  ARM_STEPS_TAC ex (1--12) THEN
  S2N_CRS_WREG_TAC `read W1 s12 = word_zx(x2:int64):int32` THEN
  rs rsargs 13 THEN
  ARM_STEPS_TAC ex (14--15) THEN S2N_PLT_TAC ex 15 THEN
  S2N_CALL_TAC "errno" ex [`read X30 s`] 20 THEN
  ARM_STEPS_TAC ex (21--22) THEN
  MP_TAC(SPECL [`stuffer:int64`; `conn:int64`; `word_zx(x2:int64):int32`;
    `recvf:int64`; `ctx:int64`; `bdata:int64`; `size:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `(inp:num->byte list) st`; `pc:num`;
    `word_sub stackpointer (word 64):int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `eloc:int64`; `io:int64`; `iol:num`;
    `inp:num->byte list`; `intr:num->num`; `x29_init:int64`;
    `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
    `x21_init:int64`; `x22_init:int64`; `x23_init:int64`] S2N_CRS_LOOP) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_sub x (word 64)) (word 256):int64 =
                         word_sub x (word 320)`] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN ALIGNED_WORD_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`SUC(intr(st:num))`; `st:num`]) THEN
  REWRITE_TAC[ARITH_RULE `n < SUC n`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s23" THENL
   [S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    DISJ1_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    final]);;
