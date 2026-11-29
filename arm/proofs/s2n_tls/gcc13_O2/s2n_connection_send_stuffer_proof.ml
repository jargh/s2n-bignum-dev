(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_send_stuffer_spec.ml: the error    *)
(* reports for a NULL connection or callback, a broken connection and too    *)
(* few bytes, then __errno_location through the PLT and the loop of the      *)
(* calls of the callback, proved by induction on the measure of the          *)
(* interruptions (S2N_CSS_LOOP): a call that sends bytes ends the loop       *)
(* through s2n_stuffer_skip_read, a failure with errno EINTR goes round the  *)
(* loop again, and a failure with another errno ends it with an error report *)
(* (after setting write_fd_broken for EPIPE).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_SEND_STUFFER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_send_stuffer"; "plt_tls_get_addr";
                         "plt_errno_location"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: zero extensions of 32-bit values and the result of the callback.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CSS_BIT31 = prove
 (`!k. k < 2 EXP 31 ==> ~bit 31 (word k:int32)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[BIT_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[DIV_LT; ARITH]);;

let S2N_CSS_VAL_WORD32 = prove
 (`!k. k < 2 EXP 31 ==> val(word k:int32) = k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CSS_ZX_WORD = prove
 (`!k. k < 2 EXP 31
       ==> word_zx(word_zx(word_zx(word k:int32):int64):int32):int64 =
           word k`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[word_zx] THEN ASM_SIMP_TAC[S2N_CSS_VAL_WORD32]);;

let S2N_CSS_CC = prove
 (`!a b:int32.
     ~(&(val a) - &(val b):int = &(val(word_sub a b))) <=> val a < val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* The fact tm about a W register, from the X register by the zero           *)
(* extensions                                                                *)

let S2N_CSS_WREG_TAC tm =
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]; ALL_TAC];;

(* The term tm with the state s replaced by the state sk                     *)

let S2N_CSS_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

(* ------------------------------------------------------------------------- *)
(* The loop, from its header (at s2n_connection_send_stuffer_loop1, where    *)
(* x19 is the callback, x20 the stuffer, x21 conn, x22 the address of errno  *)
(* and w23 len, and the saved registers are in the frame at sp) to the       *)
(* return, for the states st of the callback whose measure intr is below m   *)
(* and whose output is outp0.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CSS_LOOP_STMT =
 `!stuffer conn len sendf ctx cfl bdata rc wc x outp0 pc sp
   tga tlsb ea el ev eloc io iol outp intr
   x29v x30v x19v x20v x21v x22v x23v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
      tga tlsb ea el ev eloc ctx io iol outp intr /\
     ~(stuffer = word 0) /\ val rc <= val wc /\ LENGTH x = val len /\
     val len <= val wc - val rc /\ ~bit 6 cfl /\
     ALL (nonoverlapping (word_sub sp (word 256),320))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          word_add conn (word s2n_connection__send),24; conn,4;
          stuffer,40] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          io,iol; word_add conn (word s2n_connection__send),24; conn,4;
          stuffer,40] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; io,iol;
          word_add conn (word s2n_connection__send),24; conn,4;
          stuffer,40] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          word_add conn (word s2n_connection__send),24; conn,4;
          stuffer,40] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          word_add conn (word s2n_connection__send),24; conn,4] /\
     ALL (nonoverlapping (conn,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val len))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub sp (word 256),320; tlsb,libs2n_tls_size;
          ea,el; eloc,4; io,iol]
     ==> !m st.
           intr st < m /\ outp st = outp0
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s =
                     word(pc + s2n_connection_send_stuffer_loop1) /\
                     read SP s = sp /\
                     read X19 s = sendf /\ read X20 s = stuffer /\
                     read X21 s = conn /\ read X22 s = eloc /\
                     read X23 s = word_zx(len:int32) /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__send))) s = sendf /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__send_io_context))) s =
                     ctx /\
                     read (memory :> bytes32 conn) s = cfl /\
                     read (memory :> bytes64 stuffer) s = bdata /\
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     rc /\
                     read (memory :> bytes32(word_add stuffer (word 28))) s =
                     wc /\
                     read (memory :> bytelist(word_add bdata (word(val rc)),
                                              val len)) s = x /\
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
                     ((?k. k <= val len /\ k < 2 EXP 31 /\
                           (~(len = word 0) ==> ~(k = 0)) /\
                           read X0 s = word k /\
                           read (memory :> bytes32
                                  (word_add stuffer (word 24))) s =
                           word(val rc + k) /\
                           read (memory :> bytes32 conn) s = cfl /\
                           outp(read (memory :> bytes(io,iol)) s) =
                           APPEND outp0 (SUB_LIST(0,k) x)) \/
                      (read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_SEND_STUFFER_TO_CONN /\
                       ~(read (memory :> bytes32 eloc) s = word 4) /\
                       read (memory :> bytes32(word_add stuffer (word 24)))
                            s = rc /\
                       read (memory :> bytes32 conn) s =
                       (if read (memory :> bytes32 eloc) s = word 32
                        then word_or cfl (word 64) else cfl) /\
                       outp(read (memory :> bytes(io,iol)) s) = outp0)))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X19; X20; X21; X22; X23; X29; X30; SP] ,,
                 MAYCHANGE [memory :> bytes(word_sub sp (word 256),320);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(conn,4)])`;;

let S2N_CSS_LOOP = prove
 (S2N_CSS_LOOP_STMT,
  let ex = S2N_CONNECTION_SEND_STUFFER_GCC13_O2_EXEC in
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
    ABBREV_TAC `r = read X0 s8` in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "send"
     (REWRITE_RULE[s2n_connection_send_stuffer_send_contract_gcc13_O2] sc) THEN
    STRIP_ASSUME_TAC rest) THEN
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  X_GEN_TAC `st:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The call of the callback with the buffer and the length *)
  ARM_STEPS_TAC ex (1--7) THEN
  S2N_CSS_WREG_TAC `read W2 s7 = (len:int32)` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read X1 s7`)) THEN
  REWRITE_TAC[word_zx] THEN DISCH_TAC THEN
  REMOVE_THEN "send" (fun th ->
    MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`; `len:int32`;
                  `x:byte list`; `st:num`;
                  `word(pc + 385660):int64`;
                  `sp:int64`] th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ARM_BIGSTEP_TAC ex "s8" THEN
    LABEL_TAC "send" th) THEN
  ABBREV_TAC `st1 = read (memory :> bytes(io,iol)) s8` THENL
   [(* k bytes sent: s2n_stuffer_skip_read and the return of k *)
    w0_tac THEN ARM_STEPS_TAC ex (9--10) THEN
    S2N_PC_TAC[MATCH_MP S2N_CSS_BIT31 (ASSUME `k < 2 EXP 31`)] THEN
    SUBGOAL_THEN
     `val(word k:int32) = k /\
      ~(val(wc:int32) < val(rc:int32) + val(word k:int32))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_CSS_VAL_WORD32] THEN
      UNDISCH_TAC `k <= val(len:int32)` THEN
      UNDISCH_TAC `val(len:int32) <= val(wc:int32) - val(rc:int32)` THEN
      UNDISCH_TAC `val(rc:int32) <= val(wc:int32)` THEN
      ARITH_TAC; ALL_TAC] THEN
    ARM_STEPS_TAC ex (11--13) THEN
    S2N_CSS_WREG_TAC `read W1 s13 = word k:int32` THEN
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`stuffer:int64`; `word k:int32`; `rc:int32`; `wc:int32`;
      `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 14 THEN
    ARM_STEPS_TAC ex (15--21) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISJ1_TAC THEN EXISTS_TAC `k:num` THEN
      ASM_SIMP_TAC[S2N_CSS_ZX_WORD] THEN
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
      S2N_MONOTONE_MAYCHANGE_TAC];
    (* A failure: errno decides between another call and an error *)
    ABBREV_TAC `e1 = read (memory :> bytes32 eloc) s8` THEN
    w0_tac THEN ARM_STEPS_TAC ex (9--10) THEN
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (11--13) THEN
    ASM_CASES_TAC `e1:int32 = word 4` THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THENL
     [(* EINTR: the loop again, by the induction hypothesis *)
      ARM_STEPS_TAC ex [14] THEN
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
      (* Another errno: write_fd_broken for EPIPE, and the error report *)
      ARM_STEPS_TAC ex (14--15) THEN
      ASM_CASES_TAC `e1:int32 = word 32` THEN
      S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
      run THEN S2N_FINAL_TAC THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_SEND_STUFFER_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let pcres =
    S2N_PC_TAC[S2N_CSS_CC; WORD_ZX_ZX_32_64; VAL_EQ_0; BIT_WORD_ZX;
               DIMINDEX_32; DIMINDEX_64; ARITH] in
  let rec go n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else pcres THEN go (n - 1)) in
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
    `sendf:int64`; `ctx:int64`; `cfl:int32`; `bdata:int64`; `rc:int32`;
    `wc:int32`; `x:byte list`; `st:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
    `outp:num->byte list`; `intr:num->num`] THEN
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
  SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  (* A NULL connection *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN go 2 THEN final; ALL_TAC] THEN
  (* A NULL callback *)
  ASM_CASES_TAC `sendf:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN go 3 THEN final; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(sendf:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* A broken connection *)
  ASM_CASES_TAC `bit 6 (cfl:int32)` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN go 4 THEN final; ALL_TAC] THEN
  (* Too few bytes *)
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < val(len:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [preserve THEN go 5 THEN final; ALL_TAC] THEN
  SUBGOAL_THEN `val(len:int32) <= val(wc:int32) - val(rc:int32)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) =
    `val(len:int32) <= val(wc:int32) - val(rc:int32)`)) THEN
  ASM_REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  (* Up to the header of the loop, then the loop *)
  preserve THEN
  ARM_STEPS_TAC ex (1--4) THEN pcres THEN
  ARM_STEPS_TAC ex (5--8) THEN pcres THEN
  ARM_STEPS_TAC ex (9--11) THEN pcres THEN
  ARM_STEPS_TAC ex (12--17) THEN pcres THEN
  ARM_STEPS_TAC ex [18] THEN S2N_PLT_TAC ex 18 THEN
  S2N_CALL_TAC "errno" ex [`read X30 s`] 23 THEN
  ARM_STEPS_TAC ex (24--25) THEN
  MP_TAC(SPECL [`stuffer:int64`; `conn:int64`; `word_zx(x2:int64):int32`;
    `sendf:int64`; `ctx:int64`; `cfl:int32`; `bdata:int64`; `rc:int32`;
    `wc:int32`; `x:byte list`; `(outp:num->byte list) st`; `pc:num`;
    `word_sub stackpointer (word 64):int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `eloc:int64`; `io:int64`; `iol:num`;
    `outp:num->byte list`; `intr:num->num`; `x29_init:int64`;
    `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
    `x21_init:int64`; `x22_init:int64`; `x23_init:int64`] S2N_CSS_LOOP) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_sub x (word 64)) (word 256):int64 =
                         word_sub x (word 320)`] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN ALIGNED_WORD_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`SUC(intr(st:num))`; `st:num`]) THEN
  REWRITE_TAC[ARITH_RULE `n < SUC n`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s26" THENL
   [S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    DISJ1_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `k < 2 EXP 31` THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    final]);;
