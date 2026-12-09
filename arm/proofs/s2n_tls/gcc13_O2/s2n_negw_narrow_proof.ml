(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The pieces of the proof of s2n_negotiate that are about its own code: the *)
(* code of the wrapper is cut at the call of s2n_negotiate_impl and at the   *)
(* branch on its result, and each piece is an ensures theorem with an        *)
(* explicit frame and with atomic facts (no allocator, no invariant) that    *)
(* s2n_negotiate_proof.ml lifts to the statement of the function:            *)
(*                                                                           *)
(*  - S2N_NEGW_PREFIX: from the entry to the call of s2n_negotiate_impl (the *)
(*    flag set, the first reading of the clock, and on the first call the    *)
(*    start time and the event checkpoint), or to the return -1 (the clock   *)
(*    failed: the flag stays set);                                           *)
(*  - S2N_NEGW_SUFA: from the return of the call (the result rx) through the *)
(*    release of the dynamic buffers (the flag dynamic_buffers is clear: the *)
(*    code of the two functions is simulated in line, six instructions each) *)
(*    and the second reading of the clock to the update of the total time,   *)
(*    or to the return -1 (the clock failed: the flag stays set);            *)
(*  - S2N_NEGW_SUFB: the result is -1 and s2n_errno is S2N_ERR_IO_BLOCKED   *)
(*    (of the type blocked): the flag is cleared and the result returned;    *)
(*  - S2N_NEGW_SUFD: the result is 0: the end time, the event of the         *)
(*    handshake (s2n_event_handshake_populate for the embedded event,        *)
(*    s2n_event_handshake_send) and the event checkpoint, which succeed for  *)
(*    a configuration without callbacks; the flag is cleared.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_populate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_default_monotonic_clock_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_checkpoint_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_handshake_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_error_get_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_NEGW_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_negotiate"; "plt_tls_get_addr";
    "s2n_connection_dynamic_free_in_buffer";
    "s2n_connection_dynamic_free_out_buffer"];;

(* ------------------------------------------------------------------------- *)
(* Tactics and lemmas of the pieces: the resolution of a branch on a         *)
(* condition that the facts decide; an address pc + k is not NULL; the low   *)
(* byte of W2 and the low half of X0 as facts; the stack pointer after the   *)
(* code of a callee that is simulated in line.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_PCRES =
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; BIT_WORD_ZX;
             BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8; DIMINDEX_32;
             DIMINDEX_64; ARITH; WORD_ZX_0; VAL_WORD_0; COND_ID];;

let S2N_NEGW_NZ_PC = prove
 (`!pc k. pc + k < 2 EXP 64 /\ 0 < k
          ==> ~(word_add (word pc:int64) (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(pc + k) MOD 2 EXP 64 = pc + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_NEGW_W2_FACT k =
  SUBGOAL_THEN
   (subst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`]
          `read (W2 :> bottom_16 :> bottom_8) s = mode`) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    ALL_TAC];;

let S2N_NEGW_W0_FACT k =
  let sk = mk_var("s"^string_of_int k,`:armstate`) in
  W(fun (asl,_) ->
    let x = mk_comb(`read X0:armstate->int64`,sk) in
    let v = rhs(concl(snd(find (fun (_,th) ->
              is_eq(concl th) && lhand(concl th) = x) asl))) in
    SUBGOAL_THEN
     (mk_eq(mk_comb(`read W0:armstate->int32`,sk),
            mk_comb(`word_zx:int64->int32`,v)))
     (fun th -> ASSUME_TAC(CONV_RULE(RAND_CONV(TRY_CONV WORD_REDUCE_CONV))
                                    th)) THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

let S2N_NEGW_SP_FIX = prove
 (`!x:int64. word_add (word_sub x (word 32)) (word 32) = x`,
  CONV_TAC WORD_RULE);;

let S2N_NEGW_NORM = RULE_ASSUM_TAC(REWRITE_RULE[S2N_NEGW_SP_FIX]);;

(* the end of a path: the first or the second disjunct of the postcondition *)

let S2N_NEGW_CLOSE1 =
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[s2n_negw_frame] THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_RULE) THEN TRY(MESON_TAC[]);
    S2N_MONOTONE_MAYCHANGE_TAC];;

let S2N_NEGW_CLOSE2 =
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_RULE);
    S2N_MONOTONE_MAYCHANGE_TAC];;

(* the calls of the callees of the pieces *)

let S2N_NEGW_LTH = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;

let S2N_NEGW_CLOCK_SIM k =
  S2N_SUBROUTINE_SIM_TAC
   (S2N_NEGW_LTH, S2N_NEGW_EXEC,
    S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X1 s`; `pc:num`; `read X30 s`; `read SP s`; `cgf:int64`;
    `eloc:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* the checkpoint of the events, for a configuration without a callback: the *)
(* region (fr,frl) that the statement has for the callback is that of errno  *)

let S2N_NEGW_CHECKPOINT_SIM k =
  S2N_SUBROUTINE_SIM_TAC
   (S2N_NEGW_LTH, S2N_NEGW_EXEC,
    S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `read X1 s`; `mode:byte`; `config:int64`; `word 0:int64`;
    `sub:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `cgf:int64`; `eloc:int64`; `ea:int64`; `el:num`; `ev:num`;
    `eloc:int64`; `4`] k;;

(* ------------------------------------------------------------------------- *)
(* The prefix.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_PREFIX_STMT =
 `!pc returnaddress stackpointer conn blocked tga cgf tlsb eloc ea el ev
   x19_0 x20_0 x21_0 x22_0 x29_0.
     s2n_negw_geom pc stackpointer conn tlsb ea el eloc /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_default_monotonic_clock_clock_gettime_contract cgf eloc ea el ev
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read X19 s = x19_0 /\ read X20 s = x20_0 /\
               read X21 s = x21_0 /\ read X22 s = x22_0 /\
               read X29 s = x29_0 /\
               read (memory :> bytes8
                 (word_add conn (word s2n_connection__negotiate_in_use))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               (?st0 mode config sub.
                  s2n_negw_cfgsep pc stackpointer conn tlsb ea el eloc
                    config /\
                  read (memory :> bytes64
                    (word_add conn
                      (word
                        s2n_connection__handshake_event__handshake_start_ns)))
                    s = st0 /\
                  read (memory :> bytes8
                    (word_add conn (word s2n_connection__mode))) s = mode /\
                  read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s =
                  config /\
                  (~(config = word 0)
                   ==> read (memory :> bytes64(word_add config
                            (word s2n_config__subscriber))) s = sub /\
                       read (memory :> bytes64(word_add config
                            (word s2n_config__on_timing_checkpoint_cb))) s =
                       word 0)))
          (\s. (read PC s = word(pc + s2n_negotiate_impl) /\
                read X30 s = word(pc + s2n_negotiate + 88) /\
                read X0 s = conn /\ read X1 s = blocked /\
                read X19 s = conn /\ read X20 s = blocked /\
                read X21 s = x21_0 /\
                read X22 s = word_add conn (word 4096) /\
                read SP s = word_sub stackpointer (word 112) /\
                read X29 s = word_sub stackpointer (word 112) /\
                s2n_negw_frame (word_sub stackpointer (word 112)) x29_0
                  returnaddress x19_0 x20_0 x21_0 x22_0 s /\
                (?t0. read (memory :> bytes64
                  (word_add (word_sub stackpointer (word 112)) (word 96))) s =
                  t0) /\
                read (memory :> bytes8
                  (word_add conn (word s2n_connection__negotiate_in_use))) s =
                word 1) \/
               (read PC s = returnaddress /\ read X0 s = word 0xffffffff /\
                read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X29 s = x29_0 /\ read SP s = stackpointer /\
                read (memory :> bytes8
                  (word_add conn (word s2n_connection__negotiate_in_use))) s =
                word 1))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 448),448);
                      memory :> bytes(word_add conn
                        (word s2n_connection__negotiate_in_use),1);
                      memory :> bytes(word_add conn
                        (word
                          s2n_connection__handshake_event__handshake_start_ns),
                        8);
                      memory :> bytes(eloc,4)])`;;

let S2N_NEGW_PREFIX = prove(S2N_NEGW_PREFIX_STMT,
  let ex = S2N_NEGW_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_negw_geom; s2n_negw_cfgsep; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_exists(concl th))) THEN
  ARM_STEPS_TAC ex (1--3) THEN ARM_STEPS_TAC ex [4] THEN
  S2N_PC_TAC[VAL_EQ_0] THEN ARM_STEPS_TAC ex (5--9) THEN S2N_NEGW_PCRES THEN
  ARM_STEPS_TAC ex (10--16) THEN S2N_NEGW_CLOCK_SIM 17 THENL
   [ARM_STEPS_TAC ex [18] THEN S2N_NEGW_PCRES THEN
    ARM_STEPS_TAC ex (19--20) THEN
    ASM_CASES_TAC `st0:int64 = word 0` THEN S2N_NEGW_PCRES THENL
     [ARM_STEPS_TAC ex [21; 22] THEN S2N_ADRP_TAC THEN
      ARM_STEPS_TAC ex (23--27) THEN S2N_NEGW_W2_FACT 27 THEN
      SUBGOAL_THEN `~(word_add (word pc) (word 767232):int64 = word 0)`
        ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_NEGW_NZ_PC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `config:int64 = word 0` THENL
       [S2N_NEGW_CHECKPOINT_SIM 28 THEN ARM_STEPS_TAC ex [29] THEN
        S2N_NEGW_PCRES THEN ARM_STEPS_TAC ex (30--32) THEN S2N_NEGW_CLOSE1;
        FIRST_X_ASSUM(fun th ->
          if is_imp(concl th) &&
             lhand(concl th) = `~(config:int64 = word 0)`
          then MP_TAC th THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
          else failwith "no") THEN
        S2N_NEGW_CHECKPOINT_SIM 28 THEN ARM_STEPS_TAC ex [29] THEN
        S2N_NEGW_PCRES THEN ARM_STEPS_TAC ex (30--32) THEN S2N_NEGW_CLOSE1];
      ARM_STEPS_TAC ex (21--23) THEN S2N_NEGW_CLOSE1];
    ARM_STEPS_TAC ex [18] THEN S2N_NEGW_PCRES THEN
    ARM_STEPS_TAC ex (19--25) THEN S2N_NEGW_CLOSE2]);;

(* ------------------------------------------------------------------------- *)
(* The piece after the call of s2n_negotiate_impl up to the total time.      *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_SUFA_STMT =
 `!pc returnaddress stackpointer conn blocked rx cgf tlsb eloc ea el ev
   x19_0 x20_0 x21_0 x22_0 x29_0.
     s2n_negw_geom pc stackpointer conn tlsb ea el eloc /\
     s2n_default_monotonic_clock_clock_gettime_contract cgf eloc ea el ev
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate + 88) /\
               read X0 s = rx /\
               read X19 s = conn /\ read X20 s = blocked /\
               read X21 s = x21_0 /\
               read X22 s = word_add conn (word 4096) /\
               read SP s = word_sub stackpointer (word 112) /\
               read X29 s = word_sub stackpointer (word 112) /\
               s2n_negw_frame (word_sub stackpointer (word 112)) x29_0
                 returnaddress x19_0 x20_0 x21_0 x22_0 s /\
               read (memory :> bytes8
                 (word_add conn (word s2n_connection__negotiate_in_use))) s =
               word 1 /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes(ea,el)) s = ev /\
               (?w tt t0.
                  ~bit 15 (w:int32) /\
                  read (memory :> bytes64
                    (word_add (word_sub stackpointer (word 112)) (word 96)))
                    s = t0 /\
                  read (memory :> bytes32 conn) s = w /\
                  read (memory :> bytes64 (word_add conn (word 4248))) s =
                  tt))
          (\s. (read PC s = word(pc + s2n_negotiate + 156) /\
                read X21 s = word_zx (word_zx rx:int32) /\
                read X19 s = conn /\ read X20 s = blocked /\
                read X22 s = word_add conn (word 4096) /\
                read SP s = word_sub stackpointer (word 112) /\
                read X29 s = word_sub stackpointer (word 112) /\
                s2n_negw_frame (word_sub stackpointer (word 112)) x29_0
                  returnaddress x19_0 x20_0 x21_0 x22_0 s /\
                read (memory :> bytes8
                  (word_add conn (word s2n_connection__negotiate_in_use))) s =
                word 1) \/
               (read PC s = returnaddress /\ read X0 s = word 0xffffffff /\
                read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X29 s = x29_0 /\ read SP s = stackpointer /\
                read (memory :> bytes8
                  (word_add conn (word s2n_connection__negotiate_in_use))) s =
                word 1))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 448),448);
                      memory :> bytes(word_add conn (word 4248),8);
                      memory :> bytes(eloc,4)])`;;

let S2N_NEGW_SUFA = prove(S2N_NEGW_SUFA_STMT,
  let ex = S2N_NEGW_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_negw_geom; ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_negw_frame] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_exists(concl th))) THEN
  ARM_STEPS_TAC ex (1--5) THEN ARM_STEPS_TAC ex [6] THEN
  S2N_PC_TAC[VAL_EQ_0] THEN ARM_STEPS_TAC ex [7; 8] THEN S2N_NEGW_PCRES THEN
  ARM_STEPS_TAC ex (9--11) THEN S2N_NEGW_NORM THEN
  ARM_STEPS_TAC ex [12] THEN S2N_NEGW_PCRES THEN
  ARM_STEPS_TAC ex (13--14) THEN
  ARM_STEPS_TAC ex [15; 16; 17] THEN S2N_NEGW_PCRES THEN
  ARM_STEPS_TAC ex [18; 19] THEN S2N_NEGW_PCRES THEN
  ARM_STEPS_TAC ex (20--22) THEN S2N_NEGW_NORM THEN
  ARM_STEPS_TAC ex [23] THEN S2N_NEGW_PCRES THEN
  ARM_STEPS_TAC ex (24--27) THEN S2N_NEGW_CLOCK_SIM 28 THENL
   [ARM_STEPS_TAC ex [29] THEN S2N_NEGW_PCRES THEN
    ARM_STEPS_TAC ex (30--34) THEN S2N_NEGW_CLOSE1;
    ARM_STEPS_TAC ex [29] THEN S2N_NEGW_PCRES THEN
    ARM_STEPS_TAC ex (30--36) THEN S2N_NEGW_CLOSE2]);;

(* ------------------------------------------------------------------------- *)
(* The result -1 with s2n_errno S2N_ERR_IO_BLOCKED, of the type blocked.     *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_SUFB_STMT =
 `!pc returnaddress stackpointer conn blocked tga tlsb eloc ea el ev
   x19_0 x20_0 x21_0 x22_0 x29_0.
     s2n_negw_geom pc stackpointer conn tlsb ea el eloc /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate + 156) /\
               read X21 s = word 0xffffffff /\
               read X19 s = conn /\ read X20 s = blocked /\
               read X22 s = word_add conn (word 4096) /\
               read SP s = word_sub stackpointer (word 112) /\
               read X29 s = word_sub stackpointer (word 112) /\
               s2n_negw_frame (word_sub stackpointer (word 112)) x29_0
                 returnaddress x19_0 x20_0 x21_0 x22_0 s /\
               read (memory :> bytes8
                 (word_add conn (word s2n_connection__negotiate_in_use))) s =
               word 1 /\
               read (memory :> bytes32
                 (word_add tlsb (word tls_s2n_errno))) s =
               word S2N_ERR_IO_BLOCKED /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read X0 s = word 0xffffffff /\
               read X30 s = returnaddress /\
               read X19 s = x19_0 /\ read X20 s = x20_0 /\
               read X21 s = x21_0 /\ read X22 s = x22_0 /\
               read X29 s = x29_0 /\ read SP s = stackpointer /\
               read (memory :> bytes8
                 (word_add conn (word s2n_connection__negotiate_in_use))) s =
               word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                        (word s2n_connection__negotiate_in_use),1)])`;;

let S2N_NEGW_SUFB = prove(S2N_NEGW_SUFB_STMT,
  let ex = S2N_NEGW_EXEC in
  let gt k = S2N_SUBROUTINE_SIM_TAC
    (S2N_NEGW_LTH, ex, S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`word S2N_ERR_IO_BLOCKED:int32`; `pc:num`; `read X30 s`] k in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_negw_geom; ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_negw_frame] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t ->
         try fst(dest_const t) = "tls_get_addr_contract" with _ -> false))
         (concl th)
    then (ASSUME_TAC th THEN S2N_TLS_CONTRACTS_TAC th) else failwith "no") THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex [1] THEN S2N_NEGW_PCRES THEN
  S2N_RUN_TAC (ex, [layout "s2n_error_get_type",
                    (fun k -> S2N_NEGW_W0_FACT (k-1) THEN gt k)]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE));;

(* ------------------------------------------------------------------------- *)
(* The result 0: the end time, the event of the handshake (populate and send *)
(* for the embedded event) and the event checkpoint, which succeed because   *)
(* the structures are those of s2n_negw_ev and the configuration has no      *)
(* callbacks; then the flag is cleared and 0 returned.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_SUFD_STMT =
 `!pc returnaddress stackpointer conn blocked tga stf cgf tlsb eloc ea el ev
   x19_0 x20_0 x21_0 x22_0 x29_0.
     s2n_negw_geom pc stackpointer conn tlsb ea el eloc /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_get_key_exchange_group_strcmp_contract stf ea el ev /\
     s2n_default_monotonic_clock_clock_gettime_contract cgf eloc ea el ev
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_negotiate + 156) /\
               read X21 s = word 0 /\
               read X19 s = conn /\ read X20 s = blocked /\
               read X22 s = word_add conn (word 4096) /\
               read SP s = word_sub stackpointer (word 112) /\
               read X29 s = word_sub stackpointer (word 112) /\
               s2n_negw_frame (word_sub stackpointer (word 112)) x29_0
                 returnaddress x19_0 x20_0 x21_0 x22_0 s /\
               read (memory :> bytes8
                 (word_add conn (word s2n_connection__negotiate_in_use))) s =
               word 1 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_strcmp))) s = stf /\
               read (memory :> bytes64(word(pc + got_s2n_ecdhe))) s =
               word(pc + data_s2n_ecdhe) /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               s2n_negw_ev pc conn stackpointer tlsb eloc s /\
               (?mode st1.
                  read (memory :> bytes8
                    (word_add conn (word s2n_connection__mode))) s = mode /\
                  read (memory :> bytes64
                    (word_add conn
                      (word
                        s2n_connection__handshake_event__handshake_start_ns)))
                    s = st1))
          (\s. read PC s = returnaddress /\ read X0 s = word 0 /\
               read X30 s = returnaddress /\
               read X19 s = x19_0 /\ read X20 s = x20_0 /\
               read X21 s = x21_0 /\ read X22 s = x22_0 /\
               read X29 s = x29_0 /\ read SP s = stackpointer /\
               read (memory :> bytes8
                 (word_add conn (word s2n_connection__negotiate_in_use))) s =
               word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 448),448);
                      memory :> bytes(word_add conn
                        (word s2n_connection__negotiate_in_use),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake_event),32);
                      memory :> bytes(word_add conn
                        (word
                          s2n_connection__handshake_event__handshake_end_ns),
                        8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* a PC offset pc + a + b as pc + (a + b) (the other sums stay as they are: *)
(* the numerals in the statements of the callees are not folded)           *)

let S2N_NEGW_PCFOLD_CONV tm =
  match tm with
    Comb(Comb(Const("+",_),(Var("pc",_) as p)),
         (Comb(Comb(Const("+",_),a),b) as ab))
      when is_numeral a && is_numeral b ->
        AP_TERM (mk_comb(`(+):num->num->num`,p)) (NUM_ADD_CONV ab)
  | _ -> failwith "S2N_NEGW_PCFOLD_CONV";;

let S2N_NEGW_SUFD = prove(S2N_NEGW_SUFD_STMT,
  let ex = S2N_NEGW_EXEC in
  let pop_sim k = S2N_SUBROUTINE_SIM_TAC
   (S2N_NEGW_LTH, ex, S2N_NEGW_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `v:byte`; `sec:int64`; `cs:int64`; `csname:int64`;
    `kex:int64`; `h0:int64`; `h1:int64`; `curve:int64`; `cname:int64`;
    `cns:byte list`; `htype:int32`; `config:int64`; `override:int64`;
    `cpolicy:int64`; `n:num`; `ver:num->int64`; `pol:num->int64`;
    `grp0:int64`; `lab0:int64`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `stf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k
  and send_sim k = S2N_SUBROUTINE_SIM_TAC
   (S2N_NEGW_LTH, ex,
    S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `read X1 s`; `config:int64`; `sub:int64`; `word 0:int64`;
    `st1:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `eloc:int64`; `4`] k in
  let send k =
    let sk = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN `~(word_add conn (word 4216):int64 = word 0)` ASSUME_TAC
    THENL [S2N_NEGW_POP_EV_NZ_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     (subst [sk,`s:armstate`]
       `read (memory :> bytes64
          (word_add (word_add conn (word 4216)) (word 40))) s = st1`)
     ASSUME_TAC THENL
     [REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    send_sim k in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_negw_geom; s2n_negw_ev; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; s2n_negw_frame] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONV_TAC(DEPTH_CONV S2N_NEGW_PCFOLD_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th)))) THEN
  S2N_NEGW_POP_TABLE0_TAC THEN
  ARM_STEPS_TAC ex [1] THEN S2N_NEGW_PCRES THEN ARM_STEPS_TAC ex (2--7) THEN
  S2N_NEGW_POP_TABLE_TAC `s7:armstate` THEN pop_sim 8 THEN
  ARM_STEPS_TAC ex [9] THEN S2N_NEGW_PCRES THEN ARM_STEPS_TAC ex (10--12) THEN
  send 13 THEN
  ARM_STEPS_TAC ex [14] THEN S2N_NEGW_PCRES THEN
  ARM_STEPS_TAC ex [15; 16] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (17--19) THEN S2N_NEGW_W2_FACT 19 THEN
  SUBGOAL_THEN `~(word_add (word pc) (word 767248):int64 = word 0)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_NZ_PC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_NEGW_CHECKPOINT_SIM 20 THEN
  ARM_STEPS_TAC ex [21] THEN S2N_NEGW_PCRES THEN ARM_STEPS_TAC ex (22--27) THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    S2N_MONOTONE_MAYCHANGE_TAC]);;
