(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PROOF OF s2n_handshake_read_io, the driver of the reads of the        *)
(* handshake (S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT   *)
(* of s2n_handshake_read_io_spec.ml): the parts of the function are the      *)
(* statements of s2n_rio_stmts_spec.ml (assumed there, proved in their own   *)
(* files):                                                                   *)
(*  - the prologue and the call of s2n_connection_is_quic_enabled (the       *)
(*    head invariant is carried by BLIND_HEAD);                              *)
(*  - the call of s2n_read_full_record: RD (s2n_rio_rd_proof.ml, from        *)
(*    RD_TLS and RD_SPECIAL), with the outcomes: the exit class (the escape),*)
(*    a failed read (the error is read from the thread-local block: the      *)
(*    trial decryption of early data leaves through the unclaimed site at    *)
(*    +564, any other failure returns -1 with the invariant of the failed    *)
(*    outcome carried by BLIND_RDF), and a record in `in` (s2n_rio_rdok);    *)
(*  - for a record: the event checkpoint (the callback of the configuration  *)
(*    is NULL, so the result is 0: s2n_cfg_ok), then the dispatch on its     *)
(*    type to the tails T22 (handshake), T20 (change_cipher_spec), T21       *)
(*    (alert), T23 (application data) and TX (any other type), with s2n_rio_ *)
(*    rdok carried by BLIND_REC (the segments of the dispatch use the frame  *)
(*    below the frame of the function).                                      *)
(* The proof is a sequence of steps on the goal stack (refine(by tac)), as   *)
(* some of the statements used are assumed (an assumed theorem has a         *)
(* hypothesis, which VALID does not accept): the hypotheses of the theorem   *)
(* are the statements of the parts and of the callees.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_main_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rd_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_checkpoint_send_spec.ml";;

let s2n_rio_tail_inst th = fun asl -> S2N_RIO_INST th [`ty:byte`; `d:byte
  list`; `p:bool`; `k:num`; `hb:byte list`; `h':H`] asl;;

let s2n_rio_t22_inst = s2n_rio_tail_inst S2N_RIO_T22 and s2n_rio_t20_inst =
  s2n_rio_tail_inst S2N_RIO_T20
and s2n_rio_t21_inst = s2n_rio_tail_inst S2N_RIO_T21 and s2n_rio_t23_inst =
  s2n_rio_tail_inst S2N_RIO_T23
and s2n_rio_tx_inst = s2n_rio_tail_inst S2N_RIO_TX;;

let S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  let ee = s2n_rio_ee and top_gl = s2n_rio_top_gl
  and top_asl = s2n_rio_top_asl in
g S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;
ee (REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MAP_EVERY ASSUME_TAC (CONJUNCTS
      th)));
ee S2N_RIO_ENV1_TAC;
ee (ASM_CASES_TAC s2n_rio_pure THENL
 [ALL_TAC;
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC `\s:armstate. F` THEN CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[S2N_RIO_HEAD_ABS; s2n_rio_pf];
    MATCH_ACCEPT_TAC S2N_RIO_ENSURES_FALSE_PRE]]);
let rd_rest = list_mk_conj (tl (tl (conjuncts s2n_rio_rd_pre_t))) in
ee (S2N_RIO_SEQ_TAC `pc + 431804` (mk_abs(`s:armstate`,rd_rest)));
ee CONJ_TAC;
(* goal 1: the prologue and the quic test, with the frame of the stack *)
ee (MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC s2n_rio_c_stk THEN
  CONJ_TAC THENL [S2N_RIO_SUBSUMED_TAC; ALL_TAC]);
ee (S2N_RIO_INV_TAC s2n_rio_j1_conjs
      [`~bit 2 (read (memory :> bytes8 conn) s)`;
       `~bit 1 (read (memory :> bytes8 (read (memory :> bytes64 (word_add conn
         (word 8))) s)) s)`;
       `nonoverlapping (conn:int64,4280) (word_sub (stackpointer:int64) (word
         (sk + 130832)),sk + 130832)`;
       `nonoverlapping (read (memory :> bytes64 (word_add conn (word 8)))
         s,552) (word_sub stackpointer (word (sk + 130832)),sk + 130832)`]
      blind_head
      (FIRST [
         FIRST_ASSUM(fun th -> if has_const_named "s2n_drv_head" (concl th)
           then STRIP_ASSUME_TAC(MATCH_MP S2N_RIO_HEAD_QUIC th) else NO_TAC)
           THEN FIRST_ASSUM ACCEPT_TAC;
         S2N_RIO_FROM_LEMMA s2n_rio_head_apart_th]));
ee (GHOST_INTRO_TAC `cfl:byte` `read (memory :> bytes8 conn)` THEN
    GHOST_INTRO_TAC `cfg0:int64` `read (memory :> bytes64 (word_add conn (word
      8)))` THEN
    GHOST_INTRO_TAC `ffl:byte` `read (memory :> bytes8 cfg0)`);
ee S2N_RIO_ENV2_TAC;
ee (ENSURES_INIT_TAC "s0");
ee S2N_PCREL_MEMORY_TAC;
ee (ARM_STEPS_TAC S2N_RIO_EXEC (1--7));
ee (S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RIO_EXEC,
  S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  [`conn:int64`; `cfl:byte`; `cfg0:int64`; `ffl:byte`; `pc:num`; `read X30 s`]
  8);
ee (ARM_STEPS_TAC S2N_RIO_EXEC [9]);
ee S2N_RIO_STACK_NORM_TAC;
ee (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);
ee (CONJ_TAC THENL [CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REFL_TAC; ALL_TAC]);
ee S2N_RIO_FRAME_TAC;
let rd_th0 = fun (asl:(string*thm)list) ->
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (S2N_RIO_INST S2N_RIO_RD [] asl) in
let (asl2,w2) = top_gl () in
let rd_th = rd_th0 asl2 in
let rd_args = snd(strip_comb(concl rd_th)) in
let rd_post_abs = el 2 rd_args in
let rd_post_body = snd(dest_abs rd_post_abs) in
let (rd_esc,rd_rest_t) = dest_disj rd_post_body in
let sv = `s:armstate` in
ee (MATCH_MP_TAC S2N_RIO_SEQ_DISJ THEN EXISTS_TAC (mk_abs(sv,rd_esc)) THEN
  EXISTS_TAC (mk_abs(sv,rd_rest_t)));
ee (REPEAT CONJ_TAC);
ee (W(fun (asl,w) -> ACCEPT_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rand w))));
ee (CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN ALLOC_SUBSUMED_ID_TAC);
ee (CONV_TAC(DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN W(fun
  (asl,w) -> ACCEPT_TAC (rd_th0 asl)));
(* goal 4: B -> R: split B into the failing (F) and the successful (S)
   outcome *)
ee (CONV_TAC(DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_ADD_CONV));
let (asl,w) = top_gl () in
let (sv,bb) = dest_abs(el 1 (snd(strip_comb w))) in
let cs = conjuncts bb in
let front = butlast cs and lst = last cs in
let (d1,d2) = dest_disj lst in
let bF = list_mk_conj (front @ [d1]) and bS = list_mk_conj (front @ [d2]) in
ee (MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(sv,mk_disj(bF,bS))) THEN CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT;
      MATCH_MP_TAC S2N_RIO_ENSURES_OR THEN CONJ_TAC]);
(* F: the read failed *)
ee (REWRITE_TAC[RIGHT_AND_EXISTS_THM] THEN
    MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `g':tls_ghost` THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `h':H` THEN
    CONV_TAC(DEPTH_CONV BETA_CONV));
let q3 = parse_term ("((read PC s = returnaddress /\\ read SP s = \
  stackpointer /\\ read X29 s = x29_0 /\\ read X30 s = returnaddress /\\ read \
  X19 s = x19_0 /\\ read X20 s = x20_0 /\\ read X21 s = x21_0 /\\ read X22 s \
  = x22_0 /\\ read X23 s = x23_0 /\\ read X24 s = x24_0 /\\ read X25 s = \
  x25_0 /\\ read X26 s = x26_0 /\\ read X27 s = x27_0 /\\ read X28 s = x28_0 \
  /\\ read X0 s = word 0xffffffff) \\/ (read PC s = word (pc + 431860) \
  /\\ read X0 s = word 335544399 /\\ read (memory :> bytes32 (word_add tlsb \
  (word tls_s2n_errno))) s = word 335544399)) /\\ read (memory :> \
  bytes(ea,el)) s = ev /\\ s2n_rio_rdf pc imp hs12 sm12 pkv ka kl mds mdr \
  blkv aeadv (cipv:num->int64->C option) kv P cfg fair_r fair_w conn recvf \
  sendf rctx sctx tlsb eloc io iol inpf outpf (heap_repr:H->armstate->bool) \
  (live:H->(int64#num)list) g (g':tls_ghost) (h':H) s") in
ee (MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC
  (mk_abs(`s:armstate`,q3)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THENL
       [DISJ1_TAC THEN EXISTS_TAC `g':tls_ghost` THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               MATCH_MP_TAC S2N_RIO_RD_POST_OF_RDF THEN EXISTS_TAC `h':H` THEN
               CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISJ2_TAC THEN DISJ2_TAC THEN
        MP_TAC(SPECL (map s2n_rv ["pc";"imp";"hs12";"sm12";"pkv";"ka";"kl";
                  "mds";"mdr";"blkv";"aeadv";"cipv";"kv";"P";"cfg";"fair_r";
                  "fair_w";"conn";"recvf";"sendf";"rctx";"sctx";"tlsb";"eloc";
                  "io";"iol";"inpf";"outpf";"heap_repr";"live";"g"] @
                 [`g':tls_ghost`; `h':H`; `s:armstate`])
                S2N_RIO_UFAIL_TRIAL) THEN
        DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);
ee (MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC s2n_rio_c_stk THEN
  CONJ_TAC THENL [S2N_RIO_SUBSUMED_TAC; ALL_TAC]);
let jcs3 = let cs = conjuncts q3 in [el 1 cs; el 2 cs] in
ee (S2N_RIO_INV_TAC jcs3
      [`read (memory :> bytes64(word(pc + got_tls_get_addr))) s = imp
        "__tls_get_addr"`;
       `read (memory :> bytes(ea,el)) s = ev`]
      blind_rdf
      (FIRST_ASSUM(fun th -> if has_const_named "s2n_rio_rdf" (concl th) then
        ACCEPT_TAC(MATCH_MP S2N_RIO_RDF_GOT th) else NO_TAC)));
ee (GHOST_INTRO_TAC `en:int32` `read (memory :> bytes32 (word_add tlsb (word
  32)))`);
ee S2N_RIO_ENV2_TAC;
ee (ENSURES_INIT_TAC "s0");
ee S2N_PCREL_MEMORY_TAC;
ee (FIRST_ASSUM(fun th -> if has_const_named "tls_get_addr_contract" (concl th)
  then S2N_TLS_CONTRACTS_TAC th else NO_TAC));
ee (S2N_RUN_TAC (S2N_RIO_EXEC, []));
ee (ASM_CASES_TAC `en = word 335544399:int32`);
(* the trial decryption: the site at +564 *)
ee (S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]);
ee (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);
(* trial case: the exit at +564 *)
ee (CONJ_TAC THENL [DISJ2_TAC THEN CONV_TAC WORD_BLAST; S2N_RIO_FRAME_TAC]);
(* other errors: the epilogue with the result -1 *)
ee (S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]);
ee S2N_RIO_STACK_DENORM_TAC;
ee (S2N_RUN_TAC (S2N_RIO_EXEC, []));
ee (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);
ee (CONJ_TAC THENL [FIRST [CONV_TAC WORD_RULE; DISJ1_TAC THEN CONV_TAC
  WORD_RULE]; S2N_RIO_FRAME_TAC]);
(* ===================== S: the checkpoint and the dispatch ================ *)
(* pull the existentials of the read outcome out *)
ee (REWRITE_TAC[RIGHT_AND_EXISTS_THM] THEN
    MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `ty:byte` THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `d:byte list` THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `p:bool` THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `k:num` THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `hb:byte list` THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `h':H` THEN
      CONV_TAC(DEPTH_CONV BETA_CONV));
(* the segment from the read to the dispatch: sequence at +460 *)

let mid_a_t = s2n_rio_tail_pre 460 "read X0 s = word_zx (ty:byte)" in
ee (S2N_RIO_SEQ2_TAC (mk_abs(`s:armstate`,mid_a_t)));
ee CONJ_TAC;
(* the frame below the frame of the function and the invariant of the read *)
ee (MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC s2n_rio_c_low THEN
  CONJ_TAC THENL [S2N_RIO_SUBSUMED_TAC; ALL_TAC]);
ee (S2N_RIO_INV_TAC [`read (memory :> bytes(ea,el)) s = ev`;
       hd (filter (fun t -> has_const_named "s2n_rio_rdok" t) (conjuncts
         (snd(dest_abs (el 1 (snd(strip_comb (snd(top_gl ())))))))))]
     [`read (memory :> bytes(ea,el)) s = ev`;
      `read (memory :> bytes64(word(pc + got_tls_get_addr))) s = imp
        "__tls_get_addr"`;
      `read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
        word 0`;
      `read (memory :> bytes64(word(pc + got_clock_gettime))) s = imp
        "clock_gettime"`;
      `read (memory :> bytes64 (word_add (read (memory :> bytes64 (word_add
        conn (word 8))) s) (word s2n_config__on_timing_checkpoint_cb))) s =
        word 0`;
      `read (memory :> bytes32 (word_add (word_sub stackpointer (word 112))
        (word 76))) s = word 0`;
      `read (memory :> bytes8 (word_add (word_sub stackpointer (word 112))
        (word 75))) s = ty`;
      `nonoverlapping (conn:int64,s2n_connection_size) (word_sub stackpointer
        (word (sk + 130832)):int64,sk + 130832)`;
      `nonoverlapping (read (memory :> bytes64 (word_add conn (word 8)))
        s,s2n_config_size) (word_sub stackpointer (word (sk + 130832)):int64,sk
        + 130832)`;
      `nonoverlapping (conn:int64,s2n_connection_size) (eloc:int64,4)`;
      `nonoverlapping (read (memory :> bytes64 (word_add conn (word 8)))
        s,s2n_config_size) (eloc:int64,4)`]
     blind_rec s2n_rio_rdok_dtac);
(* ghosts of the call, initial state, facts of the call *)
ee (GHOST_INTRO_TAC `config:int64` `read (memory :> bytes64 (word_add conn
  (word 8)))` THEN
    GHOST_INTRO_TAC `sub:int64` `read (memory :> bytes64 (word_add config (word
      s2n_config__subscriber)))` THEN
    GHOST_INTRO_TAC `role:byte` `read (memory :> bytes8 (word_add conn (word
      92)))`);
ee S2N_RIO_ENV2_TAC;
ee (ENSURES_INIT_TAC "s0");
ee S2N_PCREL_MEMORY_TAC;
ee S2N_RIO_CLOCK_CONTRACT_TAC;
ee (ARM_STEPS_TAC S2N_RIO_EXEC (1--4) THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC
  S2N_RIO_EXEC (5--6));
(* the call of s2n_event_checkpoint_send (the callback is NULL: result 0) *)
ee (SUBGOAL_THEN `aligned 16 (word_sub stackpointer (word 112):int64)`
  ASSUME_TAC THENL [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN
  ASM_REWRITE_TAC[]; ALL_TAC]);
ee (SUBGOAL_THEN `~(word_add (word pc) (word 765416):int64 = word 0)`
  ASSUME_TAC THENL
 [REWRITE_TAC[GSYM WORD_ADD] THEN
  SUBGOAL_THEN `pc + 765416 < 2 EXP dimindex(:64)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_64] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `pc + 846976 <= 2 EXP
      64`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[WORD_EQ_0] THEN ARITH_TAC;
  ALL_TAC]);
let ck_th = SPECL [`conn:int64`; `word_add (word pc) (word 765416):int64`;
  `role:byte`; `config:int64`; `word 0:int64`; `sub:int64`; `pc:num`; `read X30
  s6`; `word_sub stackpointer (word 112):int64`; `imp "__tls_get_addr":int64`;
  `tlsb:int64`; `imp "clock_gettime":int64`; `eloc:int64`; `ea:int64`;
  `el:num`; `ev:num`; `eloc:int64`; `4`]
  S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
ee (MP_TAC ck_th THEN ASM_REWRITE_TAC[]);
let ant0 = lhand (lhand (snd (top_gl ()))) in
b ();
ee (SUBGOAL_THEN ant0 ASSUME_TAC THENL [REWRITE_TAC[ALL] THEN REPEAT (CONJ_TAC
  ORELSE DISCH_TAC) THEN NONOVERLAPPING_TAC; ALL_TAC]);
ee (S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RIO_EXEC,
  S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  [`conn:int64`; `word_add (word pc) (word 765416):int64`; `role:byte`;
    `config:int64`; `word 0:int64`; `sub:int64`; `pc:num`; `read X30 s`;
    `word_sub stackpointer (word 112):int64`; `imp "__tls_get_addr":int64`;
    `tlsb:int64`; `imp "clock_gettime":int64`; `eloc:int64`; `ea:int64`;
    `el:num`; `ev:num`; `eloc:int64`; `4`] 7);
ee (REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
  bottom_16; bottom_8; bottomhalf; READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);
ee (ARM_STEPS_TAC S2N_RIO_EXEC (8--12));
ee (FIRST_X_ASSUM(fun th -> if has_const_named "s2n_rio_pf" (concl th) then
  ASSUME_TAC(REWRITE_RULE[s2n_rio_pf] th) else NO_TAC));
ee (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]);
ee (CONJ_TAC THENL [CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REPEAT CONJ_TAC THEN
  FIRST [REFL_TAC; CONV_TAC WORD_BLAST]; S2N_RIO_FRAME_TAC]);
(* ---- the dispatch: one case per type of record ---- *)
s2n_rio_case `\s:armstate. ty = word 22:byte` s2n_rio_t22_inst 2;
s2n_rio_case `\s:armstate. ty = word 20:byte` s2n_rio_t20_inst 5;
s2n_rio_case `\s:armstate. ty = word 21:byte` s2n_rio_t21_inst 7;
s2n_rio_case `\s:armstate. ty = word 23:byte` s2n_rio_t23_inst 5;
(* the other types: two sub-cases of the comparison with 22 *)
ee (CONV_TAC(DEPTH_CONV BETA_CONV));
let thx = s2n_rio_tx_inst (top_asl ()) in
let prex = el 1 (snd(strip_comb(concl thx))) in
ee (S2N_RIO_SEQ2_TAC prex);
ee CONJ_TAC;
ee S2N_RIO_DISPATCH_START_TAC;
ee (S2N_RIO_INV_TAC (s2n_rio_rec_jcs ()) [`T`] blind_rec S2N_RIO_NOEXTRA_DTAC);
ee (ENSURES_INIT_TAC "s0");
ee S2N_RIO_NORM_ASSUMS_TAC;
ee (ASM_CASES_TAC `22 < val (ty:byte)`);
ee (ARM_STEPS_TAC S2N_RIO_EXEC (1--2));
ee (S2N_PC_TAC pcrules);
ee (ARM_STEPS_TAC S2N_RIO_EXEC (3--3));
ee (S2N_PC_TAC pcrules);
ee (ARM_STEPS_TAC S2N_RIO_EXEC (4--5));
ee (S2N_PC_TAC pcrules);
ee S2N_RIO_DISPATCH_END_TAC;
ee (ARM_STEPS_TAC S2N_RIO_EXEC (1--2));
ee (S2N_PC_TAC pcrules);
ee (ARM_STEPS_TAC S2N_RIO_EXEC (3--3));
ee (S2N_PC_TAC pcrules);
ee (ARM_STEPS_TAC S2N_RIO_EXEC (4--5));
ee (S2N_PC_TAC pcrules);
ee (ARM_STEPS_TAC S2N_RIO_EXEC (6--7));
ee (S2N_PC_TAC pcrules);
ee S2N_RIO_DISPATCH_END_TAC;
ee (S2N_RIO_TAIL_ACCEPT_TAC s2n_rio_tx_inst);
(* the escape *)
ee (GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);
  top_thm ();;
