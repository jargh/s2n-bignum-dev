(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PIECE T23 OF s2n_handshake_read_io (S2N_RIO_T23_STMT of               *)
(* s2n_rio_stmts_spec.ml): an application data record (type 23) is in `in`;  *)
(* at the offset 640 the code tests the flag of expected early data (bit 9   *)
(* of the first word of the connection) and the renegotiation flag (bit 3   *)
(* of the byte at offset 2056); with both clear (S2N_RT23_BITS of            *)
(* s2n_rio_t23_spec.ml) it reports S2N_ERR_BAD_MESSAGE as the piece TX does, *)
(* sets the result to -1 and returns.                                        *)
(*                                                                           *)
(* The words that the code loads are ghosts (otherwise the simulation loses  *)
(* the flags of the tests); the postcondition and the frame are proved as   *)
(* in s2n_rio_tx_proof.ml (S2N_RT_FAIL_TAC of s2n_rio_rt_lib.ml).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t23_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rt_lib.ml";;

(* the facts of rdok: those of the failure exits and the two flags *)

let S2N_RT23_FACTS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) stackpointer g
    (ty:byte) (d:byte list) (p:bool) (k:num) (hb:byte list) (h':H) s.
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr
       live stackpointer g ty d p k hb h' s
     ==> (heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
          read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
          imp "__tls_get_addr" /\
          read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
            s = word 0 /\
          inpf (read (memory :> bytes(io,iol)) s) =
            tls_g_inp (s2n_rio_gf g k) /\
          outpf (read (memory :> bytes(io,iol)) s) =
            tls_g_S (s2n_rio_gf g k) /\
          tls_step P cfg fair_r fair_w g (s2n_rio_gf g k) OcFailed) /\
         ~bit 9 (read (memory :> bytes32 conn) s) /\
         ~bit 3 (read (memory :> bytes8 (word_add conn (word 2056))) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP S2N_RT_RDOK_FAIL_FACTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_RT23_BITS th)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_RT23_CORE =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_RT_EXEC in
  let run = S2N_RUN_TAC (S2N_RT_EXEC,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let zx = [WORD_ZX_ZX_32_64; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
            DIMINDEX_64; ARITH] in
  GHOST_INTRO_TAC `w0v:int32` `read (memory :> bytes32 conn)` THEN
  GHOST_INTRO_TAC `b2056:byte`
    `read (memory :> bytes8 (word_add conn (word 2056)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_RT_STACK_DENORM_TAC THEN
  ARM_STEPS_TAC S2N_RT_EXEC (1--2) THEN S2N_PC_TAC zx THEN run THEN
  S2N_PC_TAC zx THEN run THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC WORD_RULE;
    REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV];;

let S2N_RIO_T23 =
  prove(S2N_RIO_T23_STMT,
        S2N_RT_FAIL_TAC
          [`~bit 9 (read (memory :> bytes32 conn) s)`;
           `~bit 3 (read (memory :> bytes8 (word_add conn (word 2056))) s)`]
          S2N_RT23_FACTS S2N_RT23_CORE);;
