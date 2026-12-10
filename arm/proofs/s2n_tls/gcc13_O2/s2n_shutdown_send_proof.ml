(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_shutdown_send_spec.ml: the error reports for  *)
(* NULL arguments, the test of the I/O callbacks, s2n_atomic_flag_set, the   *)
(* first s2n_flush (with the record view of the connection put together     *)
(* after write_closed is set), s2n_atomic_flag_test and the test of          *)
(* alert_sent, s2n_timer_elapsed and the comparison with the delay (split on *)
(* the time that the clock gave), s2n_alerts_write_error_or_close_notify and *)
(* the second s2n_flush (by instances of its theorem for out empty or        *)
(* holding the record of the alert from its start). The paths are split by   *)
(* the NULL tests, the callbacks, ear, bit 0 of alert_sent and QUIC.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_shutdown_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SHUTDOWN_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_shutdown_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the records of an appended list of fragments; the record view    *)
(* from 2112 after write_closed is set; the low byte of the flags; sublists; *)
(* the value of a 32-bit cursor as a 64-bit offset.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SS_RECORDS_APPEND = prove
 (`!rcd nxt (l1:(byte#byte list)list) l2 sv.
     s2n_records_gcc13_O2 rcd nxt sv (APPEND l1 l2) =
     APPEND (s2n_records_gcc13_O2 rcd nxt sv l1)
            (s2n_records_gcc13_O2 rcd nxt
              (s2n_record_state_gcc13_O2 nxt sv l1) l2) /\
     s2n_record_state_gcc13_O2 nxt sv (APPEND l1 l2) =
     s2n_record_state_gcc13_O2 nxt (s2n_record_state_gcc13_O2 nxt sv l1) l2`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`h:byte#byte list`,`h:byte#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2;
                  APPEND_ASSOC]);;

let S2N_SS_SUB_LIST_APPEND_RIGHT = prove
 (`!(l:A list) r m.
     SUB_LIST(0,LENGTH l + m) (APPEND l r) = APPEND l (SUB_LIST(0,m) r)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_SS_SUB_LIST_NIL = prove
 (`!m n. SUB_LIST(m,n) ([]:A list) = []`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUB_LIST_TRIVIAL THEN
  REWRITE_TAC[LENGTH; LE_0]);;

let S2N_SS_VAL_WORD32 = prove
 (`!x:int32. val(word(val x):int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_SS_FLUSH_ALERTS0 = prove
 (`!q. s2n_flush_alerts_gcc13_O2 q (word 0) = []`,
  REWRITE_TAC[s2n_flush_alerts_gcc13_O2]);;

let S2N_SS_HI = prove
 (`!d e:int64. (val e <= val d /\ ~(d = e)) <=> val e < val d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC);;

let S2N_SS_BYTELIST0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

(* ------------------------------------------------------------------------- *)
(* The instances of the theorem of s2n_flush for its second call: no pending *)
(* alert, out from its start (read cursor 0), and out empty.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SS_FLUSH_VARS =
  fst(strip_forall S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT);;

let S2N_SS_FLUSH_RC0 =
  let th = INST [`word 0:int32`,`orc:int32`; `word 0:byte`,`w:byte`]
             (SPEC_ALL S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let th' = REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; SUB_0; LE_0] th in
  GENL (filter (fun v -> not(mem v [`orc:int32`; `w:byte`]))
               S2N_SS_FLUSH_VARS) th';;

let S2N_SS_FLUSH_EMPTY =
  let th = INST [`word 0:int32`,`orc:int32`; `word 0:int32`,`owc:int32`;
                 `[]:byte list`,`p:byte list`; `word 0:byte`,`w:byte`]
             (SPEC_ALL S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let th' = REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; SUB_0; LE_0; LE_REFL;
                         S2N_SS_BYTELIST0; LENGTH; APPEND;
                         ADD_CLAUSES] th in
  GENL (filter (fun v -> not(mem v [`orc:int32`; `owc:int32`;
                                    `p:byte list`; `w:byte`]))
               S2N_SS_FLUSH_VARS) th';;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

(* The record of the closing alert written by the alerts function            *)

let S2N_SS_ALERT =
  `tls_alert(s2n_alerts_write_alert_gcc13_O2 w r)`;;

let S2N_SS_REC =
  `(rcd:num->byte->byte list->byte list)
     (read (memory :> bytes(sa,8)) s) (word 21)
     (tls_alert(s2n_alerts_write_alert_gcc13_O2 w r))`;;

let S2N_SS_STATE k = mk_var("s"^string_of_int k,`:armstate`);;

let S2N_SS_VALUE asl t =
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = t) asl)));;

(* The first call of s2n_flush, at the step k, after write_closed is set     *)

let S2N_SS_FLUSH1_TAC k =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_SHUTDOWN_SEND_GCC13_O2_EXEC,
    S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `blocked:int64`; `cfl:int32`; `cfg:int64`; `fflags:byte`;
    `wrn:byte`; `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
    `p:byte list`; `wbo:int64`; `sendf:int64`; `ctx:int64`; `cv1:num`;
    `mx:num`; `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `8`; `sv:num`; `st:num`;
    `ovr:int32`; `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`;
    `ip:int64`; `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`;
    `ra:int64`; `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`;
    `riv:byte`; `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`;
    `actx:int64`; `encf:int64`; `a:num`; `k:byte list`; `mst:num`;
    `ka:int64`; `kl:num`; `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `io:int64`; `iol:num`; `outp:num->byte list`;
    `intr:num->num`] k THEN
  TRY s2n_rwh_view_back_tac;;

(* The call of the alerts function, at the step k; after it, the record (if  *)
(* any) at the start of the buffer of out, disjoint from the connection      *)

let S2N_SS_ALERTS_TAC k =
  SUBGOAL_THEN `val(word 0:int32) <= val(word 0:int32) /\
                val(word 0:int32) <= val(osize:int32) /\
                val(word 0:int32) + 24 <= val(osize:int32) /\
                val(odata:int64) + val(word 0:int32) + 5 < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0; LE_0; LE_REFL; ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_SHUTDOWN_SEND_GCC13_O2_EXEC,
    S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `cfl:int32`; `cfg:int64`; `fflags:byte`;
    `w:byte`; `r:byte`; `odata:int64`; `osize:int32`; `word 0:int32`;
    `word 0:int32`; `read (memory :> bytes(sa,8)) s`; `cv1:num`; `mx:num`;
    `rcd:num->byte->byte list->byte list`; `nxt:num->byte->byte list->num`;
    `sa:int64`; `8`; `ovr:int32`; `mfl:int16`; `htype:int32`; `mode:int32`;
    `spv:byte`; `ip:int64`; `cp:int64`; `spp:int64`; `cpar:int64`;
    `cs:int64`; `ra:int64`; `c:int64`; `flg:int32`; `cty:int32`;
    `fiv:byte`; `riv:byte`; `tag:byte`; `ivp:int64`; `ivb:byte list`;
    `keyp:int64`; `actx:int64`; `encf:int64`; `a:num`; `k:byte list`;
    `read (memory :> bytes(ka,kl)) s`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES; WORD_ADD_0]) THEN
  TRY s2n_rwh_view_back_tac;;

(* The second call of s2n_flush, at the step k, for out empty (QUIC) or     *)
(* holding the record of the alert                                           *)

let S2N_SS_FLUSH2_ARGS owc p =
  [`conn:int64`; `blocked:int64`; `cfl:int32`; `cfg:int64`; `fflags:byte`;
   `odata:int64`; `osize:int32`] @ owc @ p @
  [`read (memory :> bytes64(word_add conn (word 2104))) s`;
   `sendf:int64`; `ctx:int64`; `cv1:num`; `mx:num`;
   `rcd:num->byte->byte list->byte list`; `nxt:num->byte->byte list->num`;
   `sa:int64`; `8`; `read (memory :> bytes(sa,8)) s`;
   `read (memory :> bytes(io,iol)) s`; `ovr:int32`; `mfl:int16`;
   `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`; `cp:int64`;
   `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`; `c:int64`;
   `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`; `tag:byte`;
   `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`; `encf:int64`;
   `a:num`; `k:byte list`; `read (memory :> bytes(ka,kl)) s`; `ka:int64`;
   `kl:num`; `aeadv:num->int64->(num#byte list)option`;
   `blkv:num->int64->num option`; `cipv:num->int64->C option`;
   `ko:num->K`;
   `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
   `eloc:int64`; `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`; `io:int64`; `iol:num`; `outp:num->byte list`;
   `intr:num->num`];;

let S2N_SS_FLUSH2_TAC k =
  W(fun (asl,w) ->
    let s = S2N_SS_STATE (k-1) in
    let wc = S2N_SS_VALUE asl
      (mk_comb(`read (memory :> bytes32(word_add conn (word 1780)))`,s)) in
    if wc = `word 0:int32` then
      S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
        S2N_SHUTDOWN_SEND_GCC13_O2_EXEC, S2N_SS_FLUSH_EMPTY)
       (S2N_SS_FLUSH2_ARGS [] []) k
    else
      let lenrec = rand wc in
      let rc = rand lenrec in
      let owc = mk_comb(`word:num->int32`,lenrec) in
      SUBGOAL_THEN (mk_eq(mk_comb(`val:int32->num`,owc),lenrec))
       ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
        MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN
        UNDISCH_TAC (mk_binop `(<=):num->num->bool` lenrec
                              `val(osize:int32)`) THEN ARITH_TAC;
        ALL_TAC] THEN
      S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
        S2N_SHUTDOWN_SEND_GCC13_O2_EXEC, S2N_SS_FLUSH_RC0)
       (S2N_SS_FLUSH2_ARGS [owc] [rc]) k) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_SS_FLUSH_ALERTS0; s2n_records_gcc13_O2;
                              s2n_record_state_gcc13_O2; APPEND_NIL;
                              LENGTH; ADD_CLAUSES]) THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN
  TRY s2n_rwh_view_back_tac;;

(* The call of s2n_flush at the step k: the first or the second              *)

let S2N_SS_FLUSH_TAC k =
  W(fun (asl,w) ->
    let s = S2N_SS_STATE (k-1) in
    let rc = try S2N_SS_VALUE asl
      (mk_comb(`read (memory :> bytes32(word_add conn (word 1776)))`,s))
             with Failure _ -> `orc:int32` in
    if rc = `word 0:int32` then S2N_SS_FLUSH2_TAC k
    else S2N_SS_FLUSH1_TAC k);;

(* The call of s2n_timer_elapsed at the step k                               *)

let S2N_SS_TIMER_TAC k =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_SHUTDOWN_SEND_GCC13_O2_EXEC,
    S2N_TIMER_ELAPSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `read X2 s`; `clk:int64`; `cctx:int64`;
    `time0:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `fr:int64`; `frl:num`;
    `cgf:int64`] k;;

(* Simulation of a path, resolving at most n branches; at the comparison of *)
(* the elapsed time e with the delay, split on val e < val delay (with the   *)
(* existential facts that the postcondition uses)                            *)

let S2N_SS_GO_TAC =
  let ex = S2N_SHUTDOWN_SEND_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and fs = sim S2N_ATOMIC_FLAG_SET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ft = sim S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_atomic_flag_set",
    (fun k -> fs [`read X0 s`; `pc:num`; `read X30 s`] k);
    layout "s2n_atomic_flag_test",
    (fun k -> ft [`read X0 s`; `ear:int32`; `pc:num`; `read X30 s`] k);
    layout "s2n_flush", S2N_SS_FLUSH_TAC;
    layout "s2n_timer_elapsed", S2N_SS_TIMER_TAC;
    layout "s2n_alerts_write_error_or_close_notify", S2N_SS_ALERTS_TAC]) in
  let pcres =
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; BIT_WORD_ZX;
               BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8; DIMINDEX_32;
               DIMINDEX_64; ARITH; WORD_ZX_0; VAL_WORD_0;
               S2N_WORD_HI_LEMMA; S2N_SS_HI] in
  let timesplit =
    W(fun (asl,w) ->
      let s = rand w in
      let e = S2N_SS_VALUE asl (mk_comb(`read X0:armstate->int64`,s)) in
      let tm = mk_binop `(<):num->num->bool`
                 (mk_comb(`val:int64->num`,e)) `val(delay:int64)` in
      let t = lhand e in
      ASM_CASES_TAC tm THENL
       [SUBGOAL_THEN
         (mk_exists(`t:int64`,
           subst [`t:int64`,t] tm)) ASSUME_TAC THENL
         [EXISTS_TAC t THEN ASM_REWRITE_TAC[]; ALL_TAC];
        SUBGOAL_THEN
         (mk_exists(`t:int64`,
           mk_binop `(<=):num->num->bool` `val(delay:int64)`
            (mk_comb(`val:int64->num`,subst [`t:int64`,t] e))))
         ASSUME_TAC THENL
         [EXISTS_TAC t THEN ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC]]) in
  let rec go n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = S2N_SS_VALUE asl pct in
      if v = `returnaddress:int64` then ALL_TAC
      else
        (TRY(pcres THEN
             W(fun (asl,w) ->
               let v' = S2N_SS_VALUE asl
                         (mk_comb(`read PC:armstate->int64`,rand w)) in
               if is_cond v' then FAIL_TAC "unresolved" else ALL_TAC)) THEN
         W(fun (asl,w) ->
           let v' = S2N_SS_VALUE asl
                     (mk_comb(`read PC:armstate->int64`,rand w)) in
           if is_cond v' then timesplit THEN pcres else ALL_TAC)) THEN
        go (n - 1)) in
  go;;

(* The ends of the paths                                                     *)

let S2N_SS_DEFS =
  [s2n_shutdown_send_fragments_gcc13_O2; S2N_SS_RECORDS_APPEND;
   s2n_records_gcc13_O2; s2n_record_state_gcc13_O2; S2N_SS_FLUSH_ALERTS0;
   APPEND; APPEND_NIL; S2N_SS_SUB_LIST_NIL; LENGTH; LENGTH_APPEND;
   ADD_CLAUSES];;

(* The witness of the bytes sent when the second flush fails after m bytes   *)
(* of the record of the alert: those of the first flush, X, and m            *)

let S2N_SS_EXISTS_TAC =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let l = lhs(rand bod) in
    let x = rand(lhand l) and m = rand(lhand(rand l)) in
    EXISTS_TAC (mk_binop `(+):num->num->num`
                 (mk_comb(`LENGTH:byte list->num`,x)) m) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND; GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
      FIRST_ASSUM(fun th ->
        if is_binary "<=" (concl th) && lhand(concl th) = m
        then MP_TAC th else failwith "bound") THEN
      REWRITE_TAC[LENGTH_APPEND; ADD_CLAUSES] THEN ARITH_TAC;
      REWRITE_TAC[APPEND_ASSOC; S2N_SS_SUB_LIST_APPEND_RIGHT]]);;

(* The witness when the first flush fails after m bytes: m itself           *)

let S2N_SS_EXISTS1_TAC =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let l = lhs(rand bod) in
    let m = rand(lhand(rand l)) in
    let bound =
      try MP_TAC(snd(find (fun (_,th) -> is_binary "<=" (concl th) &&
                                         lhand(concl th) = m) asl))
      with Failure _ -> ALL_TAC in
    EXISTS_TAC m THEN CONJ_TAC THENL
     [bound THEN REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
      AP_TERM_TAC THEN REWRITE_TAC[APPEND_ASSOC] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUB_LIST_APPEND_LEFT THEN bound THEN
      REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC]);;

(* The witness when the second flush, with out empty, fails: all the bytes  *)
(* of the first flush                                                        *)

let S2N_SS_EXISTS2_TAC =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let r = rhs(rand bod) in
    let y = rand(rand r) in
    EXISTS_TAC (mk_comb(`LENGTH:byte list->num`,y)) THEN
    REWRITE_TAC[SUB_LIST_LENGTH; LENGTH_APPEND; LE_REFL]);;

let S2N_SS_AEAD_TAC =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let n = lhand(lhand bod) in
    EXISTS_TAC n THEN CONJ_TAC THENL
     [REFL_TAC;
      CONJ_TAC THENL
       [s2n_rwh_aead_chain_tac; ASM_REWRITE_TAC[]]]);;

let S2N_SS_FINAL_TAC =
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC S2N_SS_DEFS THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  TRY(S2N_SS_AEAD_TAC THEN NO_TAC) THEN
  TRY(REWRITE_TAC[GSYM APPEND_ASSOC] THEN NO_TAC) THEN
  TRY(AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC THEN NO_TAC) THEN
  TRY(S2N_SS_EXISTS_TAC THEN NO_TAC) THEN
  TRY(S2N_SS_EXISTS1_TAC THEN NO_TAC) THEN
  TRY(S2N_SS_EXISTS2_TAC THEN NO_TAC);;

let S2N_SS_START_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_SS_MAIN_START_TAC =
  S2N_SS_START_TAC THEN s2n_rwh_view_ghost_tac;;

let S2N_SS_NULL_PATH_TAC n =
  ASM_REWRITE_TAC[] THEN S2N_SS_START_TAC THEN S2N_SS_GO_TAC n THEN
  S2N_SS_FINAL_TAC;;

let S2N_SS_PATH_TAC n =
  ASM_REWRITE_TAC[] THEN S2N_SS_MAIN_START_TAC THEN S2N_SS_GO_TAC n THEN
  S2N_SS_FINAL_TAC;;

(* The introduction of the hypotheses of the statement, and the facts about  *)
(* the fields of the crypto parameters apart from the regions (all of the    *)
(* regions that the frames of the callees can touch)                         *)

let S2N_SS_INTRO_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let clkc,rest = CONJ_PAIR rest in
    let ua,rest = CONJ_PAIR rest in
    let ub,rest = CONJ_PAIR rest in
    let facts,sl8,_ = s2n_rwh_assume_all wvc in
    STRIP_ASSUME_TAC ua THEN STRIP_ASSUME_TAC ub THEN
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC mmc THEN ASSUME_TAC sc THEN
    ASSUME_TAC wvc THEN ASSUME_TAC clkc THEN facts THEN
    MP_TAC rest THEN sl8);;

let S2N_SS_FIELDS_TAC =
  MAP_EVERY (fun x -> MAP_EVERY (s2n_rwh_field_fact_gen `cpar:int64` x)
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`; `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`; `(cfg:int64),s2n_config_size`;
    `(fr:int64),(frl:num)`; `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    `(word_sub (stackpointer:int64) (word 4320):int64),4320`])
   [`(sa:int64),8`; `(ivp:int64),12`;
    `(word_add (keyp:int64) (word 8):int64),8`];;

let S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SS_INTRO_TAC THEN
  SUBGOAL_THEN `4272 <= val(word_sub stackpointer (word 48):int64) /\
                4208 <= val(word_sub stackpointer (word 48):int64)`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `4320 <= x ==> 48 <= x`] THEN
    UNDISCH_TAC `4320 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [S2N_SS_NULL_PATH_TAC 2; ALL_TAC] THEN
  ASM_CASES_TAC `blocked:int64 = word 0` THENL
   [S2N_SS_NULL_PATH_TAC 3; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN S2N_SS_FIELDS_TAC THEN
  ASM_CASES_TAC `sendf:int64 = word 0` THENL
   [ASM_CASES_TAC `recvf:int64 = word 0` THENL
     [S2N_SS_PATH_TAC 4; ALL_TAC];
    ALL_TAC] THEN
  (ASM_CASES_TAC `ear:int32 = word 0` THENL
    [ALL_TAC; S2N_SS_PATH_TAC 14]) THEN
  (ASM_CASES_TAC `bit 0 (asent:byte)` THENL
    [S2N_SS_PATH_TAC 14; ALL_TAC]) THEN
  ASM_CASES_TAC `bit 2 (cfl:int32) \/ bit 1 (fflags:byte)` THEN
  S2N_SS_PATH_TAC 14);;
