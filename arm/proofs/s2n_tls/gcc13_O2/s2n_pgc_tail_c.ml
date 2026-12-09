(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the tail C of s2n_pg_tails_spec.ml, the tail of the code of      *)
(* s2n_process_client_hello from 0x5177c: the test of a second ClientHello   *)
(* of a HelloRetryRequest handshake (s2n_is_hello_retry_handshake), the      *)
(* comparison of the two bytes of the cipher suite of the connection with    *)
(* those that were kept before (s2n_constant_time_equals), with the error    *)
(* BAD_MESSAGE when they differ, and then the test of the chosen PSK, which  *)
(* is the tail B (its theorem, assumed in the spec file, is the callee of    *)
(* this proof). The proof goes through a segment (the code from 0x5177c to   *)
(* 0x51794 or the error return), the same segment with all the other memory  *)
(* facts of the tail kept (a frame invariant), and the tail B.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgc_common.ml";;

(* Tail C, from 0x5177c: the HelloRetryRequest test and the comparison of    *)
(* the cipher suite with the one that was kept (up to 0x51794).              *)
(* ------------------------------------------------------------------------- *)

(* definitions used by the segment and the tail C                            *)
let S2N_PGC_C_EX = S2N_PGT_EXEC;;

let S2N_PGC_C_CTE_THM =
  let th = SPECL [`word_add stackpointer (word 40):int64`;
                  `word_add a_cs (word 24):int64`; `word 2:int32`;
                  `la:byte list`; `lb:byte list`]
             S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`pc:num`; `returnaddress:int64`]
   (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) (SPEC_ALL th));;

let S2N_PGC_C_NZ =
  SUBGOAL_THEN `~(word_add stackpointer (word 40):int64 = word 0)` ASSUME_TAC
    THENL
   [MATCH_MP_TAC S2N_PGT_NZ_ADD THEN
    MP_TAC(ASSUME `65760 <= val(stackpointer:int64)`) THEN
    MP_TAC(ASSUME `val(stackpointer:int64) + 64 <= 2 EXP 64`) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (a_cs:int64) (word 24) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGT_NZ_ADD THEN
    MP_TAC(ASSUME `~(val(a_cs:int64) = 0)`) THEN
    MP_TAC(ASSUME `val(a_cs:int64) + 104 <= 2 EXP 64`) THEN ARITH_TAC;
    ALL_TAC];;

let S2N_PGC_C_G = `0 < val(mn:int32) /\ val mn < 2 EXP 31`;;

let S2N_PGC_C_CONTRACTS =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun u -> u = `tls_get_addr_contract`)) (concl th) &&
       not(is_forall(concl th)) && not(is_imp(concl th))
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

let S2N_PGC_C_HRRC = `33 < val(s2n_connection_protocol_version_gcc13_O2
  (a_v:byte) (mode:int32) (cv1:byte) (sv1:byte)) /\ bit 4 (htype2:int32)`;;


let (s2n_pgc_vc,s2n_pgc_pure_c,s2n_pgc_ens_c) = s2n_pgc_stmt3_parts
  S2N_PGG_TAIL_C_STMT;;

let (s2n_pgc_vb,s2n_pgc_pure_b,s2n_pgc_ens_b) = s2n_pgc_stmt3_parts
  (S2N_PGG_TAIL_B_STMT);;

let (s2n_pgc_pB,s2n_pgc_qB,s2n_pgc_cB) = s2n_pgc_ens_parts s2n_pgc_ens_b;;

let (s2n_pgc_sB,s2n_pgc_pBbody) = dest_abs s2n_pgc_pB;;

let s2n_pgc_pB_unf =
  rhs(concl((REWRITE_CONV[s2n_sig_scheme_list_gcc13_O2] THENC
             DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) s2n_pgc_pBbody));;

let s2n_pgc_is_regload c =
  (match c with
     Comb(Comb(Const("aligned_bytes_loaded",_),_),_) -> true
   | _ -> false) ||
  (is_eq c &&
   (match lhs c with
      Comb(Comb(Const("read",_),Const(("PC"|"SP"|"X19"|"X20"|"X30"),_)),_) ->
        true
    | _ -> false));;

let s2n_pgc_jconjs = filter (fun c -> not(s2n_pgc_is_regload c)) (conjuncts
  s2n_pgc_pB_unf);;

let s2n_pgc_regconjs = filter s2n_pgc_is_regload (conjuncts
  s2n_pgc_pB_unf);;

let S2N_PGC_J_C_conjs = filter (fun c -> not(s2n_pgc_is_regload c) &&
  (match c with Comb(Comb(Comb(Const("aligned_bytes_loaded",_),_),_),_) ->
    false | _ -> true)) (conjuncts s2n_pgc_pBbody);;

let S2N_PGC_J_C_body = list_mk_conj S2N_PGC_J_C_conjs;;

let S2N_PGC_C_S = `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
                      memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* ------------------------------------------------------------------------- *)
(* The segment S_C of the tail C, and the tail C.                            *)
(* ------------------------------------------------------------------------- *)

(* the segment S_C of the tail C: from 0x5177c to the merge label 0x51794    *)
(* (the test of the chosen PSK) or to the return with the error BAD_MESSAGE  *)
let S2N_PGC_SEG_C_COND =
 `(33 < val(s2n_connection_protocol_version_gcc13_O2 (a_v:byte) (mode:int32)
                (cv1:byte) (sv1:byte)) /\ bit 4 (htype2:int32)) /\
  (0 < val(mn:int32) /\ val mn < 2 EXP 31) /\ ~((la:byte list) = lb)`;;

let S2N_PGC_SEG_C_PRE =
 `(\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
       read PC s = word(pc + 0x5177c) /\
       read SP s = stackpointer /\
       read X19 s = conn /\
       read (memory :> bytes64 stackpointer) s = x29_init /\
       read (memory :> bytes64(word_add stackpointer (word 8))) s =
       returnaddress /\
       read (memory :> bytes64(word_add stackpointer (word 16))) s =
       x19_init /\
       read (memory :> bytes64(word_add stackpointer (word 24))) s =
       x20_init /\
       read X20 s = word_add stackpointer (word 40) /\
       read (memory :> bytes8(word_add conn
         (word s2n_connection__actual_protocol_version))) s = a_v /\
       read (memory :> bytes32(word_add conn (word s2n_connection__mode))) s =
       mode /\
       read (memory :> bytes8(word_add conn
         (word s2n_connection__client_protocol_version))) s = cv1 /\
       read (memory :> bytes8(word_add conn
         (word s2n_connection__server_protocol_version))) s = sv1 /\
       read (memory :> bytes32(word_add conn
         (word s2n_connection__handshake__handshake_type))) s = htype2 /\
       read (memory :> bytes32(word_add conn
         (word s2n_connection__handshake__message_number))) s = mn /\
       read (memory :> bytelist(word_add stackpointer (word 40),2)) s = la /\
       read (memory :> bytelist(word_add a_cs (word 24),2)) s = lb /\
       read (memory :> bytes64(word_add conn (word s2n_connection__secure)))
            s = sec /\
       read (memory :> bytes64 sec) s = a_cs /\
       read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
       read (memory :> bytes8 (word(pc + data_s_s2n_stack_traces_enabled)))
            s = word 0 /\
       read (memory :> bytes(ea,el)) s = ev)`;;

let S2N_PGC_SEG_C_POST =
 `(\s. (~((33 < val(s2n_connection_protocol_version_gcc13_O2 (a_v:byte)
                    (mode:int32) (cv1:byte) (sv1:byte)) /\ bit 4
                      (htype2:int32)) /\
         (0 < val(mn:int32) /\ val mn < 2 EXP 31) /\ ~((la:byte list) = lb)) /\
        read PC s = word(pc + 0x51794) /\
        read SP s = stackpointer /\
        read X19 s = conn) \/
       (((33 < val(s2n_connection_protocol_version_gcc13_O2 a_v mode cv1 sv1)
         /\
         bit 4 htype2) /\ (0 < val mn /\ val mn < 2 EXP 31) /\ ~(la = lb)) /\
        read PC s = returnaddress /\
        read SP s = word_add stackpointer (word 64) /\
        read X30 s = returnaddress /\
        read X19 s = x19_init /\ read X20 s = x20_init /\
        read X29 s = x29_init /\
        read X0 s = word 0xffffffff /\
        read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
        word S2N_ERR_BAD_MESSAGE))`;;

let S2N_PGC_SEG_C_FRAME =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PGC_SEG_C_STMT_FN =
 let t =
  let vars,pure,_,_,_ = s2n_pgc_stmt_parts S2N_PGG_TAIL_C_STMT in
  let arm = `arm` in
  let ens = list_mk_comb(`ensures:(armstate->armstate->bool)->(armstate->
    bool)->(armstate->bool)->(armstate->armstate->bool)->bool`,
              [arm; S2N_PGC_SEG_C_PRE; S2N_PGC_SEG_C_POST;
                S2N_PGC_SEG_C_FRAME]) in
  list_mk_forall(vars, mk_imp(pure, ens)) in
 fun () -> t;;

(* proof of the segment S_C: from 0x5177c to 0x51794 or the error return     *)
let S2N_PGC_SC_EX = S2N_PGT_EXEC;;

let S2N_PGC_SC_END = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PGC_SC_CTE_THM = S2N_PGC_C_CTE_THM;;

let S2N_PGC_SC_SUBS =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_PGC_SC_EX [`pc:num`; `read X30
     s`] k);
   layout "s2n_is_hello_retry_handshake",
   (fun k -> S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGC_SC_EX,
       S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
      [`conn:int64`; `a_v:byte`; `mode:int32`; `cv1:byte`; `sv1:byte`;
       `htype2:int32`; `pc:num`; `read X30 s`; `read SP s`] k);
   layout "s2n_constant_time_equals",
   (fun k ->
     let sv = mk_var("s" ^ string_of_int(k - 1),`:armstate`) in
     SUBGOAL_THEN (mk_eq(mk_comb(`read W2`,sv),`word 2:int32`)) ASSUME_TAC
       THENL
      [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                   READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[] THEN
       CONV_TAC WORD_REDUCE_CONV;
       ALL_TAC] THEN
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGC_SC_EX, S2N_PGC_SC_CTE_THM)
      [`pc:num`; `read X30 s`] k);
   0x51794, (fun k -> S2N_PGC_SC_END)];;

let S2N_PGC_SC_RUN = S2N_RUN_TAC (S2N_PGC_SC_EX, S2N_PGC_SC_SUBS);;

let S2N_PGC_SC_CALL_HRR =
  S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGC_SC_EX,
       S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
      [`conn:int64`; `a_v:byte`; `mode:int32`; `cv1:byte`; `sv1:byte`;
       `htype2:int32`; `pc:num`; `read X30 s`; `read SP s`] 3;;

let S2N_PGC_BIT0_ZX1 =
  WORD_REDUCE_CONV `bit 0 (word_zx (word 1:int64):int32)`;;

let S2N_PGC_SC_G = `0 < val(mn:int32) /\ val mn < 2 EXP 31`;;

let S2N_PGC_SC_SECOND =
  S2N_PGC_SC_RUN THEN
  ASM_CASES_TAC S2N_PGC_SC_G THENL
   [S2N_PC_TAC [S2N_PGC_BGT32] THEN S2N_PGC_SC_RUN THEN
    ASM_CASES_TAC `(la:byte list) = lb` THENL
     [S2N_PC_TAC [S2N_PGC_BIT0_ZX1] THEN S2N_PGC_SC_RUN;
      S2N_PC_TAC [WORD_ZX_0; BIT_WORD_0] THEN S2N_PGC_SC_RUN THEN
        S2N_PGC_SC_END];
    S2N_PC_TAC [S2N_PGC_BGT32] THEN S2N_PGC_SC_RUN];;

let S2N_PGC_SC_START =
  S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGT_VALS;;

let S2N_PGC_SEG_C = prove(S2N_PGC_SEG_C_STMT_FN(),
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGC_C_CONTRACTS THEN
  ASM_CASES_TAC S2N_PGC_C_HRRC THENL
   [S2N_PGC_SC_START THEN S2N_PGC_C_NZ THEN ARM_STEPS_TAC S2N_PGC_SC_EX [1;
     2] THEN S2N_PGC_SC_CALL_HRR THEN
    S2N_PGC_SC_SECOND;
    S2N_PGC_SC_START THEN ARM_STEPS_TAC S2N_PGC_SC_EX [1;2] THEN
      S2N_PGC_SC_CALL_HRR THEN S2N_PGC_SC_RUN]);;

(* S_C': the segment with the memory facts J_C of the tail B kept            *)
let S2N_PGC_SEG_C_KEEPS = s2n_pgc_mk_keep_lemmas S2N_PGC_C_S;;

let S2N_PGC_SEGC_ARM = `arm:armstate->armstate->bool`;;

let S2N_PGC_SEGC_J = mk_abs(`s:armstate`, vsubst [`s:armstate`,s2n_pgc_sB]
  S2N_PGC_J_C_body);;

let S2N_PGC_SEGC_PRE' =
  let s = `s:armstate` in
  let (sP,pbody) = dest_abs S2N_PGC_SEG_C_PRE in
  mk_abs(s, mk_conj(vsubst [s,sP] pbody, vsubst [s,s2n_pgc_sB]
    S2N_PGC_J_C_body));;

let S2N_PGC_SEGC_POST' =
  let s = `s:armstate` in
  let (sQ,qbody) = dest_abs S2N_PGC_SEG_C_POST in
  mk_abs(s, mk_conj(vsubst [s,sQ] qbody, vsubst [s,s2n_pgc_sB]
    S2N_PGC_J_C_body));;

let S2N_PGC_SEG_C'_STMT_FN =
  let t =
    let ens = list_mk_comb(`ensures:(armstate->armstate->bool)->(armstate->
      bool)->(armstate->bool)->(armstate->armstate->bool)->bool`,
               [S2N_PGC_SEGC_ARM; S2N_PGC_SEGC_PRE'; S2N_PGC_SEGC_POST';
                 S2N_PGC_C_S]) in
    list_mk_forall(s2n_pgc_vc, mk_imp(s2n_pgc_pure_c, ens)) in
  fun () -> t;;

let S2N_PGC_SEGC_KEPT_TAC =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  S2N_PGT_SUBWIN_TAC 208 THEN S2N_PGT_UNGUARD THEN S2N_PGC_EXPAND_WIN 208 THEN
  S2N_PGC_DROP_WIN 65760 THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]) THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC THEN
  S2N_PGC_ATOM_TAC S2N_PGC_SEG_C_KEEPS s2n_pgc_vc S2N_PGC_C_S;;

let S2N_PGC_SEG_C' = prove(S2N_PGC_SEG_C'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [S2N_PGC_SEGC_ARM; S2N_PGC_SEG_C_PRE;
    S2N_PGC_SEG_C_POST; S2N_PGC_C_S; S2N_PGC_SEGC_J]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PGC_SEGC_KEPT_TAC;
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (SPECL s2n_pgc_vc S2N_PGC_SEG_C)
      th))]);;

(* the tail C: the segment S_C' then the tail B                              *)
let S2N_PGC_TC_B_BIGSTEP =
  S2N_CONTRACT_SIM_TAC S2N_PGC_C_EX S2N_PGG_TAIL_B (S2N_PGT_ILIST
    S2N_PGG_TAIL_B) 2;;

let S2N_PGC_TC_END = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PGG_TAIL_C = prove(S2N_PGG_TAIL_C_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PGT_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PGC_C_EX S2N_PGC_SEG_C' (S2N_PGT_ILIST
    S2N_PGC_SEG_C') 1 THENL
   [S2N_PGT_UNGUARD THEN S2N_PGC_TC_B_BIGSTEP THEN S2N_PGC_TC_END;
    S2N_PGC_TC_END]);;
