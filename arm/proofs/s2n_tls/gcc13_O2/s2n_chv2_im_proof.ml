(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The if_missing callbacks of the extensions of a ClientHello for the       *)
(* generalized contract s2n_extension_is_missing_if_missing_gcontract_gcc13_ *)
(* O2 of s2n_extension_is_missing_gcontract_spec.ml (the contract with the   *)
(* second region and the data segment of the library):                       *)
(*                                                                           *)
(*  - the lift S2N_CHV2_IM_LIFT of a callback that meets the narrow contract *)
(*    of s2n_extension_is_missing_spec.ml to the generalized one: the        *)
(*    narrow contract asks the regions that the callback reads (the GOT      *)
(*    slots, the flag of the stack traces) to be apart from its stack, the   *)
(*    generalized one asks the whole data segment to be, and the slots and   *)
(*    the flag are in it; the extra facts of the precondition are not used;  *)
(*  - s2n_client_renegotiation_if_missing, for a handshake that is not a     *)
(*    renegotiation (bit 3 of the byte at 2056 clear): it succeeds and       *)
(*    clears bit 3 of the first word of the connection (the region of the    *)
(*    contract); it reads the flag of the unit tests in the data segment     *)
(*    only on the failure path, which this lemma does not cover;             *)
(*  - s2n_quic_transport_params_if_missing, for a connection that is not a   *)
(*    QUIC one (bit 2 of the first byte clear) with a configuration, not     *)
(*    NULL and in the second region, that is not one either (bit 1 of its    *)
(*    first byte clear): it succeeds and writes nothing; the first byte of   *)
(*    the configuration is read from the states that fix the second region   *)
(*    (the connection and the configuration are read by the callee           *)
(*    s2n_connection_is_quic_enabled, whose theorem is used).                *)
(* Both lemmas are proved from the theorems of the functions with the        *)
(* callee's theorem as one step, as the lemmas of                            *)
(* s2n_contracts_discharged_kexrecv.ml are for the narrow contract.          *)
(* ========================================================================= *)

needs
  "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_gcontract_spec.ml";;
needs
  "arm/proofs/s2n_tls/gcc13_O2/s2n_client_renegotiation_if_missing_spec.ml";;
needs
  "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_if_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_env.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_renegotiation_if_missing"; "s2n_connection__config";
   "s2n_connection__handshake__renegotiation";
   "s2n_connection__handshake__renegotiation_bit";
   "s2n_quic_transport_params_if_missing"; "s2n_connection_size";
   "s2n_config_size"; "got_tls_get_addr";
   "data_s_s2n_stack_traces_enabled"; "data_s2n_in_unit_test_value";
   "libs2n_data"; "libs2n_data_size"; "libs2n_tls_size"];;

(* ------------------------------------------------------------------------- *)
(* The lift of a callback that meets the narrow contract.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_NOV_SUB = prove
 (`!(a:int64) m (d:int64#num) (r:int64#num).
     nonoverlapping (a,m) d /\ contained r d ==> nonoverlapping (a,m) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `FST(d:int64#num)`; `SND(d:int64#num)`;
                 `a:int64`; `m:num`; `FST(r:int64#num)`; `SND(r:int64#num)`]
    NONOVERLAPPING_SUBREGIONS) THEN
  REWRITE_TAC[PAIR; CONTAINED_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_CHV2_ENS_PRE = prove
 (`!(step:A->A->bool) (P:A->bool) Q C.
     ensures step P Q C
     ==> !P'. (!s. P' s ==> P s) ==> ensures step P' Q C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[]);;

let S2N_CHV2_IM_LIFT = prove
 (`!f n pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc wa wl cw b cw' err.
     s2n_extension_is_missing_if_missing_contract_gcc13_O2 f n pc tga mmf msf
       tlsb ea el ev conn cc wa wl cw b cw' err
     ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 f n pc tga mmf
       msf tlsb ea el ev xa xl xv dv conn cc wa wl cw b cw' err`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_contract_gcc13_O2;
              s2n_extension_is_missing_if_missing_gcontract_gcc13_O2] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`returnaddress:int64`; `stackpointer:int64`])
    THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           MATCH_MP_TAC S2N_CHV2_NOV_SUB THEN
           EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size)` THEN
           CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_CDX_CONTAINED_NUM_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP S2N_CHV2_ENS_PRE th)) THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Reads of fields of the connection at the entry state (copies of the       *)
(* helpers of s2n_contracts_discharged_kexrecv.ml).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_IM_READ_BYTES64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CHV2_IM_READ_BYTES8 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 1 = MIN 1 1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CHV2_IM_BYTES4 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,4)) s = val(read (memory :> bytes32 a) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHV2_IM_CC_TAC rule k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cc:num` &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),_),Var("s0",_)) -> true
        | _ -> false)
    then
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       k; `s0:armstate`] rule in
      let ant = lhand(concl th1) in
      ASSUME_TAC(MP th1 (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(rand ant)))))
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The renegotiation callback: the success path, for the generalized         *)
(* contract.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* configuration, for the generalized contract (success paths)              *)

let S2N_CHV2_IM_RENEG_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc cw err.
     ~bit s2n_connection__handshake__renegotiation_bit
        (word(cc DIV 2 EXP (8 * s2n_connection__handshake__renegotiation))
         :byte)
     ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
          (word(pc + s2n_client_renegotiation_if_missing)) 256 pc tga mmf msf
          tlsb ea el ev xa xl xv dv conn cc conn 4 cw T
          (val(word_and (word cw:int32) (word 0xfffffff7))) err`;;

let S2N_CHV2_IM_RENEG_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ALL_TAC;;

let s2n_chv2_nov_const =
  rator(rator `nonoverlapping (word 0:int64,1) (word 0:int64,1)`);;

let S2N_CHV2_DATA_NOV (a:term) (m:term) (rgn:term) : tactic =
  SUBGOAL_THEN
   (list_mk_comb(s2n_chv2_nov_const,[mk_pair(a,m); rgn]))
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CHV2_NOV_SUB THEN
    EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_CDX_CONTAINED_NUM_TAC];
    ALL_TAC];;

let S2N_CHV2_IM_RENEG_TAC2 =
  S2N_CHV2_IM_RENEG_TAC THEN
  MAP_EVERY (S2N_CHV2_DATA_NOV `word_sub stackpointer (word 256):int64` `256`)
   [`(word(pc + got_tls_get_addr):int64,8)`;
    `(word(pc + data_s_s2n_stack_traces_enabled):int64,1)`;
    `(word(pc + data_s2n_in_unit_test_value):int64,1)`] THEN
  MAP_EVERY (S2N_CHV2_DATA_NOV `tlsb:int64` `libs2n_tls_size:num`)
   [`(word(pc + got_tls_get_addr):int64,8)`;
    `(word(pc + data_s_s2n_stack_traces_enabled):int64,1)`] THEN
  S2N_CHV2_IM_CC_TAC S2N_CHV2_IM_READ_BYTES8
   `s2n_connection__handshake__renegotiation:num` THEN
  SUBGOAL_THEN `read (memory :> bytes32 conn) s0 = word cw:int32`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_CHV2_IM_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  ABBREV_TAC `ut = read (memory :> bytes8
    (word(pc + data_s2n_in_unit_test_value))) s0` THEN
  MP_TAC(SPECL [`conn:int64`; `word cw:int32`;
    `word(cc DIV 2 EXP (8 * s2n_connection__handshake__renegotiation)):byte`;
    `ut:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ALL_TAC;;

let S2N_CHV2_IM_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_renegotiation_if_missing";
                         "s2n_quic_transport_params_if_missing"];;

let S2N_CHV2_IM_RENEG_TAC3 =
  S2N_CHV2_IM_RENEG_TAC2 THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC S2N_CHV2_IM_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ONCE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[S2N_CHV2_IM_BYTES4] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The QUIC callback: the success path, for the generalized contract.        *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_IM_QUIC_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc wa wl cw err config fflags.
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     ~(config = word 0) /\
     contained (config,s2n_config_size) (xa,xl) /\
     (!s. read (memory :> bytes(xa,xl)) s = xv
          ==> read (memory :> bytes8 config) s = (fflags:byte)) /\
     ~bit 2 (word cc:byte) /\ ~bit 1 fflags
     ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
          (word(pc + s2n_quic_transport_params_if_missing)) 256 pc tga mmf msf
          tlsb ea el ev xa xl xv dv conn cc wa wl cw T cw err`;;

let S2N_CHV2_IM_QUIC_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "env") ASSUME_TAC)))) THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (S2N_CHV2_DATA_NOV `word_sub stackpointer (word 256):int64` `256`)
   [`(word(pc + got_tls_get_addr):int64,8)`;
    `(word(pc + data_s_s2n_stack_traces_enabled):int64,1)`] THEN
  MAP_EVERY (S2N_CHV2_DATA_NOV `tlsb:int64` `libs2n_tls_size:num`)
   [`(word(pc + got_tls_get_addr):int64,8)`;
    `(word(pc + data_s_s2n_stack_traces_enabled):int64,1)`] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word 256),256)
      (config:int64,s2n_config_size)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word 256):int64`; `256`;
                          `xa:int64`; `xl:num`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL];
    ALL_TAC] THEN
  S2N_CHV2_IM_CC_TAC S2N_CHV2_IM_READ_BYTES64 `s2n_connection__config:num` THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `cc:num`; `0`; `s0:armstate`]
    S2N_CHV2_IM_READ_BYTES8) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; EXP; DIV_1] THEN
  DISCH_TAC THEN
  REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "e1" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(SPECL [`conn:int64`; `word cc:byte`; `config:int64`;
    `fflags:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC S2N_CHV2_IM_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CHV2_IM_RENEG = prove
 (S2N_CHV2_IM_RENEG_STMT, S2N_CHV2_IM_RENEG_TAC3);;

let S2N_CHV2_IM_QUIC = prove
 (S2N_CHV2_IM_QUIC_STMT, S2N_CHV2_IM_QUIC_TAC);;
