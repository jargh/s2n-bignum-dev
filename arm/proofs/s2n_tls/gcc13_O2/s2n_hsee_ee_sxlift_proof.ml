(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_HSEE_SXLIFT of s2n_hsee_ee_sx_spec.ml: the proof of          *)
(* S2N_EXTENSION_SEND_SEND_JLIFT of s2n_hssh_kx_lift_proof.ml (the tactics   *)
(* of s2n_extension_send_gen_proof.ml) for the contract with the slot of     *)
(* strlen: the slot at the entry state is slf by the fact about the data     *)
(* segment of the library, whose contents at the entry state are dv.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_sx_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_proof.ml";;

let S2N_HSEE_SXLIFT = prove
 (S2N_HSEE_SXLIFT_STMT,
  MAP_EVERY X_GEN_TAC [`g:int64`; `pc:num`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`;
    `kl:num`; `ko:num->K`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ins:bool`; `conn:int64`;
    `cc:num`; `P:num->bool`; `d:byte list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "got") (LABEL_TAC "x"))) THEN
  REWRITE_TAC[s2n_extension_send_send_jcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `kx:num`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  REMOVE_THEN "x" (MP_TAC o SPECL
   [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`]) THEN
  ASM_REWRITE_TAC[s2n_hsee_send_sxcontract] THEN
  DISCH_THEN(MP_TAC o SPECL [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`]) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_ARITH_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun xth ->
    S2N_ESG_GLIFT_KEXSEP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    S2N_ESG_SNAP0_TAC THEN
    REMOVE_THEN "got" (fun gth ->
      FIRST_ASSUM(fun dth ->
        if concl dth =
           `read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                 s0 = dv`
        then ASSUME_TAC(MP (SPEC `s0:armstate` gth) dth) else NO_TAC)) THEN
    MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                  `hwm:int32`; `fl:byte`; `s0:armstate`] S2N_ESG_KEX_READ) THEN
    ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] xth) THEN
    ARM_BIGSTEP_TAC S2N_ESG_GLIFT_EXEC "s1") THEN
  S2N_ESGA_FINAL_TAC `s1:armstate` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         EXISTS_TAC `kx:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:byte list` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ALL_TAC]);;
