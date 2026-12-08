(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lifting lemma of s2n_cdx_lift_spec.ml: a callback that meets *)
(* the narrow contract with a second region, s2n_cdx_recv_contract_gcc13_O2, *)
(* for a region (conn + wo,wl) of the connection meets the generalized       *)
(* contract with the outcome relations R m c' m' <=> b /\ c' = s2n_elp_put   *)
(* cc wo wl cw' /\ m' = m and E m e m' <=> ~b /\ e = err /\ m' = m, and the  *)
(* second region (xa,xl) and the data segment of the library (word(pc +      *)
(* libs2n_data),libs2n_data_size) of the generalized contract.               *)
(*                                                                           *)
(* The proof is that of S2N_ERG_NARROW_LIFT in s2n_extension_recv_gen_       *)
(* proof.ml (a copy, with the prefix S2N_CDX_): the narrow contract is       *)
(* applied at the state of the generalized one with ARM_BIGSTEP_TAC (the     *)
(* allocator, AWS-LC's region, the second region and the blocks of the       *)
(* caller are untouched by a callback that only changes the region           *)
(* (conn + wo,wl), the stuffer's cursors, the thread-local block and its 512 *)
(* bytes of stack), and the bytes of the connection afterwards are those of  *)
(* cc with the region replaced (a splice of three pieces). The facts about   *)
(* the second region and the data segment, that the narrow contract has in   *)
(* its precondition, are those of the generalized one.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CDX_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_recv"; "plt_tls_get_addr"];;

let S2N_CDX_NARROW_LIFT = prove
 (S2N_CDX_NARROW_LIFT_STMT,
  MAP_EVERY X_GEN_TAC [`f:int64`; `pc:num`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `conn:int64`; `cc:num`; `wo:num`; `wl:num`; `d:byte list`; `b:bool`;
    `cw':num`; `err:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x")))))
    THEN
  REWRITE_TAC[s2n_extension_recv_recv_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  REMOVE_THEN "x" (MP_TAC o
    REWRITE_RULE[s2n_cdx_recv_contract_gcc13_O2]) THEN
  DISCH_THEN(MP_TAC o SPECL [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`]) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (conn:int64,wo) (word_add conn (word wo),wl)
    /\ nonoverlapping (word_add conn (word(wo + wl)),4280 - (wo + wl))
    (word_add conn (word wo),wl)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `wo:num`; `wl:num`]
     S2N_ERGA_PIECES_NONOV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun xth ->
    ENSURES_INIT_TAC "s0" THEN S2N_ERGA_SNAP0_TAC THEN
    SUBGOAL_THEN `cc < 2 EXP (8 * 4280)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `s0:armstate`]
       S2N_ERGA_READ_BOUND) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes(conn,wo)) s0 = s2n_elp_bytes_gcc13_O2
      cc 0 wo` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `0`; `wo:num`;
       `s0:armstate`] S2N_ERGA_READ_BYTES) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC];
        REWRITE_TAC[WORD_ADD_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes(word_add conn (word(wo + wl)),4280 -
      (wo + wl))) s0 = s2n_elp_bytes_gcc13_O2 cc (wo + wl) (4280 - (wo + wl))`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `wo + wl:num`; `4280 - (wo
       + wl):num`; `s0:armstate`] S2N_ERGA_READ_BYTES) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] xth) THEN
    ARM_BIGSTEP_TAC S2N_CDX_EXEC "s1") THENL
   [MATCH_MP_TAC S2N_ERGA_READ_BYTES THEN EXISTS_TAC `4280` THEN
     ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `wo + wl <= 80 \/ (89 <= wo /\ wo + wl <= 2808) \/ 3512 <= wo`
   MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  S2N_ERGA_FINAL_TAC `s1:armstate` THEN
  (FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[alloc_snapshot] o check (fun
    th -> is_alloc_snapshot (concl th))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]]) THEN
  (SUBGOAL_THEN `cw' < 2 EXP (8 * wl)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word wo):int64`; `wl:num`; `cw':num`;
     `s1:armstate`] S2N_ERGA_READ_BOUND) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `b:bool` THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `bit 31 (read W0 s1)
       <=> ~b`)) THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `s2n_elp_put_gcc13_O2 cc wo wl cw'` THEN ASM_REWRITE_TAC[]
        THEN
      MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `wo:num`; `wl:num`;
        `cw':num`; `s1:armstate`] S2N_ERGA_SPLICE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    DISJ2_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `bit 31 (read W0 s1)
       <=> ~b`)) THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `err:num` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]));;
