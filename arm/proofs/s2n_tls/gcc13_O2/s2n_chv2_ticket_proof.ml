(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The recv callback s2n_client_session_ticket_recv (session_ticket) for a   *)
(* configuration that does not use tickets, for the narrow contract with a   *)
(* second region (s2n_cdx_recv_contract_gcc13_O2 of s2n_cdx_lift_spec.ml),   *)
(* in the form of s2n_contracts_discharged_cdx_mfl.ml.                       *)
(*                                                                           *)
(* The function reads the configuration of the connection and its first      *)
(* word of flags; if bit 0 (tickets in use) is clear the extension is        *)
(* ignored: the result is 0 (a success, whatever the data), nothing is       *)
(* written, and the function calls nothing. The region of the contract, the  *)
(* 4 bytes of the connection of session_ticket_status (the field that the    *)
(* function writes when tickets are in use), is unchanged. The               *)
(* configuration, which must not be NULL, is in the image, the data segment  *)
(* or the second region (s2n_cdx_env_gcc13_O2) and its word is read from the *)
(* states that fix their contents (s2n_cdx_state_gcc13_O2). The paths with   *)
(* tickets in use (the status, the client authentication, the copy of the    *)
(* ticket) are not covered: the scope of the handler has no tickets.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_env.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_session_ticket_recv"; "s2n_connection__config";
   "s2n_connection__session_ticket_status"; "s2n_connection_size";
   "libs2n_data"; "libs2n_data_size"];;

let S2N_CHV2_TK_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_session_ticket_recv"];;

(* ------------------------------------------------------------------------- *)
(* The 8 bytes at k of a region with known contents.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_TK_READ_BYTES64 = prove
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

(* ------------------------------------------------------------------------- *)
(* The lemma.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CDX_CLIENT_SESSION_TICKET_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc cw d config acc err.
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     ~(config = word 0) /\
     s2n_cdx_env_gcc13_O2 pc xa xl (config,4) /\
     (!s. s2n_cdx_state_gcc13_O2 pc xa xl xv dv s
          ==> read (memory :> bytes32 config) s = (acc:int32)) /\
     ~bit 0 acc
     ==> s2n_cdx_recv_contract_gcc13_O2
          (word(pc + s2n_client_session_ticket_recv)) 512 pc
          tga mmf msf tlsb ea el ev xa xl xv dv conn cc
          (word_add conn (word s2n_connection__session_ticket_status)) 4
          cw d T cw err`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "env") ASSUME_TAC)))) THEN
  REWRITE_TAC[s2n_cdx_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  S2N_CDX_ENV_FACTS_TAC `(config:int64,4)` THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_CDX_STATE_TAC "env" THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cc:num` &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),_),Var("s0",_)) -> true | _ -> false)
    then
      ASSUME_TAC(MP (SPECL [`conn:int64`; `s2n_connection_size:num`;
                            `cc:num`; `s2n_connection__config:num`;
                            `s0:armstate`] S2N_CHV2_TK_READ_BYTES64)
                    (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
                      `s2n_connection__config + 8 <= s2n_connection_size`))))
    else NO_TAC) THEN
  REMOVE_THEN "e1" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN `~bit 0 (word_zx (word_zx (acc:int32):int64):int32)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]; ALL_TAC] THEN
  ARM_STEPS_TAC S2N_CHV2_TK_EXEC (1--11) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  TRY(CONV_TAC WORD_RULE));;
