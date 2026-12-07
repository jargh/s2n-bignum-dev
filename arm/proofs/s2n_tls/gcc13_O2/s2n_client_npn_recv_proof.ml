(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_npn_recv_spec.ml: the call of          *)
(* s2n_client_alpn_should_send, the load of the flags of the configuration, *)
(* the call of s2n_handshake_is_renegotiation, the code of                   *)
(* s2n_server_alpn_should_send run in line, and the store of the flag. The   *)
(* paths are split before the simulation, so that the branches resolve:     *)
(* by the blob of the list of protocols (the paths of the result of          *)
(* s2n_client_alpn_should_send), bit 14 of the flags of the configuration,   *)
(* the renegotiation bit and the selected protocol.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_npn_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_NPN_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_npn_recv"; "s2n_server_alpn_should_send"];;

(* An address of a region apart from the address 0 is not 0, as the callee   *)
(* of s2n_client_alpn_should_send needs for the pointer to the local in its  *)
(* frame.                                                                    *)

let S2N_CNR_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The result of the code of s2n_server_alpn_should_send, run in line: the   *)
(* byte anb as the result of CMP and CSET, and the bits of 0 and 1.          *)

let S2N_CNR_ZX0 = prove
 (`!x:byte. (word_zx x:int32) = word 0 <=> x = word 0`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `word_zx:int32->byte`) THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_8; DIMINDEX_32; ARITH; WORD_ZX_0];
    SIMP_TAC[WORD_ZX_0]]);;

let S2N_CNR_BIT1 = prove
 (`bit 0 (word 1:int32)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_CNR_BIT0 = prove
 (`~bit 0 (word 0:int32)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_CLIENT_NPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_NPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_NPN_RECV_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_client_alpn_should_send",
    (fun k ->
       sim S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
        [`conn:int64`; `osize:int32`; `config:int64`; `bdata:int64`;
         `bsz:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_handshake_is_renegotiation",
    (fun k ->
       sim S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
        [`conn:int64`; `rnb:byte`; `pc:num`; `read X30 s`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let branch =
    S2N_PC_TAC[BIT_WORD_ZX; WORD_ZX_ZX_32_64; DIMINDEX_32; DIMINDEX_64;
               ARITH; VAL_EQ_0; S2N_CNR_ZX0; S2N_CNR_BIT1; S2N_CNR_BIT0;
               WORD_RULE `word_sub (x:int32) (word 0) = x`] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) &&
         (rand(dest_neg c) = `word 0:int64` ||
          rand(dest_neg c) = `word 0:int32`)
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let appl =
    ASSUM_LIST(fun ths ->
      let cases = filter (fun th -> let c = concl th in
                            is_eq c || is_neg c) ths in
      MAP_EVERY (fun th ->
        if is_imp(concl th) then
          let th' = REWRITE_RULE cases th in
          if is_imp(concl th') then ALL_TAC
          else MAP_EVERY ASSUME_TAC (CONJUNCTS th')
        else ALL_TAC) ths) in
  let path =
    vals THEN appl THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    REPEAT_N 4 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64] in
  (* the paths after a true result of s2n_client_alpn_should_send *)
  let after =
    split `bit 14 (cfgw:int32)` THENL
     [split `bit 3 (rnb:byte)` THENL
       [path; split `anb:byte = word 0` THEN path];
      path] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `osize:int32`;
    `config:int64`; `bdata:int64`; `bsz:int32`; `cfgw:int32`; `rnb:byte`;
    `anb:byte`; `w:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_client_npn_recv_should_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 32)) (word 24):int64 = word 0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `word_add (word_sub stackpointer (word 32)) (word 24):int64 =
      word_add (word_sub stackpointer (word 80)) (word 72)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    MATCH_MP_TAC S2N_CNR_NONZERO THEN EXISTS_TAC `80` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  split `osize:int32 = word 0` THENL
   [split `config:int64 = word 0` THENL
     [path;
      split `bsz:int32 = word 0` THENL
       [path;
        split `bdata:int64 = word 0` THENL [path; after]]];
    split `bdata:int64 = word 0` THENL [path; after]]);;
