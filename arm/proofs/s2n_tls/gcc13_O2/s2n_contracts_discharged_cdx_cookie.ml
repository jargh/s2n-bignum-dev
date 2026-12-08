(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The recv callback s2n_client_cookie_recv (cookie) for the narrow contract *)
(* with a second region (s2n_cdx_recv_contract_gcc13_O2 of                   *)
(* s2n_cdx_lift_spec.ml): the lemma S2N_CD3_CLIENT_COOKIE_RECV of            *)
(* s2n_contracts_discharged_3.ml, restated (its proof is that proof, with    *)
(* the prefix S2N_CDX3_ for the helpers).                                    *)
(*                                                                           *)
(* The region (wa,wl) is any region (the function writes none); outside      *)
(* s2n-tls's unit tests (bit 0 of the byte ut at data_s2n_in_unit_test_value *)
(* clear) it always fails with S2N_ERR_UNSUPPORTED_EXTENSION; in them it     *)
(* succeeds exactly if d is the encoding of the cookie cv of the connection  *)
(* (the val csize bytes at cdata, from the bytes cc of the connection), with *)
(* the errors of its spec otherwise. The flag is read in the data segment of *)
(* the library (contents dv) and the bytes of the cookie in the image, the   *)
(* data segment or the second region (s2n_cdx_env_gcc13_O2): the lemma takes *)
(* them from the states that fix them (s2n_cdx_state_gcc13_O2). The          *)
(* statement of the callee needs the cookie apart from the stack, so the     *)
(* lemma needs it in one of the three regions (which is trivial for an empty *)
(* cookie, csize = 0, the cookie of a server connection).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_env.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_cookie_recv_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_cookie_recv"; "s2n_connection__cookie__data";
   "s2n_connection__cookie__size"; "s2n_connection_size";
   "data_s2n_in_unit_test_value"; "S2N_ERR_UNSUPPORTED_EXTENSION";
   "S2N_ERR_STUFFER_OUT_OF_DATA"; "S2N_ERR_NULL"; "S2N_ERR_BAD_MESSAGE";
   "libs2n_data"; "libs2n_data_size"];;

let S2N_CDX3_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_cookie_recv"];;

(* ------------------------------------------------------------------------- *)
(* The fields of a region with known contents (as S2N_SV_READ_BYTES8 of      *)
(* s2n_extension_send_supported_versions_proof.ml), and the fact about the   *)
(* field at k of the bytes cc of the connection at s0.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CDX3_READ_BYTES32 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 4 <= n
     ==> read (memory :> bytes32(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 4 = MIN 4 4` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CDX3_READ_BYTES64 = prove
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

(* The fact about the field at k of the bytes cc of the connection at s0     *)

let S2N_CDX3_FIELD_TAC rule k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cc:num` then
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       k; `s0:armstate`] rule in
      let ant = lhand(concl th1) in
      ASSUME_TAC(MP th1 (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(rand ant)))))
    else NO_TAC);;


let S2N_CDX3_COOKIE_CALL_TAC =
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `ut:byte`; `cdata:int64`;
    `csize:int32`; `cv:byte list`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `fl:byte`; `d:byte list`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_COOKIE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CDX3_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CDX_CLIENT_COOKIE_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc wa wl cw d ut cdata
    csize cv.
     word(cc DIV 2 EXP (8 * s2n_connection__cookie__data)) = cdata:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__cookie__size)) = csize:int32 /\
     s2n_cdx_env_gcc13_O2 pc xa xl (cdata,val csize) /\
     (!s. s2n_cdx_state_gcc13_O2 pc xa xl xv dv s
          ==> read (memory :> bytes8
                     (word(pc + data_s2n_in_unit_test_value))) s = ut /\
              read (memory :> bytelist(cdata,val csize)) s = cv)
     ==> s2n_cdx_recv_contract_gcc13_O2
          (word(pc + s2n_client_cookie_recv)) 512 pc tga mmf msf tlsb
          ea el ev xa xl xv dv conn cc wa wl cw d
          (bit 0 ut /\ ~(LENGTH d < 2) /\
           tls_decode s2n_get_cookie_gcc13_O2 d = SOME cv /\
           (~(cdata = word 0) \/ csize = word 0))
          cw
          (if ~bit 0 ut then S2N_ERR_UNSUPPORTED_EXTENSION
           else if LENGTH d < 2 then S2N_ERR_STUFFER_OUT_OF_DATA
           else if tls_num(SUB_LIST(0,2) d) = val csize /\
                   LENGTH d < 2 + val csize
           then S2N_ERR_NULL else S2N_ERR_BAD_MESSAGE)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "env")))) THEN
  REWRITE_TAC[s2n_cdx_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_CDX_DATA_FACTS_TAC
   `(word(pc + data_s2n_in_unit_test_value):int64,1)` THEN
  S2N_CDX_ENV_FACTS_TAC `(cdata:int64,val(csize:int32))` THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_CDX_STATE_TAC "env" THEN
  S2N_CDX3_FIELD_TAC S2N_CDX3_READ_BYTES64 `s2n_connection__cookie__data:num`
  THEN
  S2N_CDX3_FIELD_TAC S2N_CDX3_READ_BYTES32 `s2n_connection__cookie__size:num`
  THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ASM_CASES_TAC
   [`bit 0 (ut:byte)`; `LENGTH(d:byte list) < 2`;
    `tls_decode s2n_get_cookie_gcc13_O2 d = SOME(cv:byte list) /\
     (~(cdata:int64 = word 0) \/ csize:int32 = word 0)`] THEN
  ASM_REWRITE_TAC[] THEN S2N_CDX3_COOKIE_CALL_TAC);;
