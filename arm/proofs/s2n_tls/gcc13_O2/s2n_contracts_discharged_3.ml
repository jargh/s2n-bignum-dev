(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contract hypotheses of committed specs discharged for concrete callees    *)
(* from the proved theorems of those callees (3): callbacks of ClientHello   *)
(* extension types for the recv contract of s2n_extension_recv_spec.ml and   *)
(* the if_missing contract of s2n_extension_is_missing_spec.ml.              *)
(*                                                                           *)
(* - s2n_client_cert_status_request_recv (status_request): success for any   *)
(*   data d; the region (wa,wl) is the 32-bit status_type of the connection, *)
(*   which becomes 1 (OCSP) if d has at least 5 bytes and starts with 1, and *)
(*   keeps its contents cw otherwise.                                        *)
(* - s2n_client_cookie_recv (cookie): the region (wa,wl) is any region (the  *)
(*   function writes none); outside s2n-tls's unit tests (bit 0 of the byte  *)
(*   ut at data_s2n_in_unit_test_value clear) it always fails with           *)
(*   S2N_ERR_UNSUPPORTED_EXTENSION; in them it succeeds exactly if d is the  *)
(*   encoding of the cookie cv of the connection (the val csize bytes at     *)
(*   cdata, from the bytes cc of the connection), with the errors of its     *)
(*   spec otherwise. The flag and the bytes of the cookie are read outside   *)
(*   the connection: the lemma takes them from the environment (ea,el),      *)
(*   which must contain them and whose contents ev must fix them.            *)
(* - s2n_quic_transport_params_if_missing (quic_transport_parameters): any   *)
(*   region (wa,wl), unchanged; it fails with S2N_ERR_NULL if the pointer    *)
(*   config of the connection is NULL and with S2N_ERR_MISSING_EXTENSION if  *)
(*   QUIC is enabled (bit 2 of the first byte of the connection or bit 1 of  *)
(*   the byte fflags at config), and succeeds otherwise. The configuration   *)
(*   is read outside the connection: it must be in (ea,el), fixed by ev.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_cert_status_request_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_cookie_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_if_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_cert_status_request_recv"; "s2n_client_cookie_recv";
   "s2n_quic_transport_params_if_missing"; "s2n_connection__status_type";
   "s2n_connection__cookie__data"; "s2n_connection__cookie__size";
   "s2n_connection__config"; "s2n_connection_size"; "s2n_config_size";
   "data_s2n_in_unit_test_value"; "S2N_ERR_UNSUPPORTED_EXTENSION";
   "S2N_ERR_STUFFER_OUT_OF_DATA"; "S2N_ERR_NULL"; "S2N_ERR_BAD_MESSAGE";
   "S2N_ERR_MISSING_EXTENSION"];;

let S2N_CD3_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_cert_status_request_recv"; "s2n_client_cookie_recv";
    "s2n_quic_transport_params_if_missing"];;

(* ------------------------------------------------------------------------- *)
(* The 4 bytes of a region as its 32-bit word, the fields of a region with   *)
(* known contents (as S2N_SV_READ_BYTES8 of                                  *)
(* s2n_extension_send_supported_versions_proof.ml), and the bound of the     *)
(* contents of a region from the fact that reads them.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CD3_BYTES4 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,4)) s = val(read (memory :> bytes32 a) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CD3_READ_BYTES8 = prove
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

let S2N_CD3_READ_BYTES32 = prove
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

let S2N_CD3_READ_BYTES64 = prove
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

let S2N_CD3_FIELD_TAC rule k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cc:num` then
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       k; `s0:armstate`] rule in
      let ant = lhand(concl th1) in
      ASSUME_TAC(MP th1 (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(rand ant)))))
    else NO_TAC);;

(* The first byte of the connection at s0                                    *)

let S2N_CD3_FIRST_BYTE_TAC =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cc:num` then
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       `0`; `s0:armstate`] S2N_CD3_READ_BYTES8 in
      let th2 = MP th1 (CONJ th
                  (EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl th1)))))) in
      ASSUME_TAC(REWRITE_RULE[WORD_ADD_0; MULT_CLAUSES; EXP; DIV_1] th2)
    else NO_TAC);;

(* v < 2 EXP (8 * n) for the contents v of a region of n bytes               *)

let S2N_CD3_REGION_BOUND_TAC v n =
  let nt = mk_small_numeral n and mt = mk_small_numeral(8 * n) in
  let bnd = subst [mt,`m:num`] `2 EXP m` in
  SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,v),bnd))
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = v
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC(ARITH_RULE
     (subst [nt,`n:num`; mt,`m:num`]
        `x < 2 EXP (8 * n) ==> x < 2 EXP m`)) THEN
    REWRITE_TAC[READ_BYTES_BOUND];
    ALL_TAC];;

(* A region r contained in the environment (ea,el) is apart from what the    *)
(* environment is apart from                                                 *)

let S2N_CD3_ENV_TAC rgn =
  SUBGOAL_THEN
   (subst [rgn,`r:int64#num`]
     `!a:int64 m. nonoverlapping (a,m) (ea:int64,el)
                  ==> nonoverlapping (a,m) (r:int64#num)`)
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `ea:int64`; `el:num`] THEN
    ASM_REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0;
                    ADD_CLAUSES; LE_REFL];
    ALL_TAC];;

(* The theorem th (!xs. H ==> ensures arm P Q C) with conv applied to the    *)
(* body of its postcondition Q                                               *)

let rec S2N_CD3_FORALLS_CONV conv tm =
  if is_forall tm then BINDER_CONV (S2N_CD3_FORALLS_CONV conv) tm
  else conv tm;;

let S2N_CD3_POST_RULE conv th =
  CONV_RULE(S2N_CD3_FORALLS_CONV(RAND_CONV(RATOR_CONV(RAND_CONV
    (ABS_CONV conv))))) th;;

(* ------------------------------------------------------------------------- *)
(* s2n_client_cert_status_request_recv: the theorem with its quantified      *)
(* postcondition instantiated (the decoder never fails), then the contract.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CD3_CSR_COR = S2N_CD3_POST_RULE
  (REWRITE_CONV[S2N_GET_STATUS_REQUEST_GCC13_O2_SOME; option_INJ; PAIR_EQ;
                IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM1;
                FORALL_UNWIND_THM2])
  S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CD3_CLIENT_CERT_STATUS_REQUEST_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw d err.
     s2n_extension_recv_recv_contract_gcc13_O2
      (word(pc + s2n_client_cert_status_request_recv)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (word_add conn (word s2n_connection__status_type)) 4 cw d T
      (if 5 <= LENGTH d /\ HD d = word 1 then 1 else cw) err`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_CD3_REGION_BOUND_TAC `cw:num` 4 THEN
  SUBGOAL_THEN
   `read (memory :> bytes32
      (word_add conn (word s2n_connection__status_type))) s0 = word cw:int32`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add conn (word s2n_connection__status_type):int64`;
                  `s0:armstate`] S2N_CD3_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `word cw:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `d:byte list`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CD3_CSR_COR) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD3_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ONCE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[S2N_CD3_BYTES4] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD_1] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_cookie_recv: the result for the unit-test flag ut and the      *)
(* cookie cv from the environment, the region unchanged.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CD3_COOKIE_CALL_TAC =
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
  ARM_BIGSTEP_TAC S2N_CD3_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CD3_CLIENT_COOKIE_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc wa wl cw d ut cdata csize cv.
     word(cc DIV 2 EXP (8 * s2n_connection__cookie__data)) = cdata:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__cookie__size)) = csize:int32 /\
     contained (word(pc + data_s2n_in_unit_test_value),1) (ea,el) /\
     contained (cdata,val csize) (ea,el) /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes8
                     (word(pc + data_s2n_in_unit_test_value))) s = ut /\
              read (memory :> bytelist(cdata,val csize)) s = cv)
     ==> s2n_extension_recv_recv_contract_gcc13_O2
          (word(pc + s2n_client_cookie_recv)) 256 pc tga mmf msf tlsb
          ea el ev conn cc wa wl cw d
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
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "env"))))) THEN
  S2N_CD3_ENV_TAC `(word(pc + data_s2n_in_unit_test_value):int64,1)` THEN
  S2N_CD3_ENV_TAC `(cdata:int64,val(csize:int32))` THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word 256),256)
      (word(pc + data_s2n_in_unit_test_value):int64,1) /\
    nonoverlapping (word_sub stackpointer (word 256),256)
      (cdata:int64,val(csize:int32)) /\
    nonoverlapping (tlsb:int64,libs2n_tls_size)
      (cdata:int64,val(csize:int32)) /\
    nonoverlapping (stuffer:int64,40) (cdata:int64,val(csize:int32))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CD3_FIELD_TAC S2N_CD3_READ_BYTES64 `s2n_connection__cookie__data:num`
  THEN
  S2N_CD3_FIELD_TAC S2N_CD3_READ_BYTES32 `s2n_connection__cookie__size:num`
  THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ASM_CASES_TAC
   [`bit 0 (ut:byte)`; `LENGTH(d:byte list) < 2`;
    `tls_decode s2n_get_cookie_gcc13_O2 d = SOME(cv:byte list) /\
     (~(cdata:int64 = word 0) \/ csize:int32 = word 0)`] THEN
  ASM_REWRITE_TAC[] THEN S2N_CD3_COOKIE_CALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_quic_transport_params_if_missing: the result for the first byte of    *)
(* the connection and the flags byte fflags of its configuration config, the *)
(* region unchanged.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_CD3_QUIC_CALL_TAC =
  MP_TAC(SPECL [`conn:int64`; `word cc:byte`; `config:int64`;
    `fflags:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD3_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CD3_QUIC_TRANSPORT_PARAMS_IF_MISSING = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc wa wl cw config fflags.
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     (~(config = word 0)
      ==> contained (config,s2n_config_size) (ea,el) /\
          (!s. read (memory :> bytes(ea,el)) s = ev
               ==> read (memory :> bytes8 config) s = fflags))
     ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
          (word(pc + s2n_quic_transport_params_if_missing)) 256 pc
          tga mmf msf tlsb ea el ev conn cc wa wl cw
          (~(config = word 0) /\ ~(bit 2 (word cc:byte) \/ bit 1 fflags))
          cw
          (if config = word 0 then S2N_ERR_NULL
           else S2N_ERR_MISSING_EXTENSION)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cfg")) THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `config:int64 = word 0` THENL
   [REMOVE_THEN "cfg" (K ALL_TAC);
    REMOVE_THEN "cfg" (MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "env")) THEN
    S2N_CD3_ENV_TAC `(config:int64,s2n_config_size)` THEN
    SUBGOAL_THEN
     `nonoverlapping (word_sub stackpointer (word 256),256)
        (config:int64,s2n_config_size)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]] THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_CD3_FIELD_TAC S2N_CD3_READ_BYTES64 `s2n_connection__config:num` THEN
  S2N_CD3_FIRST_BYTE_TAC THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  ASM_CASES_TAC `bit 2 (word cc:byte) \/ bit 1 (fflags:byte)` THEN
  ASM_REWRITE_TAC[] THEN S2N_CD3_QUIC_CALL_TAC);;
