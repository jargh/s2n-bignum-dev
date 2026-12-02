(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_quic_transport_params_send_spec.ml. For each  *)
(* contract, the fields of the blob of the parameters from the bytes of the  *)
(* connection, and the two paths of the code: an empty blob (the return of   *)
(* 0, and no error is possible), or the call of s2n_stuffer_write for the    *)
(* blob, whose data are the bytes qv by the assumption about the environment *)
(* (in the state of the call), and do not overlap what the callee writes     *)
(* because they are in the region of the environment.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_quic_transport_params_send"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: 32-bit and 64-bit words of a region of memory with known          *)
(* contents, a region that does not overlap a region containing another one, *)
(* and the address of the blob in the connection.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_QTPS_READ_BYTES32 = prove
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

let S2N_QTPS_READ_BYTES64 = prove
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

let S2N_QTPS_SUBREGION = prove
 (`!(a:int64) n (b:int64) m (c:int64) k.
     nonoverlapping (a,n) (c,k) /\ contained (b,m) (c,k)
     ==> nonoverlapping (a,n) (b,m)`,
  REWRITE_TAC[nonoverlapping; contained] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`val(a:int64)`; `n:num`; `val(c:int64)`; `k:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_MODULO_REFL; LE_REFL]);;

let S2N_QTPS_NONZERO = prove
 (`!(conn:int64) k.
     val conn + 4280 <= 2 EXP 64 /\ ~(conn = word 0) /\ k < 4280
     ==> ~(word_add conn (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\
                (val(conn:int64) + k) MOD 2 EXP 64 = val conn + k`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* The end of a path, with the values of the 32-bit variables abbreviated    *)
(* for the frame (CONTAINED_TAC ignores the facts about val)                 *)

let S2N_QTPS_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs) THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The paths: the start (the frame, the first state and the fields of the    *)
(* blob from the bytes of the connection), the call of s2n_stuffer_write for *)
(* a blob that is not empty, and the end of a path.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_QTPS_START_TAC =
  SUBGOAL_THEN
   `~(val(conn:int64) = 0) /\ ~(val(out:int64) = 0) /\
    val(wc:int32) <= val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes64(word_add conn (word 2704))) s0 = qd /\
    read (memory :> bytes32(word_add conn (word 2712))) s0 = qs`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["qd"; "qs"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_QTPS_READ_BYTES64;
      MATCH_MP_TAC S2N_QTPS_READ_BYTES32] THEN
    EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let S2N_QTPS_CALL_TAC =
  let ex = S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_EXEC in
  let sw = S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) `qv:byte list`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun (a,k) ->
    MP_TAC(SPECL [a; k; `qd:int64`; `val(qs:int32)`; `ea:int64`; `el:num`]
      S2N_QTPS_SUBREGION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; DISCH_TAC])
   [`out:int64`,`40`; `word_sub stackpointer (word 256):int64`,`256`;
    `tlsb:int64`,`36`] THEN
  SUBGOAL_THEN `~(word_add conn (word 2704):int64 = word 0) /\
                ~(qs:int32 = word 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC S2N_QTPS_NONZERO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_REWRITE_TAC[GSYM VAL_EQ_0]];
    ALL_TAC] THEN
  S2N_QTPS_START_TAC THEN ARM_STEPS_TAC ex (1--9) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN ARM_STEPS_TAC ex (10--12) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(qd,val(qs:int32))) s12 = num_of_bytelist qv`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `s12:armstate` (ASSUME
     `!s. read (memory :> bytes (ea,el)) s = ev
          ==> read (memory :> bytelist (qd,val(qs:int32))) s = qv`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[READ_BYTELIST_EQ_BYTES];
    ALL_TAC] THEN
  sw [`out:int64`; `word_add conn (word 2704):int64`; `qd:int64`;
      `qs:int32`; `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`;
      `fl:byte`; `num_of_bytelist qv`; `pc:num`; `read X30 s`;
      `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`] 13 THEN
  ARM_STEPS_TAC ex (14--16);;

let S2N_QTPS_END_TAC =
  S2N_QTPS_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_qtps_data_gcc13_O2; s2n_qtps_size_gcc13_O2] THEN
  ABBREV_TAC
   `qd:int64 =
    word(cc DIV 2 EXP
         (8 * s2n_connection__our_quic_transport_parameters__data))` THEN
  ABBREV_TAC
   `qs:int32 =
    word(cc DIV 2 EXP
         (8 * s2n_connection__our_quic_transport_parameters__size))` THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_contract_gcc13_O2;
              s2n_extension_send_send_error_contract_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(qv:byte list) = val(qs:int32)`
    then REWRITE_TAC[th; WORD_VAL] else NO_TAC) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [(* The contract of success *)
    ASM_CASES_TAC `val(qs:int32) = 0` THENL
     [SUBGOAL_THEN `qv:byte list = []` SUBST_ALL_TAC THENL
       [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL]; ALL_TAC] THEN
      S2N_QTPS_START_TAC THEN
      ARM_STEPS_TAC S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_EXEC (1--9) THEN
      S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
      ARM_STEPS_TAC S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_EXEC (10--11) THEN
      S2N_FINAL_TAC THEN
      REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bytelist_clauses] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MAX b a = b`; WORD_VAL] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `val(qs:int32) = 0`)) THEN
      REWRITE_TAC[VAL_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
      REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
      CONV_TAC WORD_RULE;
      SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + val(qs:int32))`
      ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      S2N_QTPS_CALL_TAC THEN S2N_QTPS_END_TAC THEN
      REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; READ_BYTELIST_EQ_BYTES] THEN
      ASM_REWRITE_TAC[]];
    (* The contract of the error: the blob is not empty *)
    ASM_CASES_TAC `val(qs:int32) = 0` THENL
     [MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_QTPS_CALL_TAC THEN S2N_QTPS_END_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The extended contracts, for any location of the stuffer: the same proof   *)
(* (the blob of the parameters is read from the region of the environment,   *)
(* which is apart from the stuffer).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_QUIC_TRANSPORT_PARAMS_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_QUIC_TRANSPORT_PARAMS_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_qtps_data_gcc13_O2; s2n_qtps_size_gcc13_O2] THEN
  ABBREV_TAC
   `qd:int64 =
    word(cc DIV 2 EXP
         (8 * s2n_connection__our_quic_transport_parameters__data))` THEN
  ABBREV_TAC
   `qs:int32 =
    word(cc DIV 2 EXP
         (8 * s2n_connection__our_quic_transport_parameters__size))` THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2;
              s2n_extension_send_send_error_xcontract_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(qv:byte list) = val(qs:int32)`
    then REWRITE_TAC[th; WORD_VAL] else NO_TAC) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [(* The contract of success *)
    ASM_CASES_TAC `val(qs:int32) = 0` THENL
     [SUBGOAL_THEN `qv:byte list = []` SUBST_ALL_TAC THENL
       [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL]; ALL_TAC] THEN
      S2N_QTPS_START_TAC THEN
      ARM_STEPS_TAC S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_EXEC (1--9) THEN
      S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
      ARM_STEPS_TAC S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_EXEC (10--11) THEN
      S2N_FINAL_TAC THEN
      REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bytelist_clauses] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MAX b a = b`; WORD_VAL] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `val(qs:int32) = 0`)) THEN
      REWRITE_TAC[VAL_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
      REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
      CONV_TAC WORD_RULE;
      SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + val(qs:int32))`
      ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      S2N_QTPS_CALL_TAC THEN S2N_QTPS_END_TAC THEN
      REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; READ_BYTELIST_EQ_BYTES] THEN
      ASM_REWRITE_TAC[]];
    (* The contract of the error: the blob is not empty *)
    ASM_CASES_TAC `val(qs:int32) = 0` THENL
     [MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_QTPS_CALL_TAC THEN S2N_QTPS_END_TAC]);;
