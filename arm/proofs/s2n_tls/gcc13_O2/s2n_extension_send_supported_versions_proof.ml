(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_send_supported_versions_spec.ml:    *)
(* the theorem of s2n_extension_send_spec.ml for the fields of the extension *)
(* type, with the contracts of its callbacks proved from the theorems of     *)
(* s2n_extension_send_if_tls13_connection and                                *)
(* s2n_server_supported_versions_send. The contracts are about the bytes of *)
(* the connection, so the proof first shows that the fields of the           *)
(* precondition are the bytes of cc (the stuffer handshake.io, where the     *)
(* bytes may differ from cc, has none of them). The extended contracts of    *)
(* the send callback cover both locations of the stuffer: for handshake.io   *)
(* the separation of the stuffer from the server protocol version, which     *)
(* the callee needs, comes from the offsets of the two fields.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_supported_versions_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SV_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_send_if_tls13_connection"];;

(* ------------------------------------------------------------------------- *)
(* Bytes and 32-bit words in a region of memory with known contents.         *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_READ_BYTES8 = prove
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

let S2N_SV_READ_BYTES32 = prove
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

(* The fields of the connection that the callbacks read, from its bytes cc   *)

let s2n_sv_fields_gcc13_O2 = new_definition
 `s2n_sv_fields_gcc13_O2 (cc:num) (actual:byte) (mode:int32) (cv:byte)
                         (sv:byte) <=>
    word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)) =
    actual /\
    word(cc DIV 2 EXP (8 * s2n_connection__mode)) = mode /\
    word(cc DIV 2 EXP (8 * s2n_connection__client_protocol_version)) = cv /\
    word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)) = sv`;;

let S2N_SV_FIELDS = prove
 (`!conn cc s.
     read (memory :> bytes(conn,s2n_connection_size)) s = cc
     ==> read (memory :> bytes8(word_add conn
                (word s2n_connection__actual_protocol_version))) s =
         word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)) /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__mode))) s =
         word(cc DIV 2 EXP (8 * s2n_connection__mode)) /\
         read (memory :> bytes8(word_add conn
                (word s2n_connection__client_protocol_version))) s =
         word(cc DIV 2 EXP (8 * s2n_connection__client_protocol_version)) /\
         read (memory :> bytes8(word_add conn
                (word s2n_connection__server_protocol_version))) s =
         word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC S2N_SV_READ_BYTES8; MATCH_MP_TAC S2N_SV_READ_BYTES32;
    MATCH_MP_TAC S2N_SV_READ_BYTES8; MATCH_MP_TAC S2N_SV_READ_BYTES8] THEN
  EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The contract of the should_send callback, from the theorem of             *)
(* s2n_extension_send_if_tls13_connection: its result is the C bool of the   *)
(* comparison, for the fields of the bytes cc.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_SHOULD_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc actual mode cv sv.
     s2n_sv_fields_gcc13_O2 cc actual mode cv sv
     ==> s2n_extension_send_should_send_contract_gcc13_O2
          (word(pc + s2n_extension_send_if_tls13_connection)) 256 pc
          tga mmf msf tlsb ea el ev conn cc
          (33 < val(s2n_connection_protocol_version_gcc13_O2
                     actual mode cv sv))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sv_fields_gcc13_O2] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_should_send_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SV_FIELDS o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `cc:num`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                `sv:byte`; `pc:num`; `returnaddress:int64`;
                `stackpointer:int64`]
   S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_SV_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The contracts of the send callback, from the theorem of                   *)
(* s2n_server_supported_versions_send: the two bytes of the version for the  *)
(* server protocol version of the bytes cc, or S2N_ERR_STUFFER_IS_FULL if    *)
(* they do not fit.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_VERSION_LENGTH = prove
 (`!v. LENGTH(tls_supported_versions_server v) = 2`,
  REWRITE_TAC[tls_supported_versions_server; LENGTH_TLS_U16]);;

let S2N_SV_SEND_TAC =
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32) /\ ~(out:int64 = word 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (out:int64,40)
     (word_add conn (word s2n_connection__server_protocol_version),1)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    COND_CASES_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC; ALL_TAC] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC];;

let S2N_SV_SEND_CALL_TAC =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SV_FIELDS o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `cc:num`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `out:int64`; `sv:byte`; `bdata:int64`;
                `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
                `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
                `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
     S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_SV_EXEC "s1";;

let S2N_SV_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc sv.
     word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)) =
     (sv:byte)
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_server_supported_versions_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc
          (tls_supported_versions_server
            (word(256 * (val sv DIV 10) + val sv MOD 10)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2;
              S2N_SV_VERSION_LENGTH] THEN
  S2N_SV_SEND_TAC THEN
  SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 1) /\
                ~(val bsize < val wc + 2)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_SV_SEND_CALL_TAC THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC WORD_RULE);;

(* The end of a path, with the values of 32-bit variables abbreviated for   *)
(* the frame (CONTAINED_TAC ignores the facts about val)                    *)

let S2N_SV_FINAL_TAC =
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

let S2N_SV_SEND_ERROR = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc sv.
     word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)) =
     (sv:byte)
     ==> s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_server_supported_versions_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc
          (tls_supported_versions_server
            (word(256 * (val sv DIV 10) + val sv MOD 10)))
          S2N_ERR_STUFFER_IS_FULL`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_error_xcontract_gcc13_O2;
              S2N_SV_VERSION_LENGTH] THEN
  S2N_SV_SEND_TAC THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THENL
   [ALL_TAC;
    SUBGOAL_THEN `val(bsize:int32) - val(wc:int32) = 1` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC]] THEN
  S2N_SV_SEND_CALL_TAC THEN
  S2N_SV_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The fields of the extension type: its pointers are not NULL (they are not *)
(* multiples of 4096), its type is supported with the id 11, it is a         *)
(* response, its minimum version is 0, and the data of the extension are 2   *)
(* bytes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_NONZERO = prove
 (`!pc k. aligned 4096 (word pc:int64) /\ ~(k MOD 4096 = 0)
          ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned; GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `\n. n MOD 4096`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. (n MOD 2 EXP 64) MOD 4096 = n MOD 4096`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
    REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`; MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `pc:num`)) (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL] THEN ASM_REWRITE_TAC[]);;

let S2N_SV_FACTS = prove
 (`MEM tls_ext_supported_versions s2n_supported_extensions_gcc13_O2 /\
   s2n_extension_id_gcc13_O2 tls_ext_supported_versions = 11 /\
   bit 0 (word 1:byte) /\ val(word 0:int16) = 0 /\
   ~(2 EXP 16 <= 2)`,
  REWRITE_TAC[tls_ext_supported_versions; s2n_supported_extensions_gcc13_O2;
              s2n_extension_id_gcc13_O2; s2n_extension_index_gcc13_O2;
              MEM] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SV_ADDR = prove
 (`!pc k m. word_add (word(pc + k):int64) (word m) = word(pc + k + m)`,
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The fields of the connection in the bytes with the fields of the stuffer: *)
(* those of cc (they are below the write cursor of handshake.io).            *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_IO_WORD = prove
 (`!ins cc (w:int32) (h:int32) (f:byte) k.
     k + 4 <= 1900
     ==> (word(s2n_extension_send_io_gcc13_O2 ins cc w h f DIV
               2 EXP (8 * k)):byte =
          word(cc DIV 2 EXP (8 * k))) /\
         (word(s2n_extension_send_io_gcc13_O2 ins cc w h f DIV
               2 EXP (8 * k)):int32 =
          word(cc DIV 2 EXP (8 * k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ins:bool`; `cc:num`; `w:int32`; `h:int32`; `f:byte`;
                `k:num`; `1`] S2N_EXTENSION_SEND_IO_BYTES) THEN
  MP_TAC(SPECL [`ins:bool`; `cc:num`; `w:int32`; `h:int32`; `f:byte`;
                `k:num`; `4`] S2N_EXTENSION_SEND_IO_BYTES) THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 4 <= 1900 ==> k + 1 <= 1900`] THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

let S2N_SV_IO_FIELDS = prove
 (`!ins cc (w:int32) (h:int32) (f:byte) actual mode cv sv.
     s2n_sv_fields_gcc13_O2 (s2n_extension_send_io_gcc13_O2 ins cc w h f)
      actual mode cv sv <=>
     s2n_sv_fields_gcc13_O2 cc actual mode cv sv`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sv_fields_gcc13_O2] THEN
  SIMP_TAC[S2N_SV_IO_WORD; ARITH]);;

(* A conditional hypothesis of the theorem of s2n_extension_send from the    *)
(* one of the statement with the same condition (their lists of regions are  *)
(* in different orders)                                                      *)

let S2N_SV_IMP_TAC =
  W(fun (asl,w) ->
    if not(is_imp w) then NO_TAC else
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = lhand w)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN NONOVERLAPPING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof: if the fields of the precondition are not those of cc, the     *)
(* precondition is false; otherwise the theorem of s2n_extension_send for    *)
(* the extension type, with the contracts above (the should_send one         *)
(* extended), whose precondition, postcondition (the two errors of a full    *)
(* stuffer are merged) and frame are those of the statement.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_SUPPORTED_VERSIONS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EXTENSION_SEND_SUPPORTED_VERSIONS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `ins:bool`; `cc:num`;
    `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`; `rcv:num`; `snt:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  ASM_CASES_TAC `s2n_sv_fields_gcc13_O2 cc actual mode cv sv` THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SV_FIELDS o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `read (memory :> bytes(conn,4280)) s`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~s2n_sv_fields_gcc13_O2 cc actual mode cv sv`)) THEN
    SUBST1_TAC(SYM(SPECL [`ins:bool`; `cc:num`; `wc:int32`; `hwm:int32`;
                          `fl:byte`; `actual:byte`; `mode:int32`; `cv:byte`;
                          `sv:byte`] S2N_SV_IO_FIELDS)) THEN
    ASM_REWRITE_TAC[s2n_sv_fields_gcc13_O2]] THEN
  SUBGOAL_THEN
   `~(word(pc + data_s2n_server_supported_versions_extension):int64 =
      word 0) /\
    ~(word(pc + s2n_server_supported_versions_send):int64 = word 0) /\
    ~(word(pc + s2n_extension_send_if_tls13_connection):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_SV_NONZERO THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`word(pc + data_s2n_server_supported_versions_extension):int64`;
    `conn:int64`; `out:int64`; `ins:bool`; `tls_ext_supported_versions`;
    `word 1:byte`;
    `word 0:int16`; `word(pc + s2n_server_supported_versions_send):int64`;
    `word(pc + s2n_extension_send_if_tls13_connection):int64`; `cc:num`;
    `actual:byte`; `rcv:num`; `snt:num`;
    `33 < val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)`;
    `tls_supported_versions_server
      (word(256 * (val(sv:byte) DIV 10) + val sv MOD 10))`;
    `S2N_ERR_STUFFER_IS_FULL:num`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `xa:int64`; `xl:num`; `xv:num`]
   S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[S2N_SV_FACTS; S2N_SV_VERSION_LENGTH; S2N_SV_ADDR; ALL] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_sv_fields_gcc13_O2] o
    check (fun th ->
      concl th = `s2n_sv_fields_gcc13_O2 cc actual mode cv sv`)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
        MATCH_MP_TAC S2N_SV_SHOULD_SEND THEN
        ASM_REWRITE_TAC[S2N_SV_IO_FIELDS] THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_SV_SEND THEN
        ASM_SIMP_TAC[S2N_SV_IO_WORD; ARITH] THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_SV_SEND_ERROR THEN
        ASM_SIMP_TAC[S2N_SV_IO_WORD; ARITH] THEN NO_TAC) THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
    S2N_SV_IMP_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ARITH_RULE `!n. n < 0 <=> F`; subsumed];
    REPEAT GEN_TAC THEN BETA_TAC THEN
    REWRITE_TAC[ARITH_RULE `!n. n < 0 <=> F`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
                (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN
    TRY(DISCH_THEN ACCEPT_TAC) THEN ASM_ARITH_TAC]);;
