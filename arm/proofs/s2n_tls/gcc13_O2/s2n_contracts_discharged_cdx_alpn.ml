(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The recv callback s2n_client_alpn_recv (application_layer_protocol_       *)
(* negotiation) for the narrow contract with a second region                 *)
(* (s2n_cdx_recv_contract_gcc13_O2 of s2n_cdx_lift_spec.ml): the lemma       *)
(* S2N_CD5_CLIENT_ALPN_RECV of s2n_contracts_discharged_5.ml, restated (its  *)
(* proof is that proof, with the prefix S2N_CDX5_ for the helpers).          *)
(*                                                                           *)
(* The region is the 256 bytes of application_protocol. No list of the       *)
(* server (no connection's list and no configuration) gives S2N_ERR_NULL; an *)
(* empty server's list, a client's list ignored and no protocol in common    *)
(* are successes, fewer than 2 bytes (S2N_ERR_STUFFER_OUT_OF_DATA) and a     *)
(* name that cannot be read (S2N_ERR_BAD_MESSAGE) errors, all with the field *)
(* unchanged; a protocol chosen gives s2n_alpn_protocol_gcc13_O2. The        *)
(* configuration and the bytes of the server's list (the connection's own    *)
(* list, or that of the configuration) are in the image, in the data segment *)
(* or in the second region (s2n_cdx_env_gcc13_O2), with the facts about them *)
(* for the states that fix their contents (s2n_cdx_state_gcc13_O2: the GOT   *)
(* slot of memcmp is read from the data segment, the configuration from the  *)
(* second region). The contract of memcmp keeps (ea,el): it does not read    *)
(* it.                                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_helpers5.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_alpn_recv_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_alpn_recv"; "s2n_connection__config";
   "s2n_connection__application_protocol";
   "s2n_connection__application_protocols_overridden";
   "s2n_connection__application_protocols_overridden__size";
   "s2n_config__application_protocols"; "got_memcmp"; "libs2n_data";
   "libs2n_data_size"; "s2n_config_size"; "s2n_connection_size";
   "S2N_ERR_NULL"; "S2N_ERR_STUFFER_OUT_OF_DATA"; "S2N_ERR_BAD_MESSAGE"];;

let S2N_CDX5_ALPN_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_client_alpn_recv"];;

(* The choice for the server's list sv and the client's data d (if the list  *)

(* is taken), and the results                                                *)

let s2n_cdx5_alpn_select_gcc13_O2 = new_definition
 `s2n_cdx5_alpn_select_gcc13_O2 (sv:byte list) (d:byte list) =
    s2n_alpn_select_gcc13_O2 (LENGTH sv) sv
     (s2n_cdx5_the_gcc13_O2(FST(s2n_cdx5_the_gcc13_O2
       (s2n_get_alpn_list_gcc13_O2 d))))`;;

let s2n_cdx5_alpn_ok_gcc13_O2 = new_definition
 `s2n_cdx5_alpn_ok_gcc13_O2 (osize:int32) (config:int64) (psize:int32) sv d <=>
    ~(osize = word 0 /\ config = word 0) /\
    (psize = word 0 \/
     ~(LENGTH d < 2) /\
     (FST(s2n_cdx5_the_gcc13_O2(s2n_get_alpn_list_gcc13_O2 d)) = NONE \/
      ~(s2n_cdx5_alpn_select_gcc13_O2 sv d = NONE)))`;;

let s2n_cdx5_alpn_region_gcc13_O2 = new_definition
 `s2n_cdx5_alpn_region_gcc13_O2 (osize:int32) (config:int64) (psize:int32)
     sv d cw =
    if ~(osize = word 0 /\ config = word 0) /\ ~(psize = word 0) /\
       ~(LENGTH d < 2) /\
       ~(FST(s2n_cdx5_the_gcc13_O2(s2n_get_alpn_list_gcc13_O2 d)) = NONE) /\
       ~(s2n_cdx5_alpn_select_gcc13_O2 sv d = NONE) /\
       ~(FST(s2n_cdx5_the_gcc13_O2(s2n_cdx5_alpn_select_gcc13_O2 sv d)) = NONE)
    then s2n_alpn_protocol_gcc13_O2 cw
          (s2n_cdx5_the_gcc13_O2(FST(s2n_cdx5_the_gcc13_O2
            (s2n_cdx5_alpn_select_gcc13_O2 sv d))))
    else cw`;;

(* ------------------------------------------------------------------------- *)
(* The empty list of the server. When the list that the callback uses (the   *)
(* connection's own list, or that of the configuration) is empty, the        *)
(* callback returns success before it reads anything else: it asks           *)
(* s2n_connection_get_protocol_preferences for the blob of the list and      *)
(* tests its size. The theorem of the callback assumes that the data pointer *)
(* of the list is not NULL for any list, even an empty one, which is false   *)
(* for the configuration of a server that sets no list (its blob is zero:    *)
(* the case of every state of the handler of the ClientHello in the dumps of *)
(* the regression), so the path is proved here from the code, with the       *)
(* theorem of s2n_connection_get_protocol_preferences: the connection has no *)
(* list of its own and the list of its configuration, which is not NULL and  *)
(* lies in the image, the data segment or the second region, has size 0.     *)
(* The data pointer of the list is not used.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CDX5_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CDX5_PCV (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try rhs(concl(snd(find (fun (_,th) ->
        is_eq(concl th) && lhand(concl th) = pct) asl)))
  with Failure _ -> `T`;;

let S2N_CDX5_BRANCH_TAC ths =
  W(fun g -> if is_cond(S2N_CDX5_PCV g) then S2N_PC_TAC ths else
             FAIL_TAC "no branch") THEN
  W(fun g -> if is_cond(S2N_CDX5_PCV g) then FAIL_TAC "unresolved branch"
             else ALL_TAC);;

let S2N_CDX5_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_CDX5_ALPN_EMPTY_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc cw d config err.
     word(cc DIV 2 EXP
       (8 * s2n_connection__application_protocols_overridden__size)) =
     word 0:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     ~(config = word 0) /\ val config + s2n_config_size <= 2 EXP 64 /\
     s2n_cdx_env_gcc13_O2 pc xa xl (config,s2n_config_size) /\
     (!s. s2n_cdx_state_gcc13_O2 pc xa xl xv dv s
          ==> read (memory :> bytes32(word_add config
                     (word(s2n_config__application_protocols + 8)))) s =
              word 0:int32)
     ==> s2n_cdx_recv_contract_gcc13_O2
          (word(pc + s2n_client_alpn_recv)) 512 pc
          tga mmf msf tlsb ea el ev xa xl xv dv conn cc
          (word_add conn (word s2n_connection__application_protocol)) 256
          cw d T cw err`;;

let S2N_CDX5_ALPN_EMPTY = prove
 (S2N_CDX5_ALPN_EMPTY_STMT,
  let ex = S2N_TLS_GCC13_O2_EXEC
            ["s2n_client_alpn_recv"; "plt_tls_get_addr"] in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let gp = sim
    S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gp_args =
   [`conn:int64`; `read X1 s`; `word 0:int32`; `config:int64`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_connection_get_protocol_preferences",
    (fun k -> gp gp_args k)]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [h1;h2;h3;h4;h5;h6] ->
        LABEL_TAC "e1" h1 THEN LABEL_TAC "e2" h2 THEN ASSUME_TAC h3 THEN
        ASSUME_TAC h4 THEN ASSUME_TAC h5 THEN LABEL_TAC "env" h6
    | _ -> failwith "S2N_CDX5_ALPN_EMPTY") THEN
  REWRITE_TAC[s2n_cdx_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  S2N_CDX_ENV_FACTS_TAC `(config:int64,s2n_config_size)` THEN
  (* the address of the pointer to the list, on the stack, is not NULL *)
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 128)) (word 56):int64 = word 0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `word_add (word_sub stackpointer (word 128)) (word 56):int64 =
                  word_add (word_sub stackpointer (word 512)) (word 440)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    MP_TAC(SPECL [`word_sub stackpointer (word 512):int64`; `512`; `440`]
      S2N_CDX5_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* and the pointer to the blob of the list, inside the configuration *)
  MP_TAC(SPECL [`config:int64`; `s2n_config_size:num`; `56`]
    S2N_CDX5_NOT_ZERO_PTR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; DISCH_TAC] THEN
  S2N_CDX5_VALS_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_CDX_STATE_TAC "env" THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_CDX5_FIELDS_TAC
   [S2N_CDX5_READ_BYTES32,
    `s2n_connection__application_protocols_overridden__size:num`;
    S2N_CDX5_READ_BYTES64, `s2n_connection__config:num`] THEN
  REMOVE_THEN "e1" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  REMOVE_THEN "e2" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  run THEN
  W(fun g -> if is_cond(S2N_CDX5_PCV g)
             then S2N_CDX5_BRANCH_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0] THEN run
             else ALL_TAC) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  TRY(CONV_TAC WORD_RULE));;

let S2N_CDX5_ALPN_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc cw d osize config pdata
   psize sv mcf.
     word(cc DIV 2 EXP
       (8 * s2n_connection__application_protocols_overridden__size)) =
     osize:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     (~(osize = word 0)
      ==> word(cc DIV 2 EXP
            (8 * s2n_connection__application_protocols_overridden)) =
          pdata /\
          psize = osize) /\
     (osize = word 0 /\ ~(config = word 0)
      ==> val config + s2n_config_size <= 2 EXP 64 /\
          s2n_cdx_env_gcc13_O2 pc xa xl (config,s2n_config_size)) /\
     (~(osize = word 0 /\ config = word 0)
      ==> (~(psize = word 0) ==> ~(pdata = word 0)) /\
          val pdata + val psize < 2 EXP 64 /\
          s2n_cdx_env_gcc13_O2 pc xa xl (pdata,val psize)) /\
     (!s. s2n_cdx_state_gcc13_O2 pc xa xl xv dv s
          ==> read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
              (osize = word 0 /\ ~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__application_protocols))) s =
                   pdata /\
                   read (memory :> bytes32(word_add config
                          (word(s2n_config__application_protocols + 8))))
                        s = psize) /\
              (~(osize = word 0 /\ config = word 0)
               ==> read (memory :> bytelist(pdata,val psize)) s = sv))
     ==> s2n_cdx_recv_contract_gcc13_O2
          (word(pc + s2n_client_alpn_recv)) 512 pc
          tga mmf msf tlsb ea el ev xa xl xv dv conn cc
          (word_add conn (word s2n_connection__application_protocol)) 256
          cw d
          (s2n_cdx5_alpn_ok_gcc13_O2 osize config psize sv d)
          (s2n_cdx5_alpn_region_gcc13_O2 osize config psize sv d cw)
          (if osize = word 0 /\ config = word 0 then S2N_ERR_NULL
           else if LENGTH d < 2 then S2N_ERR_STUFFER_OUT_OF_DATA
           else S2N_ERR_BAD_MESSAGE)`;;

let S2N_CDX5_ALPN_LEAF_TAC psz =
  ENSURES_INIT_TAC "s0" THEN
  S2N_CDX_STATE_TAC "env" THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_CDX5_FIELDS_TAC
   [S2N_CDX5_READ_BYTES32,
    `s2n_connection__application_protocols_overridden__size:num`;
    S2N_CDX5_READ_BYTES64, `s2n_connection__config:num`;
    S2N_CDX5_READ_BYTES64,
    `s2n_connection__application_protocols_overridden:num`]
  THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `osize:int32`;
    `config:int64`; `pdata:int64`; psz; `sv:byte list`; `cw:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`;
    `d:byte list`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `mcf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`]
   S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[s2n_alpn_prefs_gcc13_O2] THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; option_DISTINCT;
                  S2N_GET_ALPN_LIST_GCC13_O2_NONE;
                  S2N_CDX5_UNWIND; S2N_CDX5_UNWIND1] THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_CDX5_ADDR_CONV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_CDX5_NOT_ZERO_RANGE THEN
        EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_CDX5_NOT_ZERO_RANGE THEN
        EXISTS_TAC `s2n_config_size:num` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_CDX5_NOT_ZERO_PTR THEN
        EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    TRY(S2N_CDX5_APART_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CDX5_ALPN_EXEC "s1" THEN
  S2N_FINAL_TAC THEN S2N_CDX5_END_TAC ALL_TAC;;

let S2N_CDX_CLIENT_ALPN_RECV = prove
 (S2N_CDX5_ALPN_STMT,
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let main psplit psz =
    let leaf = S2N_CDX5_ALPN_LEAF_TAC psz in
    (if psplit then
       ASM_CASES_TAC `psize:int32 = word 0` THENL
        [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
         MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
           `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
           `xl:num`; `xv:num`; `dv:num`; `conn:int64`; `cc:num`; `cw:num`;
           `d:byte list`; `config:int64`; `0`] S2N_CDX5_ALPN_EMPTY) THEN
         ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
           X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
           REMOVE_THEN "env" (MP_TAC o SPEC `s:armstate`) THEN
           ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
           ALL_TAC] THEN
         REWRITE_TAC[s2n_cdx_recv_contract_gcc13_O2] THEN
         DISCH_THEN(MP_TAC o SPECL [`stuffer:int64`; `bdata:int64`;
           `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
           `returnaddress:int64`; `stackpointer:int64`]) THEN
         ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                         SOME_FLAGS; MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                         MODIFIABLE_UPPER_SIMD_REGS];
         ASM_REWRITE_TAC[] THEN
         S2N_CDX5_RESOLVE_WITH_TAC [ASSUME `~(psize:int32 = word 0)`]]
     else S2N_CDX5_RESOLVE_WITH_TAC [ASSUME `~(osize:int32 = word 0)`]) THEN
    split `LENGTH(d:byte list) < 2` THENL [leaf; ALL_TAC] THEN
    MP_TAC(ISPEC `s2n_get_alpn_list_gcc13_O2 d` (cases "option")) THEN
    ASM_REWRITE_TAC[S2N_GET_ALPN_LIST_GCC13_O2_NONE; EXISTS_PAIR_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(byte list)option`
      (X_CHOOSE_TAC `r:byte list`)) THEN
    ASM_REWRITE_TAC[S2N_CDX5_THE; s2n_cdx5_alpn_select_gcc13_O2] THEN
    MP_TAC(ISPEC `x:(byte list)option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `cl:byte list` SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[S2N_CDX5_THE; option_DISTINCT] THENL [leaf; ALL_TAC] THEN
    MP_TAC(ISPEC `s2n_alpn_select_gcc13_O2 (LENGTH(sv:byte list)) sv cl`
      (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:(byte list)option` (X_CHOOSE_TAC `r':byte list`)))
    THEN ASM_REWRITE_TAC[S2N_CDX5_THE; option_DISTINCT] THENL
     [leaf; ALL_TAC] THEN
    MP_TAC(ISPEC `y:(byte list)option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `p:byte list` SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[S2N_CDX5_THE; option_DISTINCT] THEN leaf in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "env" (last cs)) THEN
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
  S2N_CDX_DATA_FACTS_TAC `(word(pc + got_memcmp):int64,8)` THEN
  REWRITE_TAC[s2n_cdx5_alpn_ok_gcc13_O2; s2n_cdx5_alpn_region_gcc13_O2] THEN
  ASM_CASES_TAC `osize:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [S2N_CDX5_ALPN_LEAF_TAC `psize:int32`; ALL_TAC] THEN
    S2N_CDX5_RESOLVE_WITH_TAC [ASSUME `osize:int32 = word 0`;
                              ASSUME `~(config:int64 = word 0)`] THEN
    S2N_CDX_ENV_FACTS_TAC `(config:int64,s2n_config_size)` THEN
    S2N_CDX_ENV_FACTS_TAC `(pdata:int64,val(psize:int32))` THEN
    main true `psize:int32`;
    ALL_TAC] THEN
  S2N_CDX5_RESOLVE_WITH_TAC [ASSUME `~(osize:int32 = word 0)`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th =
    `psize:int32 = osize`)) THEN
  S2N_CDX_ENV_FACTS_TAC `(pdata:int64,val(osize:int32))` THEN
  ASM_REWRITE_TAC[] THEN main false `osize:int32`);;
