(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The recv callbacks of the extensions of a ClientHello meet the            *)
(* generalized contract of the recv callbacks                                *)
(* (s2n_extension_recv_recv_gcontract_gcc13_O2 of                            *)
(* s2n_extension_recv_gen_spec.ml).                                          *)
(*                                                                           *)
(* The callbacks that neither allocate nor use AWS-LC (supported_versions,   *)
(* supported_groups, signature_algorithms, application_layer_protocol_       *)
(* negotiation, server_name, max_fragment_length, status_request, cookie,    *)
(* psk_key_exchange_modes, extended_master_secret, ec_point_formats, npn,    *)
(* signed_certificate_timestamp and renegotiation_info) have lemmas for the  *)
(* narrow contract s2n_extension_recv_recv_contract_gcc13_O2 (the files      *)
(* s2n_contracts_discharged_2.ml to _5.ml and _kexrecv.ml, and               *)
(* s2n_extension_process_server_name_proof.ml): they meet the generalized    *)
(* one by lifting, S2N_RG_LIFT below, from the lifting lemma                 *)
(* S2N_ERG_NARROW_LIFT. No callback proof is redone. The lifted lemma has    *)
(* the antecedents of the narrow one and the allocator model; its outcome    *)
(* relations R and E say what the narrow contract fixes (the callback has    *)
(* the result b, writes the contents cw' of its region (wo,wl) of the        *)
(* connection and fails with the error err, and leaves AWS-LC's region as it *)
(* is) and are unfolded by the users.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_3.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_4.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_5.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_kexrecv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_server_name_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_early_data_indiction_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_pq_kem_recv_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The lifting of a lemma for the narrow contract of a recv callback         *)
(* (s2n_extension_recv_recv_contract_gcc13_O2, with the region (wa,wl) of    *)
(* the connection that the callback may write and its contents cw) to the    *)
(* generalized contract, by S2N_ERG_NARROW_LIFT: for any allocator model,    *)
(* second region, state of AWS-LC and decoder, with the relations R and E    *)
(* that say what the narrow contract fixes (the callback has the result b,   *)
(* writes the contents cw' of the region, fails with the error err, and      *)
(* leaves AWS-LC's region as it is). The region is conn or conn + wo for a   *)
(* numeral wo; if it is a variable wa, wo becomes a variable of the lemma    *)
(* with the facts that the lifting lemma needs about it.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_RG_LIFT (th:thm) : thm =
  let vs0 = fst(strip_forall(concl th)) in
  let th0 = SPEC_ALL th in
  let ants,con = (match concl th0 with
      Comb(Comb(Const("==>",_),a),c) -> Some a,c | c -> None,c) in
  let _,args = strip_comb con in
  let conn = el 10 args and cc = el 11 args and wa = el 12 args and
      wl = el 13 args and cw = el 14 args in
  let base = ["xa";"xl";"xv";"dv";"ka";"kl";"ko";"regions";"align";
              "heap_repr";"live";"alloc";"free"] in
  let fvs = map (fst o dest_var) (frees(concl th)) in
  if exists (fun n -> mem n fvs) base ||
     (mem "wo" fvs && (match wa with Var(_,_) -> true | _ -> false))
  then failwith "S2N_RG_LIFT: variable clash" else ();
  let wo,th0' =
    if wa = conn then `0`,th0
    else (match wa with
        Comb(Comb(Const("word_add",_),_),Comb(Const("word",_),k)) -> k,th0
      | Var(_,_) ->
          let wo = `wo:num` in
          wo,INST [mk_comb(mk_comb(`word_add:int64->int64->int64`,conn),
                           mk_comb(`word:num->int64`,wo)),wa] th0
      | _ -> failwith "S2N_RG_LIFT: region") in
  let cwt = list_mk_comb(`s2n_elp_bytes_gcc13_O2`,[cc; wo; wl]) in
  let th1 = if is_var cw then INST [cwt,cw] th0' else
            if cw = cwt then th0' else failwith "S2N_RG_LIFT: contents" in
  let con1 = (match concl th1 with
      Comb(Comb(Const("==>",_),_),c) -> c | c -> c) in
  let _,args1 = strip_comb con1 in
  let lift = SPECL [el 0 args1; el 2 args1; el 3 args1; el 4 args1;
    el 5 args1; el 6 args1; el 7 args1; el 8 args1; el 9 args1; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    conn; cc; wo; wl; el 15 args1; el 16 args1; el 17 args1;
    el 18 args1] S2N_ERG_NARROW_LIFT in
  let lift' = PURE_REWRITE_RULE[WORD_ADD_0] lift in
  let pre = conjuncts(lhand(concl lift')) in
  let am = el 0 pre and ranges = [el 1 pre; el 2 pre; el 3 pre] in
  assert (el 4 pre = con1);
  let closed = (match wo with Var(_,_) -> false | _ -> true) in
  let rths = if closed then map ARITH_RULE ranges else map ASSUME ranges in
  let others = if closed then [am] else am :: ranges in
  let nth = (match ants with Some a -> MP th1 (ASSUME a) | None -> th1) in
  let body = MP lift' (end_itlist CONJ (ASSUME am :: rths @ [nth])) in
  let th2 = PURE_REWRITE_RULE[IMP_IMP]
    (itlist DISCH (others @ (match ants with Some a -> [a] | None -> []))
       body) in
  let allvars = vs0 @ [`xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`;
    `kl:num`; `ko:num->K`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `wo:num`] in
  let fv = frees(concl th2) in
  GENL (filter (fun v -> mem v fv) allvars @ subtract fv allvars) th2;;

(* ------------------------------------------------------------------------- *)
(* The lemmas of the callbacks of the narrow contract, lifted.               *)
(* ------------------------------------------------------------------------- *)

let S2N_RG_CLIENT_EMS_RECV = S2N_RG_LIFT S2N_CD2_CLIENT_EMS_RECV;;

let S2N_RG_EC_POINT_FORMAT_RECV = S2N_RG_LIFT S2N_CD2_EC_POINT_FORMAT_RECV;;

let S2N_RG_CLIENT_CERT_STATUS_REQUEST_RECV =
  S2N_RG_LIFT S2N_CD3_CLIENT_CERT_STATUS_REQUEST_RECV;;

let S2N_RG_CLIENT_COOKIE_RECV = S2N_RG_LIFT S2N_CD3_CLIENT_COOKIE_RECV;;

let S2N_RG_PSK_KEY_EXCHANGE_MODES_RECV =
  S2N_RG_LIFT S2N_CD4_PSK_KEY_EXCHANGE_MODES_RECV;;

let S2N_RG_CLIENT_SUPPORTED_VERSIONS_RECV =
  S2N_RG_LIFT S2N_CD5_CLIENT_SUPPORTED_VERSIONS_RECV;;

let S2N_RG_CLIENT_SUPPORTED_GROUPS_RECV =
  S2N_RG_LIFT S2N_CD5_CLIENT_SUPPORTED_GROUPS_RECV;;

let S2N_RG_CLIENT_SIGNATURE_ALGORITHMS_RECV =
  S2N_RG_LIFT S2N_CD5_CLIENT_SIGNATURE_ALGORITHMS_RECV;;

let S2N_RG_CLIENT_ALPN_RECV = S2N_RG_LIFT S2N_CD5_CLIENT_ALPN_RECV;;

let S2N_RG_CLIENT_MAX_FRAG_LEN_RECV =
  S2N_RG_LIFT S2N_CD5_CLIENT_MAX_FRAG_LEN_RECV;;

let S2N_RG_CLIENT_SCT_LIST_RECV = S2N_RG_LIFT S2N_KR_CLIENT_SCT_LIST_RECV;;

let S2N_RG_CLIENT_NPN_RECV = S2N_RG_LIFT S2N_KR_CLIENT_NPN_RECV;;

let S2N_RG_CLIENT_RENEGOTIATION_RECV =
  S2N_RG_LIFT S2N_KR_CLIENT_RENEGOTIATION_RECV;;

(* ------------------------------------------------------------------------- *)
(* s2n_client_server_name_recv: the lemma has the 256 bytes of the name sn   *)
(* of the connection as the contents of the region (num_of_bytelist sn):     *)
(* the bytes of cc at the region are those of sn := bytelist_of_num 256 ...  *)
(* ------------------------------------------------------------------------- *)

let S2N_RG_SN_BYTES = prove
 (`!c k. s2n_elp_bytes_gcc13_O2 c k 256 MOD 256 EXP 256 =
         s2n_elp_bytes_gcc13_O2 c k 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `256 EXP 256 = 2 EXP (8 * 256)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_RG_CLIENT_SERVER_NAME_RECV =
  let th = SPEC_ALL S2N_PSN_RECV in
  let sn0 = `bytelist_of_num 256 (s2n_elp_bytes_gcc13_O2 cc
                s2n_connection__server_name 256)` in
  S2N_RG_LIFT
   (REWRITE_RULE[LENGTH_BYTELIST_OF_NUM; NUM_OF_BYTELIST_OF_NUM;
                 S2N_RG_SN_BYTES]
     (INST [sn0,`sn:byte list`] th));;

(* ------------------------------------------------------------------------- *)
(* s2n_client_early_data_indiction_recv: it writes the handshake type, the   *)
(* state machine and the state of early data of the connection (three words  *)
(* of 4 bytes, that the generalized contract allows), and its outcome is     *)
(* that of its theorem (S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_ *)
(* SUBROUTINE_CORRECT): for the message number mn, the compatibility mode of *)
(* the middlebox (en, a function of the fields of the connection and of the  *)
(* flags fflags of the configuration, which lies in the second region), the  *)
(* state machine sm and the state cur of early data, the result is a         *)
(* failure with S2N_ERR_UNSUPPORTED_EXTENSION if mn is not 0, with           *)
(* S2N_ERR_SAFETY if the mode is enabled and sm is the TLS 1.2 one, with     *)
(* S2N_ERR_INVALID_EARLY_DATA_STATE if the state does not allow a request,   *)
(* and otherwise a success that sets the three fields (the handshake type    *)
(* with the flags of the mode, the state machine to 2 when the mode is       *)
(* enabled, the state of early data to 1) and keeps the other bytes of the   *)
(* connection.                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_rg_edi_kept_gcc13_O2 = new_definition
 `s2n_rg_edi_kept_gcc13_O2 = [(0,2028); (2032,28); (2064,2056); (4124,156)]`;;

let s2n_rg_edi_ok_gcc13_O2 = new_definition
 `s2n_rg_edi_ok_gcc13_O2 (en:bool) (mn:int32) (sm:int32) (cur:int32) <=>
    mn = word 0 /\ ~(en /\ sm = word 1) /\
    s2n_early_data_transition_gcc13_O2 cur (word 1)`;;

let s2n_rg_edi_rel_gcc13_O2 = new_definition
 `s2n_rg_edi_rel_gcc13_O2 (en:bool) (mn:int32) (sm:int32) (htype:int32)
    (cur:int32) (cc:num) (c':num) <=>
    s2n_rg_edi_ok_gcc13_O2 en mn sm cur /\
    s2n_erg_keeps_gcc13_O2 s2n_rg_edi_kept_gcc13_O2 cc c' /\
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__handshake__handshake_type 4 =
    (if en then val(word_or (word_or htype (word MIDDLEBOX_COMPAT))
                           (word EARLY_CLIENT_CCS))
     else val htype) /\
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__handshake__state_machine 4 =
    (if en then 2 else val sm) /\
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__early_data_state 4 = 1`;;

let s2n_rg_edi_err_gcc13_O2 = new_definition
 `s2n_rg_edi_err_gcc13_O2 (en:bool) (mn:int32) (sm:int32) =
    if ~(mn = word 0) then S2N_ERR_UNSUPPORTED_EXTENSION
    else if en /\ sm = word 1 then S2N_ERR_SAFETY
    else S2N_ERR_INVALID_EARLY_DATA_STATE`;;

(* Reads of the fields of the connection from its bytes                      *)

let S2N_RGF_READ32 = prove
 (`!(conn:int64) cc k (x:int32) (s:armstate).
      read (memory :> bytes(conn,4280)) s = cc /\ k + 4 <= 4280 /\
      word(cc DIV 2 EXP (8 * k)) = x
      ==> read (memory :> bytes32(word_add conn (word k))) s = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `k:num`; `4`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN
  ASM_REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Const("word",_),_)),_) -> true
    | _ -> false)) THEN
  REWRITE_TAC[GSYM DIMINDEX_32; ARITH_RULE `8 * 4 = 32`; WORD_MOD_SIZE]);;

let S2N_RGF_READ8 = prove
 (`!(conn:int64) cc k (x:byte) (s:armstate).
      read (memory :> bytes(conn,4280)) s = cc /\ k + 1 <= 4280 /\
      word(cc DIV 2 EXP (8 * k)) = x
      ==> read (memory :> bytes8(word_add conn (word k))) s = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `k:num`; `1`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN
  ASM_REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Const("word",_),_)),_) -> true
    | _ -> false)) THEN
  REWRITE_TAC[GSYM DIMINDEX_8; ARITH_RULE `8 * 1 = 8`; WORD_MOD_SIZE]);;

let S2N_RGF_READ64 = prove
 (`!(conn:int64) cc k (x:int64) (s:armstate).
      read (memory :> bytes(conn,4280)) s = cc /\ k + 8 <= 4280 /\
      word(cc DIV 2 EXP (8 * k)) = x
      ==> read (memory :> bytes64(word_add conn (word k))) s = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `k:num`; `8`;
    `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN
  ASM_REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Const("word",_),_)),_) -> true
    | _ -> false)) THEN
  REWRITE_TAC[GSYM DIMINDEX_64; ARITH_RULE `8 * 8 = 64`; WORD_MOD_SIZE]);;

let S2N_RGF_READ =
  end_itlist CONJ [S2N_RGF_READ32; S2N_RGF_READ8; S2N_RGF_READ64];;

(* The bytes of the connection after a call: the value of a field, and the   *)
(* pieces that the callee leaves                                             *)

let S2N_RGF_FIELD32 = prove
 (`!(conn:int64) k (x:int32) (s:armstate).
     k + 4 <= 4280 /\
     read (memory :> bytes32(word_add conn (word k))) s = x
     ==> s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(conn,4280)) s) k 4 =
         val x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
                 `read (memory :> bytes(conn:int64,4280)) (s:armstate)`;
                 `k:num`; `4`; `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    match concl th with
      Comb(Comb(Const("=",_),_),Var(_,_)) -> true | _ -> false)) THEN
  REWRITE_TAC[S2N_ERGA_BYTES_WORD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`word_add conn (word k):int64`; `4`;
    `read (memory :> bytes(word_add conn (word k):int64,4)) (s:armstate)`;
    `s:armstate`] S2N_ERGA_READ_BOUND) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RGF_KEEP = prove
 (`!(conn:int64) cc p l (s:armstate).
     p + l <= 4280 /\
     read (memory :> bytes(word_add conn (word p),l)) s =
     s2n_elp_bytes_gcc13_O2 cc p l
     ==> s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(conn,4280)) s) p l =
         s2n_elp_bytes_gcc13_O2 cc p l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
                 `read (memory :> bytes(conn:int64,4280)) (s:armstate)`;
                 `p:num`; `l:num`; `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th]));;

(* The facts about the fields of the connection at the state s0 from the     *)
(* bytes of the connection and the relations of the statement.               *)

let S2N_RG_FIELDS_TAC =
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),s)),cc') ->
          cc' = `cc:num` && c = `memory :> bytes(conn:int64,4280)` &&
          s = `s0:armstate`
      | _ -> false) asl) in
    let rels = filter (fun th -> match concl th with
         Comb(Comb(Const("=",_),Comb(Const("word",_),
            Comb(Comb(Const("DIV",_),c),_))),_) -> c = `cc:num`
       | _ -> false) (map snd asl) in
    MAP_EVERY (fun rel ->
      let lhs = lhand(concl rel) and x = rand(concl rel) in
      let k = rand(rand(rand(rand lhs))) in
      let ty = type_of x in
      let idx = if ty = `:int32` then 0 else if ty = `:byte` then 1 else 2 in
      let n = if idx = 0 then 4 else if idx = 1 then 1 else 8 in
      let ar = EQT_ELIM(NUM_REDUCE_CONV
        (mk_binary "<=" (mk_binary "+" (k,mk_small_numeral n),`4280`))) in
      ASSUME_TAC(REWRITE_RULE[WORD_ADD_0]
        (MATCH_MP (el idx (CONJUNCTS S2N_RGF_READ))
                  (CONJ cth (CONJ ar rel))))) rels);;

let S2N_RG_EDI_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc d
   mn actual mode cv sv cflags config fflags htype sm cur.
     allocator_model regions align heap_repr live alloc free /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__message_number)) =
     (mn:int32) /\
     word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)) =
     (actual:byte) /\
     word(cc DIV 2 EXP (8 * s2n_connection__mode)) = (mode:int32) /\
     word(cc DIV 2 EXP (8 * s2n_connection__client_protocol_version)) =
     (cv:byte) /\
     word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)) =
     (sv:byte) /\
     word(cc DIV 2 EXP (8 * 0)) = (cflags:byte) /\
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = (config:int64) /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__handshake_type)) =
     (htype:int32) /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__state_machine)) =
     (sm:int32) /\
     word(cc DIV 2 EXP (8 * s2n_connection__early_data_state)) =
     (cur:int32) /\
     (~(config = word 0)
      ==> contained (config,s2n_config_size) (xa,xl) /\
          (!s. read (memory :> bytes(xa,xl)) s = xv
               ==> read (memory :> bytes8 config) s = (fflags:byte)))
     ==> s2n_extension_recv_recv_gcontract_gcc13_O2
          (word(pc + s2n_client_early_data_indiction_recv)) 65536 pc tga mmf
          msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live conn
          cc d
          (\m c' m'. m' = m /\
             s2n_rg_edi_rel_gcc13_O2
              (s2n_setup_middlebox_compat_enabled_gcc13_O2 actual mode cv sv
                cflags config fflags) mn sm htype cur cc c')
          (\m e m'. m' = m /\
             ~(s2n_rg_edi_ok_gcc13_O2
                (s2n_setup_middlebox_compat_enabled_gcc13_O2 actual mode cv
                  sv cflags config fflags) mn sm cur) /\
             e = s2n_rg_edi_err_gcc13_O2
                  (s2n_setup_middlebox_compat_enabled_gcc13_O2 actual mode cv
                    sv cflags config fflags) mn sm)`;;

let S2N_RGF_KEEP0 = GENL [`conn:int64`; `cc:num`; `l:num`; `s:armstate`]
  (REWRITE_RULE[WORD_ADD_0; ADD_CLAUSES]
    (SPECL [`conn:int64`; `cc:num`; `0`; `l:num`; `s:armstate`]
      S2N_RGF_KEEP));;

let S2N_RG_EDI_EN =
  `s2n_setup_middlebox_compat_enabled_gcc13_O2 actual mode cv sv cflags
     config fflags`;;

let S2N_RG_EDI_ERR_TAC =
  W(fun (asl,w) ->
    let eth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),l),_) ->
          l = `read (memory :> bytes32 (word_add tlsb (word 32))) s1`
      | _ -> false) asl) in
    let code = rand(rand(concl eth)) in
    DISJ2_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC WORD_REDUCE_CONV;
      EXISTS_TAC code THEN CONJ_TAC THENL
       [ACCEPT_TAC eth;
        REWRITE_TAC[s2n_rg_edi_ok_gcc13_O2; s2n_rg_edi_err_gcc13_O2] THEN
        ASM_REWRITE_TAC[]]]);;

(* the success: the pieces kept and the three fields                         *)

let S2N_RG_EDI_KEEPS_TAC =
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; s2n_rg_edi_kept_gcc13_O2; ALL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_RGF_KEEP0 THEN
         CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC] THEN NO_TAC;
         MATCH_MP_TAC S2N_RGF_KEEP THEN
         CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC] THEN NO_TAC];;

let S2N_RG_EDI_FIELD_TAC k =
  let ftm = subst [mk_small_numeral k,`kk:num`]
    `read (memory :> bytes32 (word_add conn (word kk))) s1` in
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = ftm
    then MP_TAC(MATCH_MP S2N_RGF_FIELD32
           (CONJ (EQT_ELIM(NUM_REDUCE_CONV
             (mk_binary "<=" (mk_binary "+" (mk_small_numeral k,`4`),`4280`))))
                 th))
    else NO_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  NO_TAC;;

let S2N_RG_EDI_SM_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    is_conj(rand(concl th)))) THEN ASM_REWRITE_TAC[] THEN NO_TAC;;

let S2N_RG_EDI_OK_TAC =
  DISJ1_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV;
    EXISTS_TAC `read (memory :> bytes(conn,4280)) s1` THEN REWRITE_TAC[] THEN
    REWRITE_TAC[s2n_rg_edi_rel_gcc13_O2; s2n_rg_edi_ok_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_RG_EDI_SM_TAC; S2N_RG_EDI_KEEPS_TAC;
           S2N_RG_EDI_FIELD_TAC 2028; S2N_RG_EDI_FIELD_TAC 2060;
           S2N_RG_EDI_FIELD_TAC 4120]];;

let S2N_RG_EDI_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_early_data_indiction_recv";
                         "plt_tls_get_addr"];;

let S2N_RG_PIECE_TAC (p,l) =
  MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; mk_small_numeral p;
                 mk_small_numeral l; `s0:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC;;

let S2N_RG_EDI_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `conn:int64`; `cc:num`; `d:byte list`; `mn:int32`; `actual:byte`;
    `mode:int32`; `cv:byte`; `sv:byte`; `cflags:byte`; `config:int64`;
    `fflags:byte`; `htype:int32`; `sm:int32`; `cur:int32`] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[s2n_extension_recv_recv_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC;;

let S2N_RG_EDI_INSTANCE_TAC =
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `mn:int32`; `actual:byte`;
    `mode:int32`; `cv:byte`; `sv:byte`; `cflags:byte`; `config:int64`;
    `fflags:byte`; `htype:int32`; `sm:int32`; `cur:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(config:int64 = word 0)` &&
      can (find_term ((=) `contained:int64#num->int64#num->bool`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `xa:int64,xl:num` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];
    ALL_TAC];;

let S2N_RG_EDI_CALL_TAC =
  DISCH_THEN(fun xth ->
    ENSURES_INIT_TAC "s0" THEN S2N_ERGA_SNAP0_TAC THEN S2N_RG_FIELDS_TAC THEN
    SUBGOAL_THEN
     `~(config:int64 = word 0) ==> read (memory :> bytes8 config) s0 =
      (fflags:byte)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(config:int64 = word 0)` &&
        can (find_term ((=) `contained:int64#num->int64#num->bool`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `s0:armstate` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY S2N_RG_PIECE_TAC
     [(0,2028); (2032,28); (2064,2056); (4124,156)] THEN
    MP_TAC xth THEN ARM_BIGSTEP_TAC S2N_RG_EDI_EXEC "s1") THEN
  S2N_ERGA_FINAL_TAC `s1:armstate` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[];
    EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]];;

let S2N_RG_EDI_POST_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
    can (find_term ((=) `s1:armstate`)) (concl th))) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC THEN S2N_RG_EDI_ERR_TAC;
    COND_CASES_TAC THENL
     [STRIP_TAC THEN S2N_RG_EDI_ERR_TAC;
      COND_CASES_TAC THENL
       [ALL_TAC; STRIP_TAC THEN S2N_RG_EDI_ERR_TAC] THEN
      COND_CASES_TAC THEN STRIP_TAC THEN S2N_RG_EDI_OK_TAC]];;

let S2N_RG_EDI = prove
 (S2N_RG_EDI_STMT,
  S2N_RG_EDI_SETUP_TAC THEN S2N_RG_EDI_INSTANCE_TAC THEN
  S2N_RG_EDI_CALL_TAC THEN S2N_RG_EDI_POST_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sublists, byte lists in memory and the 16-bit length at the read cursor.  *)
(* ------------------------------------------------------------------------- *)

let S2N_RGP_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_RGP_SPLIT3 = prove
 (`!(l:A list) k m.
     k + m <= LENGTH l
     ==> l = APPEND (SUB_LIST(0,k) l)
                    (APPEND (SUB_LIST(k,m) l)
                            (SUB_LIST(k + m,LENGTH l - (k + m)) l))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUB_LIST_LENGTH] THEN
  SUBGOAL_THEN `LENGTH(l:A list) = k + (m + (LENGTH l - (k + m)))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES]);;

let S2N_RGP_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_RGP_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_RGP_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_RGP_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_RGP_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l1 = SUB_LIST(0,k) (l:byte list)` THEN
  ABBREV_TAC `l2 = SUB_LIST(k,m) (l:byte list)` THEN
  ABBREV_TAC `l3 = SUB_LIST(k + m,n - (k + m)) (l:byte list)` THEN
  SUBGOAL_THEN
   `LENGTH(l1:byte list) = k /\ LENGTH(l2:byte list) = m /\
    LENGTH(l3:byte list) = n - (k + m)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "l2"; "l3"] THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (a,n)) s = (l:byte list)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `n = LENGTH(l1:byte list) + LENGTH(APPEND l2 (l3:byte list))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_RGP_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_RGP_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_RGP_BYTEREVERSE = prove
 (`!(x:byte) (y:byte).
     val(word_bytereverse(word(val x + 256 * val y):int16)) =
     256 * val x + val y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word(val(x:byte) + 256 * val(y:byte)):int16 =
                word_join (y:byte) (x:byte)` SUBST1_TAC THENL
   [REWRITE_TAC[word_join; DIMINDEX_8] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_bytereverse(word_join (y:byte) (x:byte):int16) =
                word_join x y` SUBST1_TAC THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_8; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RGP_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_RGP_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RGP_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_RGP_BYTELIST_SUB th) THEN
    ASSUME_TAC(MATCH_MP S2N_RGP_BYTELIST_LENGTH (CONJUNCT1 th))
    THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_RGP_LENGTH_EQ_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_RGP_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES;
              S2N_RGP_BYTEREVERSE] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_pq_kem_recv: the connection's client_pq_kem_extension (12      *)
(* bytes at 1008, a blob: the data pointer at 1008, the 32-bit size at 1016) *)
(* gets the size n of the 16-bit length (big-endian) at the read cursor and, *)
(* as its data, a pointer into the data of the stuffer, if there are two     *)
(* bytes and n is even and no more than the bytes that follow; otherwise the *)
(* extension is ignored (the theorem of the function says nothing of the     *)
(* blob then), and the error S2N_ERR_STUFFER_OUT_OF_DATA is reported for     *)
(* fewer than two bytes. The pointer, which depends on the address of the    *)
(* data of the stuffer, is not part of the relation: the bytes of the        *)
(* connection are those of cc, but for the blob, and the size field is n     *)
(* when the data are accepted.                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_rg_pqk_rel_gcc13_O2 = new_definition
 `s2n_rg_pqk_rel_gcc13_O2 (d:byte list) (cc:num) (c':num) <=>
    s2n_erg_keeps_gcc13_O2 [(0,1008); (1020,3260)] cc c' /\
    (~(LENGTH d - 2 < tls_num(SUB_LIST(0,2) d) \/
       ODD(tls_num(SUB_LIST(0,2) d)))
     ==> s2n_elp_bytes_gcc13_O2 c' 1016 4 = tls_num(SUB_LIST(0,2) d))`;;

let S2N_RG_PQK_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc d.
     allocator_model regions align heap_repr live alloc free
     ==> s2n_extension_recv_recv_gcontract_gcc13_O2
          (word(pc + s2n_client_pq_kem_recv)) 65536 pc tga mmf msf tlsb ea el
          ev xa xl xv dv ka kl ko regions heap_repr live conn cc d
          (\m c' m'. m' = m /\ ~(LENGTH d < 2) /\
             s2n_rg_pqk_rel_gcc13_O2 d cc c')
          (\m e m'. m' = m /\ LENGTH d < 2 /\
             e = S2N_ERR_STUFFER_OUT_OF_DATA)`;;

let S2N_RG_PQK_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_pq_kem_recv"; "plt_tls_get_addr"];;

let S2N_RG_PQK_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `conn:int64`; `cc:num`; `d:byte list`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC;;

let S2N_RG_PQK_GHOST_TAC =
  GHOST_INTRO_TAC `w:int16`
   `read (memory :> bytes16(word_add bdata (word(val(rc:int32)))))`;;

let S2N_RG_PQK_INSTANCE_TAC =
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `fl:byte`;
    `w:int16`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [NONOVERLAPPING_TAC THEN NO_TAC; ASM_ARITH_TAC];
    ALL_TAC];;

let S2N_RG_PQK_CALL_TAC =
  DISCH_THEN(fun xth ->
    ENSURES_INIT_TAC "s0" THEN S2N_ERGA_SNAP0_TAC THEN
    MAP_EVERY S2N_RG_PIECE_TAC [(0,1008); (1020,3260)] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_RGP_BYTELIST_LENGTH o
      check (fun th -> is_eq(concl th) && rand(concl th) = `d:byte list`)) THEN
    SUBGOAL_THEN
     `2 <= LENGTH(d:byte list)
      ==> val(word_bytereverse(w:int16)) = tls_num(SUB_LIST(0,2) d)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
        `val(wc:int32) - val(rc:int32)`; `d:byte list`; `0`; `s0:armstate`]
        S2N_RGP_BYTES16) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC xth THEN ARM_BIGSTEP_TAC S2N_RG_PQK_EXEC "s1") THEN
  S2N_ERGA_FINAL_TAC `s1:armstate` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[];
    EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]];;

let S2N_RG_PQK_EDI_PIECE_TAC = ALL_TAC;;

let S2N_RG_PQK_ERR_TAC =
  W(fun (asl,w) ->
    let eth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),l),_) ->
          l = `read (memory :> bytes32 (word_add tlsb (word 32))) s1`
      | _ -> false) asl) in
    let code = rand(rand(concl eth)) in
    DISJ2_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC WORD_REDUCE_CONV;
      EXISTS_TAC code THEN CONJ_TAC THENL
       [ACCEPT_TAC eth;
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* the fields of the bytes after the call                                    *)

let S2N_RG_PQK_KEEPS_TAC =
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_RGF_KEEP0 THEN
         CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC] THEN NO_TAC;
         MATCH_MP_TAC S2N_RGF_KEEP THEN
         CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC] THEN NO_TAC];;

let S2N_RG_PQK_OK_TAC =
  DISJ1_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV;
    EXISTS_TAC `read (memory :> bytes(conn,4280)) s1` THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[s2n_rg_pqk_rel_gcc13_O2] THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_erg_keeps_gcc13_O2; ALL] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_RGF_KEEP0 THEN
        CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC S2N_RGF_KEEP THEN
        CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC]];;

let S2N_RGP_ZX16 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_RG_PQK_REL_TAC lasttac =
  DISJ1_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV;
    EXISTS_TAC `read (memory :> bytes(conn,4280)) s1` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[s2n_rg_pqk_rel_gcc13_O2] THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_erg_keeps_gcc13_O2; ALL] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_RGF_KEEP0 THEN
        CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC S2N_RGF_KEEP THEN
        CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
      lasttac]];;

let S2N_RG_PQK_BW_TAC =
  SUBGOAL_THEN `LENGTH(d:byte list) - 2 = val(wc:int32) - (val(rc:int32) + 2)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_bytereverse(w:int16)) = tls_num(SUB_LIST(0,2) d)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `2 <= LENGTH(d:byte list)`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_RG_PQK_IGN_TAC =
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
    can (find_term ((=) `word_bytereverse:int16->int16`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    is_disj(rand(concl th)) &&
    can (find_term ((=) `ODD:num->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;;

let S2N_RG_PQK_SET_TAC =
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) =
    `read (memory :> bytes32 (word_add conn (word 1016))) s1`
    then MP_TAC(MATCH_MP S2N_RGF_FIELD32
           (CONJ (EQT_ELIM(NUM_REDUCE_CONV `1016 + 4 <= 4280`)) th))
    else NO_TAC) THEN
  REWRITE_TAC[S2N_RGP_ZX16] THEN ASM_REWRITE_TAC[];;

let S2N_RG_PQK_POST_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
    can (find_term ((=) `s1:armstate`)) (concl th))) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC THEN S2N_RG_PQK_ERR_TAC;
    S2N_RG_PQK_BW_TAC THEN
    COND_CASES_TAC THENL
     [STRIP_TAC THEN S2N_RG_PQK_REL_TAC S2N_RG_PQK_IGN_TAC;
      STRIP_TAC THEN S2N_RG_PQK_REL_TAC S2N_RG_PQK_SET_TAC]];;

let S2N_RG_PQK = prove
 (S2N_RG_PQK_STMT,
  S2N_RG_PQK_SETUP_TAC THEN S2N_RG_PQK_GHOST_TAC THEN
  S2N_RG_PQK_INSTANCE_TAC THEN S2N_RG_PQK_CALL_TAC THEN
  S2N_RG_PQK_POST_TAC);;
