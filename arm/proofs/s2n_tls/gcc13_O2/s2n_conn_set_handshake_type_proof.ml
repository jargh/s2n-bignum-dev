(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_conn_set_handshake_type_spec.ml (TLS 1.3),    *)
(* and the relation of the handshake types that the function produces to the *)
(* TLS 1.3 tables (tls13_tables_rfc.ml).                                     *)
(*                                                                           *)
(* The proof splits on the conditions of the conditional frame (a NULL conn  *)
(* or secure, the TLS 1.2 state machine, a NULL configuration). On the paths *)
(* past the state machine, ENSURES_SEQUENCE_TAC cuts the code at the joins   *)
(* before the call of s2n_connection_get_client_auth_type (join13) and       *)
(* before that of s2n_is_middlebox_compat_enabled (join15), with the         *)
(* intermediate assertion S2N_CSHT_MID for the handshake type at each point  *)
(* (S2N_CSHT_H3, S2N_CSHT_H5): the first part splits on the chosen PSK and   *)
(* the state of early data, the second on the mode, the type of client       *)
(* authentication and (after s2n_handshake_type_check_flag) the PSK again,   *)
(* and the third on QUIC, so that the 40 successful paths of the TLS 1.3     *)
(* code are simulated as 4 + 7 + 2 pieces. Each part is simulated by         *)
(* S2N_CSHT_RUN_TAC (S2N_RUN_TAC of common.ml, which also stops at given     *)
(* offsets) with the calls of the callees.                                   *)
(*                                                                           *)
(* The relation to the tables (about the definition, not the code):          *)
(*                                                                           *)
(*  - S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_FLAGS_GCC13_O2: the bits of the new  *)
(*    type: NEGOTIATED always, FULL_HANDSHAKE if no PSK is chosen,           *)
(*    CLIENT_AUTH if moreover the client authentication is asked for as in   *)
(*    the spec, NO_CLIENT_CERT never, HELLO_RETRY_REQUEST and                *)
(*    EARLY_CLIENT_CCS if the old type has them, MIDDLEBOX_COMPAT if the old *)
(*    type has it or QUIC is not enabled, WITH_EARLY_DATA if the early data  *)
(*    are accepted, and no other bit;                                        *)
(*  - S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_COMPLETE_GCC13_O2: the row of the    *)
(*    new type in tls13_handshakes is complete (has APPLICATION_DATA, by     *)
(*    TLS13_RFC_COMPLETE_GCC13_O2) exactly if (a) accepted early data come   *)
(*    with a chosen PSK and an old type without HELLO_RETRY_REQUEST, and (b) *)
(*    an old type with EARLY_CLIENT_CCS has MIDDLEBOX_COMPAT or QUIC is not  *)
(*    enabled. This function does not exclude the other combinations         *)
(*    (WITH_EARLY_DATA with FULL_HANDSHAKE or with HELLO_RETRY_REQUEST, and  *)
(*    EARLY_CLIENT_CCS without MIDDLEBOX_COMPAT), whose rows have no         *)
(*    APPLICATION_DATA: (a) and (b) are invariants that the rest of the      *)
(*    library must keep (in the image, the only setter of EARLY_CLIENT_CCS,  *)
(*    s2n_setup_middlebox_compat_for_early_data, adds MIDDLEBOX_COMPAT       *)
(*    first; not proved here);                                               *)
(*  - S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_RFC_GCC13_O2 and                     *)
(*    S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_RECORDS_GCC13_O2: under (a) and (b), *)
(*    the events of the row form a server handshake of RFC 8446, Appendix    *)
(*    A.2 (tls_server_handshake, by TLS13_RFC_GCC13_O2), and its records     *)
(*    with the change_cipher_spec records satisfy                            *)
(*    tls_server_handshake_records with compat = MIDDLEBOX_COMPAT of the new *)
(*    type (TLS13_RFC_RECORDS_GCC13_O2).                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_set_handshake_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables_rfc.ml";;

let S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_conn_set_handshake_type"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the protocol version 34, pointers into a range without the        *)
(* address 0, the FULL_HANDSHAKE bit of the intermediate type, small word    *)
(* facts, and the definition of the type with its mask as a numeral.         *)
(* ------------------------------------------------------------------------- *)

let S2N_CSHT_VERSION = prove
 (`(!mode cv sv. s2n_connection_protocol_version_gcc13_O2 (word 34) mode cv sv
                 = word 34) /\
   val(word 34:byte) = 34 /\ (34 <= 33 <=> F) /\ (33 < 34 <=> T)`,
  REWRITE_TAC[s2n_connection_protocol_version_gcc13_O2] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CSHT_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CSHT_BIT1 = prove
 (`!(h:int32) p q.
     word_and (word 2)
      (word_or (word_and h (word 176))
        (word(1 + (if p then 2 else 0) + (if q then 64 else 0)))) =
     (if p then word 2 else word 0)`,
  REPEAT GEN_TAC THEN MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_BLAST);;

let S2N_CSHT_BITS = prove
 (`~(word 2:int32 = word 0) /\
   bit 0 (word_zx (word 1:int64):int32) /\
   ~bit 0 (word_zx (word 0:int64):int32)`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_CSHT_DEF =
  REWRITE_RULE[ARITH_RULE `16 + 32 + 128 = 176`]
    s2n_conn_tls13_handshake_type_gcc13_O2;;

(* ------------------------------------------------------------------------- *)
(* The statements of the callees for the arguments of this code: the         *)
(* version 34 for s2n_conn_choose_state_machine and                          *)
(* s2n_is_middlebox_compat_enabled, and the flag MIDDLEBOX_COMPAT (32), the  *)
(* version 34 and the TLS 1.3 state machine for                              *)
(* s2n_handshake_type_set_tls13_flag.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_CSHT_CHOOSE =
  let th = SPECL [`conn:int64`; `word 34:byte`]
    S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ne = prove(`~(word 34:byte = word 0)`, CONV_TAC WORD_REDUCE_CONV) in
  GENL [`conn:int64`; `sm:int32`; `pc:num`; `returnaddress:int64`;
        `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`]
   (REWRITE_RULE[ne] (SPEC_ALL th));;

let S2N_CSHT_SET_TLS13_FLAG =
  let th = SPECL [`conn:int64`; `word 32:int32`; `word 34:byte`]
    S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ne = prove(`~(word 2:int32 = word 1)`, CONV_TAC WORD_REDUCE_CONV) in
  GENL [`conn:int64`; `mode:int32`; `cv:byte`; `sv:byte`; `htype:int32`;
        `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[S2N_CSHT_VERSION; ne]
     (INST [`word 2:int32`,`sm:int32`] (SPEC_ALL th)));;

let S2N_CSHT_MIDDLEBOX =
  let th = SPECL [`conn:int64`; `word 34:byte`]
    S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`conn:int64`; `mode:int32`; `cv:byte`; `sv:byte`; `cflags:byte`;
        `config:int64`; `fflags:byte`; `pc:num`; `returnaddress:int64`;
        `stackpointer:int64`]
   (REWRITE_RULE[S2N_CSHT_VERSION] (SPEC_ALL th));;

(* ------------------------------------------------------------------------- *)
(* S2N_CSHT_RUN_TAC (execth,subs,stops): S2N_RUN_TAC of common.ml, which     *)
(* also stops when the PC is pc + n for an offset n in stops (the end of a   *)
(* part of the proof).                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CSHT_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_CSHT_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_CSHT_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_CSHT_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_CSHT_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_CSHT_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* The value of the component c in the state before the step k.             *)

let S2N_CSHT_VALUE asl c k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)));;

(* read W1 s = word n from read X1 s = word n, in the state before step k,  *)
(* and the byte 34 in W1 for s2n_conn_choose_state_machine.                 *)

let S2N_CSHT_W1_TAC k =
  W(fun (asl,w) ->
    let x1 = S2N_CSHT_VALUE asl `read X1:armstate->int64` k in
    let n = dest_small_numeral(rand x1) in
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (mk_eq(mk_comb(`read W1:armstate->int32`,s),
                        mk_comb(`word:num->int32`,mk_small_numeral n)))
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_CSHT_W1_BYTE_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`]
    `read (W1 :> bottom_16 :> bottom_8) s = word 34`) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

(* The calls, by the entry addresses of the callees, for S2N_CSHT_RUN_TAC.  *)
(* The flag of s2n_handshake_type_set_flag and _check_flag is read from X1  *)
(* and the handshake type from the state.                                   *)

let S2N_CSHT_SUBS ex =
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and csm = sim S2N_CSHT_CHOOSE
  and sf = sim S2N_HANDSHAKE_TYPE_SET_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and cf = sim S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gcat =
    sim S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and mb = sim S2N_CSHT_MIDDLEBOX
  and stf = sim S2N_CSHT_SET_TLS13_FLAG in
  let hread = `read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__handshake_type)))` in
  let x1read = `read X1:armstate->int64` in
  let flag asl k =
    let n = dest_small_numeral(rand(S2N_CSHT_VALUE asl x1read k)) in
    mk_comb(`word:num->int32`,mk_small_numeral n) in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_conn_choose_state_machine",
   (fun k -> S2N_CSHT_W1_BYTE_TAC k THEN
             csm [`conn:int64`; `sm:int32`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
   layout "s2n_handshake_type_set_flag",
   (fun k -> W(fun (asl,w) ->
      let hv = S2N_CSHT_VALUE asl hread k in
      S2N_CSHT_W1_TAC k THEN
      sf [`conn:int64`; flag asl k; hv; `pc:num`; `read X30 s`;
          `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
          `ev:num`] k));
   layout "s2n_handshake_type_check_flag",
   (fun k -> W(fun (asl,w) ->
      let hv = S2N_CSHT_VALUE asl hread k in
      S2N_CSHT_W1_TAC k THEN
      cf [`conn:int64`; flag asl k; hv; `pc:num`; `read X30 s`] k));
   layout "s2n_connection_get_client_auth_type",
   (fun k -> gcat [`conn:int64`; `read X1 s`; `cfg:int64`; `cov:byte`;
                   `ctype:int32`; `mode:int32`; `fov:byte`; `ftype:int32`;
                   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
   layout "s2n_is_middlebox_compat_enabled",
   (fun k -> mb [`conn:int64`; `mode:int32`; `cv:byte`; `sv:byte`;
                 `cflags:byte`; `cfg:int64`; `fflags:byte`; `pc:num`;
                 `read X30 s`; `read SP s`] k);
   layout "s2n_handshake_type_set_tls13_flag",
   (fun k -> W(fun (asl,w) ->
      let hv = S2N_CSHT_VALUE asl hread k in
      S2N_CSHT_W1_TAC k THEN
      stf [`conn:int64`; `mode:int32`; `cv:byte`; `sv:byte`; hv;
           `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
           `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k))];;

(* ~(val x = 0) after a case split on x = word 0, for the CBZ tests.        *)

let S2N_CSHT_NZ_TAC x =
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,x),`0`))) ASSUME_TAC
  THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

(* The equation of the handshake type at the end of a path: the ORs of the  *)
(* flags into one numeral, after a split on the conditions left.            *)

let S2N_CSHT_HTYPE_TAC =
  REWRITE_TAC[WORD_ZX_ZX_32_64; GSYM WORD_OR_ASSOC] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  REWRITE_TAC[];;

let S2N_CSHT_HEND_TAC =
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN S2N_CSHT_HTYPE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The intermediate assertion at join13 and join15 (the frame of 112 bytes   *)
(* is at stackpointer + 48 after WORD_FORALL_OFFSET_TAC 160), with the       *)
(* handshake type h, and the facts about the configuration if withcfg; and   *)
(* the handshake types at the two points.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CSHT_MID =
  let common = conjuncts
   `read SP s = word_add stackpointer (word 48) /\
    read X19 s = conn /\ read X20 s = word 0 /\
    read (memory :> bytes64(word_add stackpointer (word 48))) s =
    x29_init /\
    read (memory :> bytes64(word_add stackpointer (word 56))) s =
    returnaddress /\
    read (memory :> bytes64(word_add stackpointer (word 64))) s =
    x19_init /\
    read (memory :> bytes64(word_add stackpointer (word 72))) s =
    x20_init /\
    read (memory :> bytes64(word_add stackpointer (word 80))) s =
    x21_init /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__actual_protocol_version))) s = word 34 /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__mode))) s = mode /\
    read (memory :> bytes64(word_add conn
           (word s2n_connection__config))) s = cfg /\
    read (memory :> bytes8(word_add conn
     (word s2n_connection__client_cert_auth_type_overridden))) s = cov /\
    read (memory :> bytes32(word_add conn
     (word s2n_connection__client_cert_auth_type))) s = ctype /\
    read (memory :> bytes8 conn) s = cflags /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__handshake__handshake_type))) s = hv /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__handshake__state_machine))) s = word 2 /\
    read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
    read (memory :> bytes8
           (word(pc + data_s_s2n_stack_traces_enabled))) s = word 0 /\
    read (memory :> bytes(ea,el)) s = ev`
  and cfgfacts = conjuncts
   `read (memory :> bytes8(word_add cfg
     (word s2n_config__client_cert_auth_type_overridden))) s = fov /\
    read (memory :> bytes32(word_add cfg
     (word s2n_config__client_cert_auth_type))) s = ftype /\
    read (memory :> bytes8 cfg) s = fflags` in
  fun withcfg h ->
    mk_abs(`s:armstate`,
      subst [h,`hv:int32`]
       (list_mk_conj(if withcfg then common @ cfgfacts else common)));;

let S2N_CSHT_H3 =
 `word_or (word_and (htype:int32) (word 176))
   (word(1 + (if psk:int64 = word 0 then 2 else 0) +
         (if eds:int32 = word 3 then 64 else 0))):int32`;;

let S2N_CSHT_H5 =
 `word_or (word_and (htype:int32) (word 176))
   (word(1 + (if psk:int64 = word 0 then 2 else 0) +
         (if eds:int32 = word 3 then 64 else 0) +
         (if psk = word 0 /\
             (mode = word 1 /\
              s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode =
              word 1 \/
              mode = word 0 /\
              ~(s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode =
                word 0))
          then 4 else 0))):int32`;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_EXEC in
  let subs = S2N_CSHT_SUBS ex in
  let run stops = S2N_CSHT_RUN_TAC (ex,subs,stops) in
  let mid1 = layout "s2n_conn_set_handshake_type_join13"
  and mid2 = layout "s2n_conn_set_handshake_type_join15" in
  let branch ths =
    S2N_PC_TAC([WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0; VAL_WORD_0] @
               ths) in
  let go = run [mid2] THEN TRY(branch [] THEN run [mid2]) in
  let pres =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` in
  let start =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  (* An error before the state machine is chosen or by it *)
  let epath =
    STRIP_TAC THEN pres THEN start THEN run [] THEN S2N_FINAL_TAC in
  (* To join13: the PSK and the early data *)
  let part1 =
    start THEN run [mid1] THEN
    ASM_CASES_TAC `psk:int64 = word 0` THEN branch [] THEN run [mid1] THEN
    ASM_CASES_TAC `eds:int32 = word 3` THEN branch [] THEN run [mid1] THEN
    S2N_FINAL_TAC THEN S2N_CSHT_HTYPE_TAC in
  (* The slot of the type of client authentication is not NULL *)
  let slot =
    SUBGOAL_THEN `~(word_add stackpointer (word 112):int64 = word 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_CSHT_NONZERO THEN EXISTS_TAC `160` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] in
  (* From join13 with a NULL configuration: the error of the callee *)
  let cfgnull = slot THEN start THEN run [] THEN S2N_FINAL_TAC in
  (* From join13 to join15: CLIENT_AUTH *)
  let end2 = S2N_FINAL_TAC THEN S2N_CSHT_HEND_TAC in
  let checked =
    ASM_CASES_TAC `psk:int64 = word 0` THEN
    branch [S2N_CSHT_BIT1; S2N_CSHT_BITS] THEN go THEN end2 in
  let part2 =
    ABBREV_TAC `auth = s2n_client_auth_type_gcc13_O2 cov ctype fov ftype
                         mode` THEN
    slot THEN start THEN run [mid2] THEN
    ASM_CASES_TAC `mode:int32 = word 1` THEN branch [] THEN go THENL
     [ASM_CASES_TAC `auth:int32 = word 1` THEN branch [] THEN go THENL
       [checked; end2];
      ASM_CASES_TAC `mode:int32 = word 0` THEN branch [] THEN go THENL
       [ASM_CASES_TAC `auth:int32 = word 0` THEN branch [] THEN go THENL
         [end2; checked];
        end2]] in
  (* From join15 to the return: MIDDLEBOX_COMPAT *)
  let part3 =
    GHOST_INTRO_TAC `cv:byte`
      `read (memory :> bytes8 (word_add conn
              (word s2n_connection__client_protocol_version)))` THEN
    GHOST_INTRO_TAC `sv:byte`
      `read (memory :> bytes8 (word_add conn
              (word s2n_connection__server_protocol_version)))` THEN
    start THEN run [] THEN
    ASM_CASES_TAC `bit 2 (cflags:byte) \/ bit 1 (fflags:byte)` THEN
    branch [S2N_CSHT_BITS] THEN run [] THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_CSHT_DEF; ADD_CLAUSES] THEN S2N_CSHT_HEND_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `secure:int64`; `sm:int32`;
    `htype:int32`; `psk:int64`; `eds:int32`; `mode:int32`; `cfg:int64`;
    `cov:byte`; `ctype:int32`; `fov:byte`; `ftype:int32`; `cflags:byte`;
    `fflags:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 160 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [epath; S2N_CSHT_NZ_TAC `conn:int64`] THEN
  ASM_CASES_TAC `secure:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [epath; S2N_CSHT_NZ_TAC `secure:int64`] THEN
  ASM_CASES_TAC `sm:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [epath; ALL_TAC] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN pres THENL
   [ENSURES_SEQUENCE_TAC `pc + s2n_conn_set_handshake_type_join13`
     (S2N_CSHT_MID false S2N_CSHT_H3) THEN
    CONJ_TAC THENL [part1; cfgnull];
    ENSURES_SEQUENCE_TAC `pc + s2n_conn_set_handshake_type_join13`
     (S2N_CSHT_MID true S2N_CSHT_H3) THEN
    CONJ_TAC THENL
     [part1;
      ENSURES_SEQUENCE_TAC `pc + s2n_conn_set_handshake_type_join15`
       (S2N_CSHT_MID true S2N_CSHT_H5) THEN
      CONJ_TAC THENL [part2; part3]]]);;

(* ------------------------------------------------------------------------- *)
(* The handshake types for TLS 1.3 and the tables: the bits of the type      *)
(* (with the flags of the definition as booleans p, q, r and quic), the      *)
(* complete rows of TLS13_RFC_COMPLETE_GCC13_O2, and the server handshakes   *)
(* of TLS13_RFC_GCC13_O2 and TLS13_RFC_RECORDS_GCC13_O2.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CSHT_ODD_BIT = prove
 (`!w:int32.
     (ODD(val w DIV 1) <=> bit 0 w) /\ (ODD(val w DIV 2) <=> bit 1 w) /\
     (ODD(val w DIV 4) <=> bit 2 w) /\ (ODD(val w DIV 8) <=> bit 3 w) /\
     (ODD(val w DIV 16) <=> bit 4 w) /\ (ODD(val w DIV 32) <=> bit 5 w) /\
     (ODD(val w DIV 64) <=> bit 6 w) /\ (ODD(val w DIV 128) <=> bit 7 w)`,
  REWRITE_TAC[BIT_VAL] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CSHT_LOW = prove
 (`!(h:int32) n.
     n < 256 ==> val(word_or (word_and h (word 176)) (word n)) < 256`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; GSYM UPPER_BITS_ZERO] THEN
  REWRITE_TAC[BIT_WORD_OR_ALT; BIT_WORD_AND; BIT_WORD] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 EXP 8 <= 2 EXP i` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `176 DIV 2 EXP i = 0 /\ n DIV 2 EXP i = 0`
   (fun th -> REWRITE_TAC[th; ODD]) THEN
  CONJ_TAC THEN MATCH_MP_TAC DIV_LT THEN
  UNDISCH_TAC `2 EXP 8 <= 2 EXP i` THEN UNDISCH_TAC `n < 256` THEN
  ARITH_TAC);;

let S2N_CSHT_FLAGS_LEMMA = prove
 (`!(h:int32) p q r quic i.
     bit i (word_or (word_and h (word 176))
             (word(1 + (if p then 2 else 0) + (if q then 64 else 0) +
                   (if p /\ r then 4 else 0) + (if quic then 0 else 32)))) <=>
     i = 0 \/ i = 1 /\ p \/ i = 2 /\ p /\ r \/ i = 4 /\ bit 4 h \/
     i = 5 /\ (bit 5 h \/ ~quic) \/ i = 6 /\ q \/ i = 7 /\ bit 7 h`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `i < 8` THENL
   [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `i < 8 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/
                            i = 5 \/ i = 6 \/ i = 7`)) THEN
    MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`; `r:bool`; `quic:bool`] THEN
    REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[BIT_WORD_OR_ALT; BIT_WORD_AND; BIT_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `~(i = 0) /\ ~(i = 1) /\ ~(i = 2) /\ ~(i = 4) /\
                  ~(i = 5) /\ ~(i = 6) /\ ~(i = 7) /\ 8 <= i`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(MESON[UPPER_BITS_ZERO]
     `!(x:int32) i. 8 <= i /\ val x < 2 EXP 8 ==> ~bit i x`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 EXP 8 = 256`] THEN
    MATCH_MP_TAC S2N_CSHT_LOW THEN
    REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_CSHT_COMPLETE_LEMMA = prove
 (`!(h:int32) p q r quic.
     MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2
      (val(word_or (word_and h (word 176))
        (word(1 + (if p then 2 else 0) + (if q then 64 else 0) +
              (if p /\ r then 4 else 0) + (if quic then 0 else 32)))))) <=>
     (q ==> ~p /\ ~bit 4 h) /\ (bit 7 h ==> bit 5 h \/ ~quic)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS13_RFC_COMPLETE_GCC13_O2] THEN
  MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`; `r:bool`; `quic:bool`] THEN
  REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  SIMP_TAC[S2N_CSHT_LOW; ARITH; S2N_CSHT_ODD_BIT] THEN
  REWRITE_TAC[BIT_WORD_OR_ALT; BIT_WORD_AND; BIT_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CSHT_COMPAT_LEMMA = prove
 (`!(h:int32) p q r quic.
     ODD(val(word_or (word_and h (word 176))
              (word(1 + (if p then 2 else 0) + (if q then 64 else 0) +
                    (if p /\ r then 4 else 0) +
                    (if quic then 0 else 32)))) DIV 32) <=>
     bit 5 h \/ ~quic`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`; `r:bool`; `quic:bool`] THEN
  REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[S2N_CSHT_ODD_BIT; BIT_WORD_OR_ALT; BIT_WORD_AND; BIT_WORD;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The flags of the new type, by their bits: 0 NEGOTIATED, 1                *)
(* FULL_HANDSHAKE, 2 CLIENT_AUTH, 3 NO_CLIENT_CERT, 4 HELLO_RETRY_REQUEST, 5 *)
(* MIDDLEBOX_COMPAT, 6 WITH_EARLY_DATA and 7 EARLY_CLIENT_CCS.               *)

let S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_FLAGS_GCC13_O2 = prove
 (`!htype psk eds mode auth quic i.
     bit i (s2n_conn_tls13_handshake_type_gcc13_O2
              htype psk eds mode auth quic) <=>
     i = 0 \/
     i = 1 /\ psk = word 0 \/
     i = 2 /\ psk = word 0 /\
     (mode = word S2N_CLIENT /\ auth = word 1 \/
      mode = word S2N_SERVER /\ ~(auth = word 0)) \/
     i = 4 /\ bit 4 htype \/
     i = 5 /\ (bit 5 htype \/ ~quic) \/
     i = 6 /\ eds = word 3 \/
     i = 7 /\ bit 7 htype`,
  REWRITE_TAC[S2N_CSHT_DEF; S2N_CSHT_FLAGS_LEMMA]);;

(* The rows of the types that the function produces are complete exactly    *)
(* under the conditions (a) and (b) of the header.                          *)

let S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_COMPLETE_GCC13_O2 = prove
 (`!htype psk eds mode auth quic.
     MEM APPLICATION_DATA
      (tls13_handshake_row_gcc13_O2
        (val(s2n_conn_tls13_handshake_type_gcc13_O2
               htype psk eds mode auth quic))) <=>
     (eds = word 3 ==> ~(psk = word 0) /\ ~bit 4 htype) /\
     (bit 7 htype ==> bit 5 htype \/ ~quic)`,
  REWRITE_TAC[S2N_CSHT_DEF; S2N_CSHT_COMPLETE_LEMMA]);;

(* Their events then form a server handshake of RFC 8446, Appendix A.2,     *)
(* and the records satisfy tls_server_handshake_records with the            *)
(* middlebox compatibility of the type.                                     *)

let S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_RFC_GCC13_O2 = prove
 (`!htype psk eds mode auth quic m.
     (eds = word 3 ==> ~(psk = word 0) /\ ~bit 4 htype) /\
     (bit 7 htype ==> bit 5 htype \/ ~quic)
     ==> ?es. tls13_rfc_events_gcc13_O2
               (val(s2n_conn_tls13_handshake_type_gcc13_O2
                      htype psk eds mode auth quic)) m = SOME es /\
              tls_server_handshake es`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_COMPLETE_GCC13_O2] THEN
  REWRITE_TAC[TLS13_RFC_GCC13_O2]);;

let S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_RECORDS_GCC13_O2 = prove
 (`!htype psk eds mode auth quic m.
     (eds = word 3 ==> ~(psk = word 0) /\ ~bit 4 htype) /\
     (bit 7 htype ==> bit 5 htype \/ ~quic)
     ==> ?rs. tls13_rfc_records_gcc13_O2
               (val(s2n_conn_tls13_handshake_type_gcc13_O2
                      htype psk eds mode auth quic)) m = SOME rs /\
              tls_server_handshake_records (bit 5 htype \/ ~quic) rs`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_COMPLETE_GCC13_O2] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num` o MATCH_MP TLS13_RFC_RECORDS_GCC13_O2) THEN
  REWRITE_TAC[S2N_CSHT_DEF; S2N_CSHT_COMPAT_LEMMA]);;
