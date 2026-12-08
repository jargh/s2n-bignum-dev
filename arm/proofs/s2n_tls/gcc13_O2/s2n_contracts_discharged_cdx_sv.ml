(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The recv callback s2n_client_supported_versions_recv (supported_versions) *)
(* for the narrow contract with a second region                              *)
(* (s2n_cdx_recv_contract_gcc13_O2 of s2n_cdx_lift_spec.ml): the lemma       *)
(* S2N_CD5_CLIENT_SUPPORTED_VERSIONS_RECV of s2n_contracts_discharged_5.ml,  *)
(* restated (its proof is that proof, with the prefix S2N_CDX5_ for the      *)
(* helpers).                                                                 *)
(*                                                                           *)
(* The region is the 1697 bytes from the client protocol version (161) to    *)
(* reader_alert_out (1857). For a protocol version                           *)
(* (s2n_connection_get_protocol_version) at most TLS 1.2 the extension is    *)
(* ignored: success, the region unchanged. Otherwise the error               *)
(* s2n_cdx5_sv_error_gcc13_O2 of the spec (no configuration, no security     *)
(* policy, no data, data not decoded, no known version, no version           *)
(* supported) leaves the client and actual versions 0 and the alert          *)
(* protocol_version queued (s2n_cdx5_sv_reset_gcc13_O2), and else the two    *)
(* versions chosen are stored, with the error PROTOCOL_VERSION_UNSUPPORTED   *)
(* in a second ClientHello unless both are TLS 1.3. The configuration (in    *)
(* the image, the data segment or the second region: s2n_cdx_env_gcc13_O2)   *)
(* and the security policy (likewise) are read from the states that fix      *)
(* their contents (s2n_cdx_state_gcc13_O2), and so are the GOT slot and the  *)
(* byte of s2n_unknown_protocol_version, which are in the data segment.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_helpers5.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_versions_recv_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_supported_versions_recv"; "s2n_connection__config";
   "s2n_connection__client_protocol_version";
   "s2n_connection__reader_alert_out"; "got_s2n_unknown_protocol_version";
   "data_s2n_unknown_protocol_version"; "libs2n_data"; "libs2n_data_size";
   "s2n_config_size"; "s2n_security_policy_size"];;

let s2n_cdx5_sv_lo_gcc13_O2 = new_definition
 `s2n_cdx5_sv_lo_gcc13_O2 (cflags:byte) (fflags:byte) (pmin:byte) =
    if bit 2 cflags \/ bit 1 fflags then MAX (val pmin) 34 else val pmin`;;

let s2n_cdx5_sv_vs_gcc13_O2 = new_definition
 `s2n_cdx5_sv_vs_gcc13_O2 d =
    s2n_cdx5_the_gcc13_O2(tls_decode s2n_get_supported_versions_gcc13_O2 d)`;;

let s2n_cdx5_sv_error_gcc13_O2 = new_definition
 `s2n_cdx5_sv_error_gcc13_O2 (pv:byte) (config:int64) (override:int64)
     (cpolicy:int64) (lo:num) (sv:byte) (htype:int32) (mnum:int32)
     (d:byte list) =
    if val pv <= 33 then NONE
    else if config = word 0 then SOME S2N_ERR_NULL
    else if override = word 0 /\ cpolicy = word 0
    then SOME S2N_ERR_INVALID_SECURITY_POLICY
    else if d = [] then SOME S2N_ERR_STUFFER_OUT_OF_DATA
    else if tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE
    then SOME S2N_ERR_BAD_MESSAGE
    else if s2n_client_version_gcc13_O2 (s2n_cdx5_sv_vs_gcc13_O2 d) = 0
    then SOME S2N_ERR_UNKNOWN_PROTOCOL_VERSION
    else if s2n_selected_version_gcc13_O2 lo (val sv)
             (s2n_cdx5_sv_vs_gcc13_O2 d) = 0
    then SOME S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED
    else if bit 4 htype /\ &0 < ival mnum /\
            ~(s2n_client_version_gcc13_O2 (s2n_cdx5_sv_vs_gcc13_O2 d) = 34 /\
              s2n_selected_version_gcc13_O2 lo (val sv)
               (s2n_cdx5_sv_vs_gcc13_O2 d) = 34)
    then SOME S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED
    else NONE`;;

let s2n_cdx5_sv_reset_gcc13_O2 = new_definition
 `s2n_cdx5_sv_reset_gcc13_O2 (alert:byte) (cw:num) =
    s2n_elp_put_gcc13_O2
     (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 cw 0 1 (val(word 0:byte)))
       2 1 (val(word 0:byte)))
     1696 1 (val(if alert = word 0 then word 70 else alert))`;;

let s2n_cdx5_sv_region_gcc13_O2 = new_definition
 `s2n_cdx5_sv_region_gcc13_O2 (pv:byte) (config:int64) (override:int64)
     (cpolicy:int64) (lo:num) (sv:byte) (alert:byte) (d:byte list) cw =
    if val pv <= 33 then cw
    else if config = word 0 \/ override = word 0 /\ cpolicy = word 0 \/
            d = [] \/
            tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE \/
            s2n_client_version_gcc13_O2 (s2n_cdx5_sv_vs_gcc13_O2 d) = 0 \/
            s2n_selected_version_gcc13_O2 lo (val sv)
             (s2n_cdx5_sv_vs_gcc13_O2 d) = 0
    then s2n_cdx5_sv_reset_gcc13_O2 alert cw
    else s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 cw 0 1
            (val(word(s2n_client_version_gcc13_O2
                       (s2n_cdx5_sv_vs_gcc13_O2 d)):byte)))
          2 1
          (val(word(s2n_selected_version_gcc13_O2 lo (val sv)
                     (s2n_cdx5_sv_vs_gcc13_O2 d)):byte))`;;

let S2N_CDX5_SV_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_supported_versions_recv"];;

let S2N_CDX5_SV_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc cw d actual mode cv sv
   htype mnum alert config override cflags cpolicy fflags pmin.
     word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)) =
     actual:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__mode)) = mode:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__client_protocol_version)) =
     cv:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)) =
     sv:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__handshake_type)) =
     htype:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__message_number)) =
     mnum:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__reader_alert_out)) =
     alert:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__security_policy_override)) =
     override:int64 /\
     word cc = cflags:byte /\
     (~(config = word 0)
      ==> s2n_cdx_env_gcc13_O2 pc xa xl (config,s2n_config_size) /\
          (~(override = word 0 /\ cpolicy = word 0)
           ==> s2n_cdx_env_gcc13_O2 pc xa xl
                ((if override = word 0 then cpolicy else override),
                 s2n_security_policy_size))) /\
     (!s. s2n_cdx_state_gcc13_O2 pc xa xl xv dv s
          ==> read (memory :> bytes64
                     (word(pc + got_s2n_unknown_protocol_version))) s =
              word(pc + data_s2n_unknown_protocol_version) /\
              read (memory :> bytes8
                     (word(pc + data_s2n_unknown_protocol_version))) s =
              word 0 /\
              (~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__security_policy))) s =
                   cpolicy /\
                   read (memory :> bytes8 config) s = fflags /\
                   (~(override = word 0 /\ cpolicy = word 0)
                    ==> read (memory :> bytes8
                               (if override = word 0 then cpolicy
                                else override)) s = pmin)))
     ==> s2n_cdx_recv_contract_gcc13_O2
          (word(pc + s2n_client_supported_versions_recv)) 512 pc
          tga mmf msf tlsb ea el ev xa xl xv dv conn cc
          (word_add conn (word s2n_connection__client_protocol_version)) 1697
          cw d
          (s2n_cdx5_sv_error_gcc13_O2
            (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
            config override cpolicy
            (s2n_cdx5_sv_lo_gcc13_O2 cflags fflags pmin)
            sv htype mnum d = NONE)
          (s2n_cdx5_sv_region_gcc13_O2
            (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
            config override cpolicy
            (s2n_cdx5_sv_lo_gcc13_O2 cflags fflags pmin)
            sv alert d cw)
          (s2n_cdx5_the_gcc13_O2(s2n_cdx5_sv_error_gcc13_O2
                (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
                config override cpolicy
                (s2n_cdx5_sv_lo_gcc13_O2 cflags fflags pmin) sv htype mnum
                d))`;;

let S2N_CDX5_SV_REGION_TAC =
  S2N_CDX5_ASSEMBLE_TAC [1;1;1;1693;1]
   (S2N_CDX5_BOUND_TAC[s2n_cdx5_sv_reset_gcc13_O2])
   (EXPAND_TAC "Y" THEN REWRITE_TAC[s2n_cdx5_sv_reset_gcc13_O2] THEN
    CONV_TAC(TOP_DEPTH_CONV S2N_CDX5_BYTES_PUT_CONV) THEN
    REWRITE_TAC[S2N_CDX5_VAL_MOD] THEN ASM_REWRITE_TAC[]);;

let S2N_CDX5_SV_LEAF_TAC =
  ENSURES_INIT_TAC "s0" THEN
  S2N_CDX_STATE_TAC "env" THEN
  S2N_CDX5_FIELDS_TAC
   [S2N_CDX5_READ_BYTES8, `s2n_connection__actual_protocol_version:num`;
    S2N_CDX5_READ_BYTES32, `s2n_connection__mode:num`;
    S2N_CDX5_READ_BYTES8, `s2n_connection__client_protocol_version:num`;
    S2N_CDX5_READ_BYTES8, `s2n_connection__server_protocol_version:num`;
    S2N_CDX5_READ_BYTES32, `s2n_connection__handshake__handshake_type:num`;
    S2N_CDX5_READ_BYTES32, `s2n_connection__handshake__message_number:num`;
    S2N_CDX5_READ_BYTES8, `s2n_connection__reader_alert_out:num`;
    S2N_CDX5_READ_BYTES64, `s2n_connection__config:num`;
    S2N_CDX5_READ_BYTES64, `s2n_connection__security_policy_override:num`;
    S2N_CDX5_READ_BYTES8, `0`] THEN
  S2N_CDX5_REGION_BOUND_TAC `cw:num` 1697 THEN
  S2N_CDX5_PIECES_TAC 161 1697 `cw:num`
   [0,1; 1,1; 2,1; 3,1693; 1696,1] THEN
  S2N_CDX5_SAME_TAC `cv:byte` THEN S2N_CDX5_SAME_TAC `actual:byte` THEN
  S2N_CDX5_SAME_TAC `alert:byte` THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `htype:int32`; `mnum:int32`; `alert:byte`;
    `config:int64`; `override:int64`; `cpolicy:int64`; `pmin:byte`;
    `cflags:byte`; `fflags:byte`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `d:byte list`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; option_INJ; option_DISTINCT;
                  FORALL_UNWIND_THM1;
                  s2n_client_supported_versions_failed_gcc13_O2] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CDX5_SV_EXEC "s1" THEN
  S2N_CDX5_WORDS_TO_BYTES_TAC `s1:armstate` THEN
  S2N_FINAL_TAC THEN S2N_CDX5_END_TAC S2N_CDX5_SV_REGION_TAC;;

let S2N_CDX_CLIENT_SUPPORTED_VERSIONS_RECV = prove
 (S2N_CDX5_SV_STMT,
  let split t = ASM_CASES_TAC t THEN
                ASM_REWRITE_TAC[option_DISTINCT; S2N_CDX5_THE] in
  let pv = `val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
            <= 33` in
  let leaf = S2N_CDX5_SV_LEAF_TAC in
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
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  S2N_CDX_DATA_FACTS_TAC
   `(word(pc + got_s2n_unknown_protocol_version):int64,8)` THEN
  S2N_CDX_DATA_FACTS_TAC
   `(word(pc + data_s2n_unknown_protocol_version):int64,1)` THEN
  REWRITE_TAC[s2n_cdx5_sv_error_gcc13_O2; s2n_cdx5_sv_region_gcc13_O2;
              s2n_cdx5_sv_lo_gcc13_O2] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [split pv THEN leaf; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(config:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CDX_ENV_FACTS_TAC `(config:int64,s2n_config_size)` THEN
  ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THENL [split pv THEN leaf; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)`))
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  S2N_CDX_ENV_FACTS_TAC `(policy:int64,s2n_security_policy_size)` THEN
  split pv THENL [leaf; ALL_TAC] THEN
  split `d:byte list = []` THENL [leaf; ALL_TAC] THEN
  split `tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE` THENL
   [leaf; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `vs:int16 list` o
    REWRITE_RULE[S2N_CDX5_SOME] o check (fun th -> concl th =
    `~(tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE)`)) THEN
  ASM_REWRITE_TAC[s2n_cdx5_sv_vs_gcc13_O2; S2N_CDX5_THE] THEN
  split `s2n_client_version_gcc13_O2 vs = 0` THENL [leaf; ALL_TAC] THEN
  split `s2n_selected_version_gcc13_O2
          (if bit 2 (cflags:byte) \/ bit 1 (fflags:byte)
           then MAX (val(pmin:byte)) 34 else val pmin)
          (val(sv:byte)) vs = 0` THENL [leaf; ALL_TAC] THEN
  split `bit 4 (htype:int32) /\ &0 < ival(mnum:int32) /\
         ~(s2n_client_version_gcc13_O2 vs = 34 /\
           s2n_selected_version_gcc13_O2
            (if bit 2 (cflags:byte) \/ bit 1 (fflags:byte)
             then MAX (val(pmin:byte)) 34 else val pmin)
            (val(sv:byte)) vs = 34)` THEN
  leaf);;
