(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The recv callback s2n_client_supported_groups_recv (supported_groups) for *)
(* the narrow contract with a second region (s2n_cdx_recv_contract_gcc13_O2  *)
(* of s2n_cdx_lift_spec.ml): the lemma S2N_CD5_CLIENT_SUPPORTED_GROUPS_RECV  *)
(* of s2n_contracts_discharged_5.ml, restated (its proof is that proof, with *)
(* the prefix S2N_CDX5_ for the helpers).                                    *)
(*                                                                           *)
(* The region is the 304 bytes of kex_params from the chosen curve (600) to  *)
(* the end of the hybrid groups recorded (904). A malformed vector is        *)
(* ignored (success, the region unchanged); no configuration or ECC          *)
(* preferences give S2N_ERR_NULL and no security policy                      *)
(* S2N_ERR_INVALID_ECC_PREFERENCES (the region unchanged); otherwise the     *)
(* curves and hybrid groups recorded and the choice of                       *)
(* s2n_client_supported_groups_recv_spec.ml (s2n_cdx5_sg_new_gcc13_O2). The  *)
(* configuration, the policy, its ECC and KEM preferences, their arrays, the *)
(* curves, the hybrid groups and their KEMs, with the conditions of the spec *)
(* on them, are in the image, the data segment or the second region          *)
(* (s2n_cdx_env_gcc13_O2: the static policies of the library are in the      *)
(* image and in its data segment) and are read from the states that fix      *)
(* their contents (s2n_cdx_state_gcc13_O2); so is the GOT slot of the curve  *)
(* x25519, which is in the data segment.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_helpers5.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_groups_recv_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_supported_groups_recv"; "s2n_connection__config";
   "s2n_sg_curve"; "s2n_sg_curves"; "s2n_sg_kem_groups";
   "got_s2n_ecc_curve_x25519"; "data_s2n_ecc_curve_x25519"; "libs2n_data";
   "libs2n_data_size"; "s2n_config_size"; "s2n_security_policy_size";
   "s2n_kem_preferences_size"; "s2n_ecc_preferences_size"];;

let S2N_CDX5_SG_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_supported_groups_recv"];;

let s2n_cdx5_put8_gcc13_O2 = new_definition
 `s2n_cdx5_put8_gcc13_O2 x k (w:int64) = s2n_elp_put_gcc13_O2 x k 8 (val w)`;;

(* The region with the chosen curve, the curves recorded, the chosen hybrid  *)

(* group, its KEM and curve, and the hybrid groups recorded                  *)

let s2n_cdx5_sg_region_gcc13_O2 = new_definition
 `s2n_cdx5_sg_region_gcc13_O2 cw (curve:int64) (cslot:num->int64)
     (kgrp:int64) (kem:int64) (kcurve:int64) (kslot:num->int64) =
    s2n_cdx5_put8_gcc13_O2 (s2n_cdx5_put8_gcc13_O2 (s2n_cdx5_put8_gcc13_O2
    (s2n_cdx5_put8_gcc13_O2 (s2n_cdx5_put8_gcc13_O2 (s2n_cdx5_put8_gcc13_O2
    (s2n_cdx5_put8_gcc13_O2 (s2n_cdx5_put8_gcc13_O2 (s2n_cdx5_put8_gcc13_O2
    (s2n_cdx5_put8_gcc13_O2 (s2n_cdx5_put8_gcc13_O2 (s2n_cdx5_put8_gcc13_O2 cw
     0 curve) 16 (cslot 0)) 24 (cslot 1)) 32 (cslot 2)) 40 (cslot 3))
     64 kgrp) 72 kem) 152 kcurve) 272 (kslot 0)) 280 (kslot 1))
     288 (kslot 2)) 296 (kslot 3)`;;

(* The region after the groups gs of the client are recorded and the choice  *)

(* is made, as the statement of s2n_client_supported_groups_recv gives them  *)

let s2n_cdx5_sg_new_gcc13_O2 = new_definition
 `s2n_cdx5_sg_new_gcc13_O2 (pv:byte) nc (cp:num->int64) (cid:num->int16) nk
     (kg:num->int64) (kid:num->int16) (kcv:num->int64) (kkm:num->int64)
     (knid:num->int32) (oldc:num->int64) (oldk:num->int64) gs cw =
    let ka = s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid in
    let cslot = s2n_sg_curve_slot_gcc13_O2 nc cp cid gs oldc
    and kslot = s2n_sg_kem_slot_gcc13_O2 (33 < val pv) nc cid nk kg ka kid
                 gs oldk in
    let ch = s2n_sg_kem_choice_gcc13_O2 nk kslot ka in
    s2n_cdx5_sg_region_gcc13_O2 cw
     (if ch = NONE then s2n_sg_curve_choice_gcc13_O2 nc cslot else word 0)
     cslot
     (if ch = NONE then word 0 else kg(s2n_cdx5_the_gcc13_O2 ch))
     (if ch = NONE then word 0 else kkm(s2n_cdx5_the_gcc13_O2 ch))
     (if ch = NONE then word 0 else kcv(s2n_cdx5_the_gcc13_O2 ch))
     kslot`;;

let S2N_CDX5_SG_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc cw d config override
   actual mode cv sv oldc oldk cpolicy ep kp nc carr cp cid nk garr kg kid
   kcv kkm knid.
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__security_policy_override)) =
     override:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)) =
     actual:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__mode)) = mode:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__client_protocol_version)) =
     cv:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)) =
     sv:byte /\
     (!j. j < 4
          ==> word(cc DIV 2 EXP (8 * (s2n_sg_curves + 8 * j))) =
              (oldc:num->int64) j) /\
     (!k. k < 4
          ==> word(cc DIV 2 EXP (8 * (s2n_sg_kem_groups + 8 * k))) =
              (oldk:num->int64) k) /\
     (~(config = word 0)
      ==> s2n_cdx_env_gcc13_O2 pc xa xl (config,s2n_config_size) /\
          (~(override = word 0 /\ cpolicy = word 0)
           ==> s2n_cdx_env_gcc13_O2 pc xa xl
                ((if override = word 0 then cpolicy else override),
                 s2n_security_policy_size) /\
               ~(kp = word 0) /\
               s2n_cdx_env_gcc13_O2 pc xa xl (kp,s2n_kem_preferences_size) /\
               nk <= 4 /\
               (!k. k < nk
                    ==> (oldk k = word 0 \/ oldk k = kg k) /\
                        s2n_cdx_env_gcc13_O2 pc xa xl
                         (word_add garr (word(8 * k)),8) /\
                        (~(kg k = word 0)
                         ==> s2n_cdx_env_gcc13_O2 pc xa xl
                              (word_add (kg k)
                                (word s2n_kem_group__iana_id),24) /\
                             (~(kcv k = word 0) /\ ~(kkm k = word 0)
                              ==> s2n_cdx_env_gcc13_O2 pc xa xl
                                   (word_add (kkm k)
                                     (word s2n_kem__kem_nid),4)))) /\
               (~(ep = word 0)
                ==> s2n_cdx_env_gcc13_O2 pc xa xl
                     (ep,s2n_ecc_preferences_size) /\
                    nc <= 4 /\
                    (!j. j < nc
                         ==> (oldc j = word 0 \/ oldc j = cp j) /\
                             s2n_cdx_env_gcc13_O2 pc xa xl
                              (word_add carr (word(8 * j)),8) /\
                             s2n_cdx_env_gcc13_O2 pc xa xl (cp j,2))))) /\
     (!s. s2n_cdx_state_gcc13_O2 pc xa xl xv dv s
          ==> read (memory :> bytes64(word(pc + got_s2n_ecc_curve_x25519)))
                   s = word(pc + data_s2n_ecc_curve_x25519) /\
              (~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__security_policy))) s = cpolicy /\
                   (~(override = word 0 /\ cpolicy = word 0)
                    ==> read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__ecc_preferences)))
                             s = ep /\
                        read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__kem_preferences)))
                             s = kp)) /\
              (~(ep = word 0)
               ==> read (memory :> bytes8
                          (word_add ep (word s2n_ecc_preferences__count))) s =
                   word nc /\
                   read (memory :> bytes64(word_add ep
                          (word s2n_ecc_preferences__ecc_curves))) s = carr /\
                   (!j. j < nc
                        ==> read (memory :> bytes64
                                   (word_add carr (word(8 * j)))) s = cp j /\
                            read (memory :> bytes16(cp j)) s = cid j)) /\
              (~(kp = word 0)
               ==> read (memory :> bytes8(word_add kp
                          (word s2n_kem_preferences__tls13_kem_group_count)))
                        s = word nk /\
                   read (memory :> bytes64(word_add kp
                          (word s2n_kem_preferences__tls13_kem_groups))) s =
                   garr /\
                   (!k. k < nk
                        ==> read (memory :> bytes64
                                   (word_add garr (word(8 * k)))) s = kg k /\
                            (~(kg k = word 0)
                             ==> read (memory :> bytes16(word_add (kg k)
                                        (word s2n_kem_group__iana_id))) s =
                                 kid k /\
                                 read (memory :> bytes64(word_add (kg k)
                                        (word s2n_kem_group__curve))) s =
                                 kcv k /\
                                 read (memory :> bytes64(word_add (kg k)
                                        (word s2n_kem_group__kem))) s =
                                 kkm k /\
                                 (~(kcv k = word 0) /\ ~(kkm k = word 0)
                                  ==> read (memory :> bytes32(word_add (kkm k)
                                             (word s2n_kem__kem_nid))) s =
                                      knid k)))))
     ==> s2n_cdx_recv_contract_gcc13_O2
          (word(pc + s2n_client_supported_groups_recv)) 512 pc
          tga mmf msf tlsb ea el ev xa xl xv dv conn cc
          (word_add conn (word s2n_sg_curve)) 304 cw d
          (s2n_get_supported_groups_gcc13_O2 d = NONE \/
           ~(config = word 0 \/ override = word 0 /\ cpolicy = word 0 \/
             ep = word 0))
          (if s2n_get_supported_groups_gcc13_O2 d = NONE \/
              config = word 0 \/ override = word 0 /\ cpolicy = word 0 \/
              ep = word 0
           then cw
           else s2n_cdx5_sg_new_gcc13_O2
                 (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
                 nc cp cid nk kg kid kcv kkm knid oldc oldk
                 (FST(s2n_cdx5_the_gcc13_O2
                       (s2n_get_supported_groups_gcc13_O2 d))) cw)
          (if ~(config = word 0) /\ override = word 0 /\ cpolicy = word 0
           then S2N_ERR_INVALID_ECC_PREFERENCES else S2N_ERR_NULL)`;;

(* The antecedents of the theorem of s2n_client_supported_groups_recv        *)

let rec S2N_CDX5_SG_ANTS_TAC (asl,w) =
  (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
   FIRST
    [ASM_REWRITE_TAC[] THEN NO_TAC;
     W(fun (asl,w) ->
       if is_comb w && is_comb(rator w) &&
          fst(dest_const(rator(rator w))) = "nonoverlapping"
       then S2N_CDX5_APART_TAC else NO_TAC);
     W(fun (asl,w) ->
       if is_forall w then
         let x,b = dest_forall w in
         if is_imp b && is_comb(lhand b) && is_comb(rator(lhand b)) &&
            rator(rator(lhand b)) = `(<):num->num->bool` then
           X_GEN_TAC x THEN DISCH_TAC THEN
           S2N_CDX5_INST_TAC x (rand(lhand b)) THEN S2N_CDX5_MP_ASMS_TAC THEN
           S2N_CDX5_SG_ANTS_TAC
         else NO_TAC
       else NO_TAC);
     W(fun (asl,w) ->
       if is_imp w then
         DISCH_TAC THEN S2N_CDX5_MP_ASMS_TAC THEN S2N_CDX5_SG_ANTS_TAC
       else NO_TAC);
     S2N_VAL_ARITH_TAC]) (asl,w);;

(* The facts of the connection at s0                                         *)

let S2N_CDX5_SG_PRE_TAC =
  ENSURES_INIT_TAC "s0" THEN
  S2N_CDX_STATE_TAC "env" THEN
  S2N_CDX5_FIELDS_TAC
   [S2N_CDX5_READ_BYTES64, `s2n_connection__config:num`;
    S2N_CDX5_READ_BYTES64, `s2n_connection__security_policy_override:num`;
    S2N_CDX5_READ_BYTES8, `s2n_connection__actual_protocol_version:num`;
    S2N_CDX5_READ_BYTES32, `s2n_connection__mode:num`;
    S2N_CDX5_READ_BYTES8, `s2n_connection__client_protocol_version:num`;
    S2N_CDX5_READ_BYTES8, `s2n_connection__server_protocol_version:num`] THEN
  MAP_EVERY (fun (base,f) ->
    SUBGOAL_THEN
     (subst [base,`b:num`; f,`f:num->int64`]
       `!j. j < 4
            ==> read (memory :> bytes64(word_add conn (word(b + 8 * j)))) s0 =
                (f:num->int64) j`)
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && rhs(concl th) = `cc:num` then
          MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                        mk_binop `(+):num->num->num` base `8 * j`;
                        `s0:armstate`] S2N_CDX5_READ_BYTES64) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `j < 4` THEN ARITH_TAC;
            DISCH_THEN SUBST1_TAC]
        else NO_TAC) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC])
   [`s2n_sg_curves:num`,`oldc:num->int64`;
    `s2n_sg_kem_groups:num`,`oldk:num->int64`] THEN
  S2N_CDX5_REGION_BOUND_TAC `cw:num` 304 THEN
  S2N_CDX5_PIECES_TAC 600 304 `cw:num` [8,8; 48,16; 80,72; 160,112];;

let S2N_CDX5_SG_CALL_TAC post_conv =
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `ep:int64`; `kp:int64`; `nc:num`;
    `carr:int64`; `cp:num->int64`; `cid:num->int16`; `nk:num`;
    `garr:int64`; `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`;
    `kkm:num->int64`; `knid:num->int32`; `oldc:num->int64`;
    `oldk:num->int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `d:byte list`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; option_DISTINCT;
                  S2N_CDX5_UNWIND; S2N_CDX5_UNWIND1] THEN
  ANTS_TAC THENL [S2N_CDX5_SG_ANTS_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    CONV_TAC(LAND_CONV(RATOR_CONV(RAND_CONV(ABS_CONV(post_conv asl)))))) THEN
  ARM_BIGSTEP_TAC S2N_CDX5_SG_EXEC "s1" THEN
  S2N_CDX5_WORDS_TO_BYTES_TAC `s1:armstate` THEN
  S2N_FINAL_TAC;;

let S2N_CDX5_SG_LEAF0_TAC =
  S2N_CDX5_SG_PRE_TAC THEN S2N_CDX5_SG_CALL_TAC (K ALL_CONV) THEN
  S2N_CDX5_END_TAC ALL_TAC;;

let S2N_CDX5_SG_REGION_TAC =
  S2N_CDX5_ASSEMBLE_TAC [8;8;8;8;8;8;16;8;8;72;8;112;8;8;8;8]
   (S2N_CDX5_BOUND_TAC[s2n_cdx5_sg_new_gcc13_O2; s2n_cdx5_sg_region_gcc13_O2;
                      s2n_cdx5_put8_gcc13_O2; LET_DEF; LET_END_DEF])
   (EXPAND_TAC "Y" THEN
    REWRITE_TAC[s2n_cdx5_sg_new_gcc13_O2; s2n_cdx5_sg_region_gcc13_O2;
                s2n_cdx5_put8_gcc13_O2; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(TOP_DEPTH_CONV S2N_CDX5_BYTES_PUT_CONV) THEN
    ASM_REWRITE_TAC[S2N_CDX5_VAL_MOD; S2N_CDX5_THE; option_DISTINCT]);;

let S2N_CDX5_SG_POST_CONV asl =
  let chs = filter (fun th ->
                      can (find_term ((=) `ch:(num)option`)) (concl th))
                   (map snd asl) in
  REWRITE_CONV[LET_DEF; LET_END_DEF] THENC
  REWRITE_CONV(chs @ [option_DISTINCT; S2N_CDX5_UNWIND1; S2N_CDX5_THE]) THENC
  ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
  ONCE_DEPTH_CONV(fun t -> if is_comb t && rator t = `word:num->int64`
                           then RAND_CONV NUM_REDUCE_CONV t
                           else failwith "");;

let S2N_CDX5_SG_LEAF1_TAC =
  S2N_CDX5_SG_PRE_TAC THEN S2N_CDX5_SG_CALL_TAC S2N_CDX5_SG_POST_CONV THEN
  S2N_CDX5_END_TAC S2N_CDX5_SG_REGION_TAC;;

let S2N_CDX_CLIENT_SUPPORTED_GROUPS_RECV = prove
 (S2N_CDX5_SG_STMT,
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let dnone = `s2n_get_supported_groups_gcc13_O2 d = NONE` in
  let leaf0 = S2N_CDX5_SG_LEAF0_TAC in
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
  S2N_CDX_DATA_FACTS_TAC `(word(pc + got_s2n_ecc_curve_x25519):int64,8)` THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [split dnone THEN leaf0; ALL_TAC] THEN
  S2N_CDX5_RESOLVE_TAC `~(config:int64 = word 0)` THEN
  S2N_CDX_ENV_FACTS_TAC `(config:int64,s2n_config_size)` THEN
  ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THENL [split dnone THEN leaf0; ALL_TAC] THEN
  S2N_CDX5_RESOLVE_TAC `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)`
  THEN
  S2N_CDX_ENV_FACTS_TAC `(policy:int64,s2n_security_policy_size)` THEN
  S2N_CDX_ENV_FACTS_TAC `(kp:int64,s2n_kem_preferences_size)` THEN
  ASM_CASES_TAC `ep:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [split dnone THEN leaf0; ALL_TAC] THEN
  S2N_CDX5_RESOLVE_TAC `~(ep:int64 = word 0)` THEN
  S2N_CDX_ENV_FACTS_TAC `(ep:int64,s2n_ecc_preferences_size)` THEN
  split dnone THENL [leaf0; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gs:int16 list` (X_CHOOSE_TAC `r:byte list`) o
    REWRITE_RULE[S2N_CDX5_SOME; EXISTS_PAIR_THM] o
    check (fun th -> concl th = mk_neg dnone)) THEN
  ASM_REWRITE_TAC[S2N_CDX5_THE] THEN
  REWRITE_TAC[s2n_cdx5_sg_new_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC
   `ch = s2n_sg_kem_choice_gcc13_O2 nk
          (s2n_sg_kem_slot_gcc13_O2
            (33 < val(s2n_connection_protocol_version_gcc13_O2
                       actual mode cv sv))
            nc cid nk kg (s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid)
            kid gs oldk)
          (s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid)` THEN
  MP_TAC(ISPEC `ch:(num)option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k0:num`)) THEN
  ASM_REWRITE_TAC[S2N_CDX5_THE; option_DISTINCT] THEN
  S2N_CDX5_SG_LEAF1_TAC);;
