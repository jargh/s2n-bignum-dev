(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lemma of s2n_hssh_hrr_callbacks_spec.ml                      *)
(* (S2N_HSSH_HRR_KEEP_KCALLBACKS_GCC13_O2): the callbacks of the list of the *)
(* HelloRetryRequest (supported_versions, cookie, key_share) with the        *)
(* kex_params kept (the predicate of the lemma is "the bytes of the          *)
(* kex_params are those at the start") and the send contract with the clause *)
(* on the flags byte of the stuffer (s2n_hrrf_send_contract_gcc13_O2 of      *)
(* s2n_hssh_hrr_flags_spec.ml: the key-carrying contract of                  *)
(* s2n_hssh_kx_spec.ml for the trivial relation, the identity decoder of     *)
(* AWS-LC's region and an allocator that owns no memory).                    *)
(*                                                                           *)
(* The proof is that of S2N_SHRC_HRR_KCALLBACKS_GCC13_O2 of                  *)
(* s2n_server_hello_retry_send_callbacks_proof.ml (whose helpers it uses:    *)
(* the extended contracts of the three callbacks, from their theorems) with  *)
(* the lifting lemma of the keeping contract replaced by that of the         *)
(* key-carrying one (S2N_EXTENSION_SEND_SEND_JLIFT of                        *)
(* s2n_hssh_kx_lift_spec.ml: a callback that has the extended contract for   *)
(* every kex_params of the predicate leaves the kex_params and AWS-LC's      *)
(* region as they are, and the flags clause is that of the extended          *)
(* contract), followed by the weakening of the relation of the outcome to    *)
(* the trivial one. None of the three callbacks writes the kex_params (the   *)
(* frames of their theorems have the stuffer, the stack and the TLS block    *)
(* only), so the predicate "the bytes are those at the start" is kept; the   *)
(* two slots that key_share reads (the curve and the kem group of the        *)
(* server) are those of the bytes at the start (s2n_hssh_slot), which gives  *)
(* the hypothesis of the extended contract of key_share                      *)
(* (s2n_shrc_kex_gcc13_O2).                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_hrr_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_send_callbacks_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The relation of the outcome of the key-carrying contract can be weakened. *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRK_JWEAK = prove
 (`!g n pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions
    (heap_repr:H->armstate->bool) live ins conn cc P Q l D.
     s2n_extension_send_send_jcontract_gcc13_O2 g n pc tga mmf msf tlsb ea
      el ev xa xl xv dv ka kl ko regions heap_repr live ins conn cc P Q l D
      (\d kx kx' m m'. kx' = kx /\ m' = m)
     ==> s2n_extension_send_send_jcontract_gcc13_O2 g n pc tga mmf msf tlsb
          ea el ev xa xl xv dv ka kl ko regions heap_repr live ins conn cc
          P Q l D (\(d:byte list) (kx:num) (kx':num) (m:num) (m':num). T)`,
  REWRITE_TAC[s2n_extension_send_send_jcontract_gcc13_O2] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `kx:num`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  FIRST_X_ASSUM(fun th ->
    let th' = UNDISCH(SPECL [`out:int64`; `bdata:int64`; `bsize:int32`;
      `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `kx:num`; `h:H`;
      `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
      `returnaddress:int64`; `stackpointer:int64`] th) in
    let args = snd(strip_comb(concl th')) in
    EXISTS_TAC (el 2 args) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      ACCEPT_TAC th']) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma at the heap and decoder types of the lemma (num, num):  *)
(* an instance of an assumed spec with type variables (the type variables of *)
(* its hypothesis must be instantiated by INST_TYPE, MATCH_MP_TAC cannot).   *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRK_JLIFT =
  INST_TYPE [`:num`,`:H`; `:num`,`:K`] S2N_EXTENSION_SEND_SEND_JLIFT;;

(* ------------------------------------------------------------------------- *)
(* The kex_params at the start: the bytes of the slots that key_share reads  *)
(* (the curve and the kem group of the server) are those of the extended     *)
(* contract of the callback (s2n_shrc_kex_gcc13_O2).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HRRK_SLOT = prove
 (`!(conn:int64) kx (s:armstate) off.
     read (memory :> bytes(word_add conn (word 592),440)) s = kx /\
     592 <= off /\ off + 8 <= 592 + 440
     ==> read (memory :> bytes64 (word_add conn (word off))) s =
         s2n_hssh_slot kx off`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_add conn (word 592):int64`; `440`; `kx:num`;
                `off - 592`; `s:armstate`]
               (CONJUNCT2 S2N_SHRC_READ_WORDS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_add conn (word 592)) (word(off - 592)):int64 =
                word_add conn (word off)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `592 + (off - 592) = off` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_hssh_slot]);;

let S2N_HRRK_KX0_BOUND = prove
 (`!cc. s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__kex_params
          s2n_connection__kex_params_size <
        2 EXP (8 * s2n_connection__kex_params_size)`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_HRRK_KEX = prove
 (`!(conn:int64) cc curve kg.
     s2n_hssh_slot (s2n_extension_send_bytes_gcc13_O2 cc
                     s2n_connection__kex_params
                     s2n_connection__kex_params_size)
                   s2n_ecdhe_server_curve = curve /\
     s2n_hssh_slot (s2n_extension_send_bytes_gcc13_O2 cc
                     s2n_connection__kex_params
                     s2n_connection__kex_params_size)
                   s2n_kss_pq_skg = kg
     ==> s2n_shrc_kex_gcc13_O2 conn curve kg
          (s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__kex_params
            s2n_connection__kex_params_size)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_shrc_kex_gcc13_O2] THEN
  REWRITE_TAC[S2N_HRRK_KX0_BOUND] THEN X_GEN_TAC `s:armstate` THEN
  DISCH_TAC THEN
  let slot k =
    MP_TAC(SPECL [`conn:int64`;
      `s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__kex_params
         s2n_connection__kex_params_size`; `s:armstate`; k]
      S2N_HRRK_SLOT) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    ASM_REWRITE_TAC[] in
  CONJ_TAC THENL [slot `600`; slot `664`]);;

(* ------------------------------------------------------------------------- *)
(* The lemma.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HSSH_HRR_KEEP_KCALLBACKS_GCC13_O2 = prove
 (S2N_HSSH_HRR_KEEP_KCALLBACKS_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `v:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `~(word_add conn (word s2n_connection__cookie):int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SHRC_FIELD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[VAL_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_shrc_kex_gcc13_O2 conn curve kg
     (s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__kex_params
       s2n_connection__kex_params_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HRRK_KEX THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  let base = `s2n_extension_send_put_gcc13_O2 (s2n_shrs_conn_gcc13_O2 cc)
               80 3 v` in
  let cc' = subst [base,`b:num`]
    `s2n_esg_conn_gcc13_O2 T b kx wc hwm fl` in
  let args = [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and xargs = [`word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
               `dv:num`] in
  let gshould tac =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN tac
  and jsend tac =
    MATCH_MP_TAC S2N_HRRK_JWEAK THEN
    MATCH_MP_TAC S2N_HRRK_JLIFT THEN
    EXISTS_TAC `16` THEN
    EXISTS_TAC `\(h:num) (n:num). (word 0:int64),h` THEN
    EXISTS_TAC `\(h:num) (p:int64). h` THEN
    CONJ_TAC THENL [ACCEPT_TAC S2N_SHRS_NO_ALLOCATOR; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) th)) THEN
    SUBGOAL_THEN `s2n_shrc_kex_gcc13_O2 conn curve kg kx` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    tac in
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hrrf_send_contract_gcc13_O2;
              s2n_shrc_should_gcc13_O2; s2n_shrc_send_gcc13_O2;
              s2n_shrc_b_gcc13_O2; s2n_shrc_l_gcc13_O2;
              s2n_shrc_d_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[ETA_AX; s2n_shrc_sv_gcc13_O2] THEN
  REPEAT CONJ_TAC THENL
   [(* supported_versions *)
    gshould
     (MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
      MP_TAC(SPECL (args @ [`conn:int64`; cc';
        `word(cc DIV 2 EXP (8 * 163)):byte`;
        `word(cc DIV 2 EXP (8 * 92)):int32`;
        `word(cc DIV 2 EXP (8 * 161)):byte`;
        `word(cc DIV 2 EXP (8 * 162)):byte`]) S2N_SV_SHOULD_SEND) THEN
      S2N_SHRC_FIELDS_TAC);
    jsend
     (MP_TAC(SPECL (args @ xargs @ [`T`; `conn:int64`; cc';
        `word(cc DIV 2 EXP (8 * 162)):byte`]) S2N_SV_SEND) THEN
      S2N_SHRC_FIELDS_TAC);
    (* cookie *)
    gshould
     (MP_TAC(SPECL (args @ xargs @ [`conn:int64`; cc'; `u:byte`])
        S2N_SHRC_COOKIE_SHOULD) THEN
      S2N_SHRC_FIELDS_TAC THEN ASM_SIMP_TAC[]);
    jsend
     (MP_TAC(SPECL (args @ xargs @ [`T`; `conn:int64`; cc'; `cv:byte list`])
        S2N_SHRC_COOKIE_SEND) THEN
      S2N_SHRC_FIELDS_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[s2n_shrc_csize_gcc13_O2;
                                  s2n_shrc_cdata_gcc13_O2]) THEN
      ASM_SIMP_TAC[]);
    (* key_share *)
    gshould
     (MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
      MP_TAC(SPECL (args @ [`conn:int64`; cc'])
        S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
      REWRITE_TAC[]);
    jsend
     (MP_TAC(SPECL (args @ [`dv:num`; `conn:int64`; `cc:num`; `v:num`;
        `curve:int64`; `kg:int64`; `ciana:int16`; `kgiana:int16`;
        `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `kx:num`;
        `wc:int32`; `hwm:int32`; `fl:byte`]) S2N_SHRC_KSS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[S2N_SHRC_WORD_BYTES] THEN ASM_SIMP_TAC[WORD_VAL];
        DISCH_THEN ACCEPT_TAC])]);;
