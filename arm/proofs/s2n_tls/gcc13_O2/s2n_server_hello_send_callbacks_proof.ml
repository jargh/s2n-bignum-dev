(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lemma of s2n_server_hello_send_callbacks_spec.ml: the cases  *)
(* of the index of the list, each from the theorem of its callback: the      *)
(* extended contracts of supported_versions and pre_shared_key lifted to the *)
(* generalized ones (S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT,                   *)
(* S2N_EXTENSION_SEND_SEND_GLIFT), the theorem of key_share's generalized    *)
(* contract, and the fields that the callbacks read, which are the same in   *)
(* the bytes cc and in the bytes of the connection at the call (the random,  *)
(* the bitmap of the requests sent, the kex_params and the fields of         *)
(* handshake.io put in). The lemma for a KEM group is proved in the same     *)
(* way, with the frozen allocator model (S2N_KSSG_FROZEN_MODEL for the       *)
(* lifted contracts) and key_share's theorem for a KEM group.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_supported_versions_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_1.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the bytes of the connection at a call.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SHSC_WORD_BYTES = prove
 (`(!y p. word(y DIV 2 EXP (8 * p)):byte =
          word(s2n_extension_send_bytes_gcc13_O2 y p 1)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int16 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 2)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int32 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 4)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int64 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 8))`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `8 * 1 = 8 /\ 8 * 2 = 16 /\ 8 * 4 = 32 /\
                          8 * 8 = 64`; MOD_MOD_REFL]);;

let S2N_SHSC_CONN_BYTES = prove
 (`!cc r v kx (w:int32) (h:int32) (f:byte) p m.
     (p + m <= 80 \/ 83 <= p) /\ (p + m <= 592 \/ 1032 <= p) /\
     (p + m <= 1506 \/ 1538 <= p) /\ (p + m <= 1900 \/ 1909 <= p)
     ==> s2n_extension_send_bytes_gcc13_O2
          (s2n_esg_conn_gcc13_O2 T
            (s2n_extension_send_put_gcc13_O2
              (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
            kx w h f) p m =
         s2n_extension_send_bytes_gcc13_O2 cc p m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2;
              s2n_server_hello_send_conn_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES;
               ARITH_RULE `1900 + 9 = 1909 /\ 592 + 440 = 1032 /\
                           80 + 3 = 83 /\ 1506 + 32 = 1538`]);;

let S2N_SHSC_CONN_WORD = prove
 (`!cc r v kx (w:int32) (h:int32) (f:byte) p.
     ((p + 1 <= 80 \/ 83 <= p) /\ (p + 1 <= 592 \/ 1032 <= p) /\
      (p + 1 <= 1506 \/ 1538 <= p) /\ (p + 1 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
                 kx w h f) DIV 2 EXP (8 * p)):byte =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 2 <= 80 \/ 83 <= p) /\ (p + 2 <= 592 \/ 1032 <= p) /\
      (p + 2 <= 1506 \/ 1538 <= p) /\ (p + 2 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
                 kx w h f) DIV 2 EXP (8 * p)):int16 =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 4 <= 80 \/ 83 <= p) /\ (p + 4 <= 592 \/ 1032 <= p) /\
      (p + 4 <= 1506 \/ 1538 <= p) /\ (p + 4 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
                 kx w h f) DIV 2 EXP (8 * p)):int32 =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 8 <= 80 \/ 83 <= p) /\ (p + 8 <= 592 \/ 1032 <= p) /\
      (p + 8 <= 1506 \/ 1538 <= p) /\ (p + 8 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
                 kx w h f) DIV 2 EXP (8 * p)):int64 =
          word(cc DIV 2 EXP (8 * p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SHSC_WORD_BYTES] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_SHSC_CONN_BYTES THEN ASM_REWRITE_TAC[]);;

(* The bytes of the base of key_share's contract (the random and the bitmap  *)
(* put into cc) at the fields that its theorem asks for, and their bound     *)

let S2N_SHSC_BASE_BYTES = prove
 (`!cc r v p m.
     (p + m <= 80 \/ 83 <= p) /\ (p + m <= 1506 \/ 1538 <= p)
     ==> s2n_extension_send_bytes_gcc13_O2
          (s2n_extension_send_put_gcc13_O2
            (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v) p m =
         s2n_extension_send_bytes_gcc13_O2 cc p m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_server_hello_send_conn_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES;
               ARITH_RULE `1900 + 9 = 1909 /\ 592 + 440 = 1032 /\
                           80 + 3 = 83 /\ 1506 + 32 = 1538`]);;

let S2N_SHSC_PUT_BOUND = prove
 (`!x k l v n.
     x < 2 EXP (8 * n) /\ k + l <= n
     ==> s2n_extension_send_put_gcc13_O2 x k l v < 2 EXP (8 * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP (8 * n) = 2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l)))`
  (fun th -> SUBST1_TAC th THEN
             UNDISCH_TAC `x < 2 EXP (8 * n)` THEN SUBST1_TAC th) THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `x:num`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`;
                `s2n_extension_send_put_gcc13_O2 x k l v`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_EXTENSION_SEND_PUT_PARTS] THEN
  MESON_TAC[]);;

(* A conditional rewrite whose side condition is arithmetic                  *)

let S2N_SHSC_COND_CONV th =
  let ths = map GEN_ALL (CONJUNCTS(SPEC_ALL th)) in
  fun tm ->
    tryfind (fun th ->
      let th' = PART_MATCH (lhand o rand) th tm in
      MP th' (ARITH_RULE(lhand(concl th')))) ths;;

(* The facts of a callback for the bytes at the call, as facts for cc        *)

let S2N_SHSC_FIELDS_TAC =
  REWRITE_TAC[s2n_sv_fields_gcc13_O2; s2n_shsc_sv_gcc13_O2;
              s2n_shsc_psk_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(S2N_SHSC_COND_CONV S2N_SHSC_CONN_WORD)) THEN
  REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The lemma.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHSC_TLS13_GCALLBACKS_GCC13_O2 = prove
 (S2N_SHSC_TLS13_GCALLBACKS_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`r:byte list`; `v:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  let cc' = `s2n_esg_conn_gcc13_O2 T
              (s2n_extension_send_put_gcc13_O2
                (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
              kx wc hwm fl` in
  let base = [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let should th extra =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
    MP_TAC(SPECL (base @ [`conn:int64`; cc'] @ extra) th) THEN
    S2N_SHSC_FIELDS_TAC
  and send th extra =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SEND_GLIFT THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`;
                          `free:H->int64->H`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(SPECL (base @ [`xa:int64`; `xl:num`; `xv:num`; `T`;
                          `conn:int64`; cc'] @ extra) th) THEN
    S2N_SHSC_FIELDS_TAC in
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_shsc_should_gcc13_O2; s2n_shsc_send_gcc13_O2;
              s2n_shsc_ps_gcc13_O2; s2n_shsc_b_gcc13_O2;
              s2n_shsc_l_gcc13_O2; s2n_shsc_d_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[ARITH_RULE `(0 < 2 <=> T) /\ (1 < 2 <=> T) /\
                          (2 < 2 <=> F) /\ (SUC 0 < 2 <=> T) /\
                          (SUC 1 < 2 <=> F) /\ (SUC 2 < 2 <=> F)`] THEN
  REWRITE_TAC[ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [(* supported_versions *)
    should S2N_SV_SHOULD_SEND
     [`word(cc DIV 2 EXP (8 * 163)):byte`; `word(cc DIV 2 EXP (8 * 92)):int32`;
      `word(cc DIV 2 EXP (8 * 161)):byte`;
      `word(cc DIV 2 EXP (8 * 162)):byte`];
    send S2N_SV_SEND [`word(cc DIV 2 EXP (8 * 162)):byte`];
    (* key_share *)
    should S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT [];
    MP_TAC(INST [`T`,`ins:bool`;
                 `s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v`,
                 `cc:num`]
            (SPEC_ALL S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2)) THEN
    CONV_TAC(DEPTH_CONV(S2N_SHSC_COND_CONV S2N_SHSC_BASE_BYTES)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[s2n_server_hello_send_conn_gcc13_O2] THEN
      REPEAT(MATCH_MP_TAC S2N_SHSC_PUT_BOUND THEN
             CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    (* pre_shared_key *)
    should S2N_CD1_SERVER_PSK_SHOULD_SEND [];
    send S2N_CD1_SERVER_PSK_SEND []]);;

(* ------------------------------------------------------------------------- *)
(* The lemma for a KEM group: as above, with the frozen allocator model,     *)
(* which is an allocator model (S2N_KSSG_FROZEN_MODEL) for the lifted        *)
(* contracts of supported_versions and pre_shared_key, and the theorem of    *)
(* key_share's generalized contract for a KEM group.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_SHSC_TLS13_GCALLBACKS_KEM_GCC13_O2 = prove
 (S2N_SHSC_TLS13_GCALLBACKS_KEM_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`r:byte list`; `v:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  let cc' = `s2n_esg_conn_gcc13_O2 T
              (s2n_extension_send_put_gcc13_O2
                (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
              kx wc hwm fl` in
  let base = [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let should th extra =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
    MP_TAC(SPECL (base @ [`conn:int64`; cc'] @ extra) th) THEN
    S2N_SHSC_FIELDS_TAC
  and send th extra =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SEND_GLIFT THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`;
                          `free:H->int64->H`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_KSSG_FROZEN_MODEL THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(SPECL (base @ [`xa:int64`; `xl:num`; `xv:num`; `T`;
                          `conn:int64`; cc'] @ extra) th) THEN
    S2N_SHSC_FIELDS_TAC in
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_shsc_should_gcc13_O2; s2n_shsc_send_gcc13_O2;
              s2n_shsc_ps_gcc13_O2; s2n_shsc_b_gcc13_O2;
              s2n_shsc_kem_l_gcc13_O2; s2n_shsc_kem_d_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[ARITH_RULE `(0 < 2 <=> T) /\ (1 < 2 <=> T) /\
                          (2 < 2 <=> F) /\ (SUC 0 < 2 <=> T) /\
                          (SUC 1 < 2 <=> F) /\ (SUC 2 < 2 <=> F)`] THEN
  REWRITE_TAC[ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [(* supported_versions *)
    should S2N_SV_SHOULD_SEND
     [`word(cc DIV 2 EXP (8 * 163)):byte`; `word(cc DIV 2 EXP (8 * 92)):int32`;
      `word(cc DIV 2 EXP (8 * 161)):byte`;
      `word(cc DIV 2 EXP (8 * 162)):byte`];
    send S2N_SV_SEND [`word(cc DIV 2 EXP (8 * 162)):byte`];
    (* key_share *)
    should S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT [];
    MP_TAC(INST [`T`,`ins:bool`;
                 `s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v`,
                 `cc:num`]
            (SPEC_ALL S2N_SERVER_KEY_SHARE_SEND_GEN_KEM_GCC13_O2)) THEN
    CONV_TAC(DEPTH_CONV(S2N_SHSC_COND_CONV S2N_SHSC_BASE_BYTES)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[s2n_server_hello_send_conn_gcc13_O2] THEN
      REPEAT(MATCH_MP_TAC S2N_SHSC_PUT_BOUND THEN
             CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    (* pre_shared_key *)
    should S2N_CD1_SERVER_PSK_SHOULD_SEND [];
    send S2N_CD1_SERVER_PSK_SEND []]);;
