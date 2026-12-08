(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_HSEE_EES_JCALLBACKS (s2n_hsee_ee_callbacks_spec.ml): the     *)
(* generalized contracts of the five should-send callbacks and the           *)
(* key-carrying contracts of the five send callbacks of the extension list   *)
(* of EncryptedExtensions, for any predicate P on the kex_params, from the   *)
(* theorems of the callbacks. It is the proof of S2N_EES_GCALLBACKS_GCC13_O2 *)
(* of s2n_encrypted_extensions_send_proof.ml (the callbacks leave the        *)
(* kex_params alone, so P before gives P after), with the predicate P in     *)
(* place of the trivial one, the lifting lemma S2N_EXTENSION_SEND_SEND_JLIFT *)
(* of s2n_hssh_kx_lift_spec.ml in place of that of the generalized contract, *)
(* the callback of ALPN by S2N_HSEE_ALPN_SEND_SX and S2N_HSEE_SXLIFT, and    *)
(* the should-send callback of QUIC by S2N_HSEE_QUIC_SHOULD_SEND_X           *)
(* (s2n_hsee_ee_sx_spec.ml).                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_1.ml";;

(* ------------------------------------------------------------------------- *)
(* The lemma of the generalized contracts: the fields that the callbacks     *)
(* read are the same in the bytes of the connection with the bitmap of the   *)
(* requests sent, the kex_params and the fields of handshake.io put in, and  *)
(* the extended contracts of the callbacks give the generalized ones         *)
(* (S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT, S2N_EXTENSION_SEND_SEND_GLIFT).    *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_EEC_WORD_BYTES = prove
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

let S2N_HSEE_EEC_CONN_BYTES = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte) p m.
     (p + m <= 80 \/ 83 <= p) /\ (p + m <= 592 \/ 1032 <= p) /\
     (p + m <= 1900 \/ 1909 <= p)
     ==> s2n_extension_send_bytes_gcc13_O2
          (s2n_esg_conn_gcc13_O2 T (s2n_extension_send_put_gcc13_O2 cc 80 3 v)
            kx w h f) p m =
         s2n_extension_send_bytes_gcc13_O2 cc p m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES;
               ARITH_RULE `1900 + 9 = 1909 /\ 592 + 440 = 1032 /\
                           80 + 3 = 83 /\ 1506 + 32 = 1538`]);;

let S2N_HSEE_EEC_CONN_WORD = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte) p.
     ((p + 1 <= 80 \/ 83 <= p) /\ (p + 1 <= 592 \/ 1032 <= p) /\
      (p + 1 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2 cc 80 3 v) kx w h f)
               DIV 2 EXP (8 * p)):byte =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 2 <= 80 \/ 83 <= p) /\ (p + 2 <= 592 \/ 1032 <= p) /\
      (p + 2 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2 cc 80 3 v) kx w h f)
               DIV 2 EXP (8 * p)):int16 =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 4 <= 80 \/ 83 <= p) /\ (p + 4 <= 592 \/ 1032 <= p) /\
      (p + 4 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2 cc 80 3 v) kx w h f)
               DIV 2 EXP (8 * p)):int32 =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 8 <= 80 \/ 83 <= p) /\ (p + 8 <= 592 \/ 1032 <= p) /\
      (p + 8 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2 cc 80 3 v) kx w h f)
               DIV 2 EXP (8 * p)):int64 =
          word(cc DIV 2 EXP (8 * p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HSEE_EEC_WORD_BYTES] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_HSEE_EEC_CONN_BYTES THEN ASM_REWRITE_TAC[]);;

let S2N_HSEE_EEC_PUT_DIV = prove
 (`!x k l v p.
     k + l <= p
     ==> s2n_extension_send_put_gcc13_O2 x k l v DIV 2 EXP (8 * p) =
         x DIV 2 EXP (8 * p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `8 * p = 8 * (k + l) + 8 * (p - (k + l))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; S2N_EXTENSION_SEND_PUT_PARTS]);;

let S2N_HSEE_EEC_CONN_DIV = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte) p.
     1909 <= p
     ==> (s2n_esg_conn_gcc13_O2 T (s2n_extension_send_put_gcc13_O2 cc 80 3 v)
           kx w h f) DIV 2 EXP (8 * p) =
         cc DIV 2 EXP (8 * p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_HSEE_EEC_PUT_DIV;
               ARITH_RULE `1909 <= p ==> 1900 + 9 <= p`;
               ARITH_RULE `1909 <= p ==> 592 + 440 <= p`;
               ARITH_RULE `1909 <= p ==> 80 + 3 <= p`]);;

(* A conditional rewrite whose side condition is arithmetic                  *)

let S2N_HSEE_EEC_COND_CONV th =
  let ths = map GEN_ALL (CONJUNCTS(SPEC_ALL th)) in
  fun tm ->
    tryfind (fun th ->
      let th' = PART_MATCH (lhand o rand) th tm in
      MP th' (ARITH_RULE(lhand(concl th')))) ths;;

let S2N_HSEE_EEC_ALPN_SAME = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte).
     s2n_alpns_protocol_gcc13_O2
      (s2n_esg_conn_gcc13_O2 T (s2n_extension_send_put_gcc13_O2 cc 80 3 v)
        kx w h f) =
     s2n_alpns_protocol_gcc13_O2 cc`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_alpns_protocol_gcc13_O2; s2n_alpns_length_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(S2N_HSEE_EEC_COND_CONV S2N_HSEE_EEC_CONN_DIV)) THEN
  REWRITE_TAC[]);;

(* The facts of the callbacks for the bytes of the connection at the call,   *)
(* as facts for the bytes cc                                                 *)

let S2N_HSEE_EEC_FIELDS_TAC =
  REWRITE_TAC[s2n_qtps_size_gcc13_O2; s2n_qtps_data_gcc13_O2;
              S2N_HSEE_EEC_ALPN_SAME] THEN
  CONV_TAC(DEPTH_CONV(S2N_HSEE_EEC_COND_CONV S2N_HSEE_EEC_CONN_WORD ORELSEC
                      S2N_HSEE_EEC_COND_CONV S2N_HSEE_EEC_CONN_DIV)) THEN
  REWRITE_TAC[];;

let S2N_HSEE_JLIFT = INST_TYPE [`:num`,`:K`] S2N_EXTENSION_SEND_SEND_JLIFT;;
let S2N_HSEE_SXLIFT_NUM = INST_TYPE [`:num`,`:K`] S2N_HSEE_SXLIFT;;

let S2N_HSEE_EES_JCALLBACKS = prove
 (S2N_HSEE_EES_JCALLBACKS_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [am;a1;g1;a3;a4;q1;q2] ->
        let cc' = `s2n_esg_conn_gcc13_O2 T
                    (s2n_extension_send_put_gcc13_O2 cc 80 3 v)
                    kx wc hwm fl` in
        let base = [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
                    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
        let xs = [`xa:int64`; `xl:num`; `xv:num`] in
        let xbase = base @ xs @ [`T`; `conn:int64`; cc'] in
        let qtps0 = REWRITE_RULE[s2n_qtps_size_gcc13_O2;
                                 s2n_qtps_data_gcc13_O2] q2 in
        let kxgen =
          MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`;
                               `fl:byte`] THEN
          DISCH_THEN(K ALL_TAC) in
        let should th extra =
          MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT THEN kxgen THEN
          MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
          MP_TAC(SPECL (base @ [`conn:int64`; cc'] @ extra) th) THEN
          S2N_HSEE_EEC_FIELDS_TAC
        and shouldx th extra hyps =
          MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT THEN kxgen THEN
          MP_TAC(SPECL (base @ xs @ [`conn:int64`; cc'] @ extra) th) THEN
          S2N_HSEE_EEC_FIELDS_TAC THEN SIMP_TAC hyps
        and send th extra hyps =
          MATCH_MP_TAC S2N_HSEE_JLIFT THEN
          MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`;
                                `free:H->int64->H`] THEN
          CONJ_TAC THENL [ACCEPT_TAC am; ALL_TAC] THEN kxgen THEN
          MP_TAC(SPECL (xbase @ extra) th) THEN
          S2N_HSEE_EEC_FIELDS_TAC THEN
          (if hyps = [] then SIMP_TAC[]
           else ANTS_TAC THENL
                 [REWRITE_TAC(LENGTH :: hyps); SIMP_TAC[]])
        and sendsx th extra hyps =
          MATCH_MP_TAC S2N_HSEE_SXLIFT_NUM THEN
          MAP_EVERY EXISTS_TAC [`slf:int64`; `align:num`;
                                `alloc:H->num->int64#H`; `free:H->int64->H`]
          THEN
          CONJ_TAC THENL [ACCEPT_TAC am; ALL_TAC] THEN
          CONJ_TAC THENL [ACCEPT_TAC g1; ALL_TAC] THEN kxgen THEN
          MP_TAC(SPECL (xbase @ extra) th) THEN
          S2N_HSEE_EEC_FIELDS_TAC THEN
          ANTS_TAC THENL
           [REWRITE_TAC(map (REWRITE_RULE[s2n_qtps_size_gcc13_O2;
                                          s2n_qtps_data_gcc13_O2]) hyps);
            SIMP_TAC[]] in
        CONV_TAC EXPAND_CASES_CONV THEN
        REWRITE_TAC[s2n_ees_should_send_gcc13_O2; s2n_ees_send_gcc13_O2;
                    s2n_ees_b_gcc13_O2; s2n_ees_d_gcc13_O2] THEN
        CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
        REPEAT CONJ_TAC THENL
         [should S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [];
          send S2N_CD1_SERVER_NAME_SEND [`S2N_ERR_STUFFER_IS_FULL:num`] [];
          should
 S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT [];
          send
           S2N_MAX_FRAGMENT_LENGTH_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [] [];
          should S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [];
          sendsx S2N_HSEE_ALPN_SEND_SX [`slf:int64`] [a1;a3;a4];
          shouldx S2N_HSEE_QUIC_SHOULD_SEND_X [`fflags:byte`] [q1];
          send
           S2N_QUIC_TRANSPORT_PARAMS_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [`[]:byte list`] [a3; qtps0];
          should
 S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [];
          send S2N_CD1_SERVER_EARLY_DATA_INDICATION_SEND
           [`S2N_ERR_STUFFER_IS_FULL:num`] []]
    | _ -> failwith "S2N_HSEE_EES_JCALLBACKS"));;
