(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lemma of s2n_server_hello_retry_send_callbacks_spec.ml: the  *)
(* extended contracts of the six callbacks, from their theorems (those of    *)
(* supported_versions from s2n_extension_send_supported_versions_proof.ml,  *)
(* the others below, as S2N_SV_SHOULD_SEND and S2N_SV_SEND there), lifted   *)
(* to the generalized should_send contract and to the keeping send contract  *)
(* (S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT, S2N_EXTENSION_SEND_SEND_KLIFT),    *)
(* with the fields that the callbacks read, which are the same in the bytes  *)
(* cc and in the bytes of the connection at the call (the random, the bitmap *)
(* of the requests sent, the kex_params and the fields of handshake.io put   *)
(* in).                                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_send_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_supported_versions_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* Fields of the bytes of the connection: as words, from a read of the whole *)
(* connection, and those of the bytes at a call.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRC_WORD_BYTES = prove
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

let S2N_SHRC_CONN_BYTES = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte) p m.
     (p + m <= 80 \/ 83 <= p) /\ (p + m <= 592 \/ 1032 <= p) /\
     (p + m <= 1506 \/ 1538 <= p) /\ (p + m <= 1900 \/ 1909 <= p)
     ==> s2n_extension_send_bytes_gcc13_O2
          (s2n_esg_conn_gcc13_O2 T
            (s2n_extension_send_put_gcc13_O2
              (s2n_shrs_conn_gcc13_O2 cc) 80 3 v)
            kx w h f) p m =
         s2n_extension_send_bytes_gcc13_O2 cc p m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2;
              s2n_shrs_conn_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES;
               ARITH_RULE `1900 + 9 = 1909 /\ 592 + 440 = 1032 /\
                           80 + 3 = 83 /\ 1506 + 32 = 1538`]);;

let S2N_SHRC_CONN_WORD = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte) p.
     ((p + 1 <= 80 \/ 83 <= p) /\ (p + 1 <= 592 \/ 1032 <= p) /\
      (p + 1 <= 1506 \/ 1538 <= p) /\ (p + 1 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_shrs_conn_gcc13_O2 cc) 80 3 v)
                 kx w h f) DIV 2 EXP (8 * p)):byte =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 2 <= 80 \/ 83 <= p) /\ (p + 2 <= 592 \/ 1032 <= p) /\
      (p + 2 <= 1506 \/ 1538 <= p) /\ (p + 2 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_shrs_conn_gcc13_O2 cc) 80 3 v)
                 kx w h f) DIV 2 EXP (8 * p)):int16 =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 4 <= 80 \/ 83 <= p) /\ (p + 4 <= 592 \/ 1032 <= p) /\
      (p + 4 <= 1506 \/ 1538 <= p) /\ (p + 4 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_shrs_conn_gcc13_O2 cc) 80 3 v)
                 kx w h f) DIV 2 EXP (8 * p)):int32 =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 8 <= 80 \/ 83 <= p) /\ (p + 8 <= 592 \/ 1032 <= p) /\
      (p + 8 <= 1506 \/ 1538 <= p) /\ (p + 8 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_shrs_conn_gcc13_O2 cc) 80 3 v)
                 kx w h f) DIV 2 EXP (8 * p)):int64 =
          word(cc DIV 2 EXP (8 * p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SHRC_WORD_BYTES] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_SHRC_CONN_BYTES THEN ASM_REWRITE_TAC[]);;

(* A conditional rewrite whose side condition is arithmetic                  *)

let S2N_SHRC_COND_CONV th =
  let ths = map GEN_ALL (CONJUNCTS(SPEC_ALL th)) in
  fun tm ->
    tryfind (fun th ->
      let th' = PART_MATCH (lhand o rand) th tm in
      MP th' (ARITH_RULE(lhand(concl th')))) ths;;

let S2N_SHRC_FIELDS_TAC =
  REWRITE_TAC[s2n_sv_fields_gcc13_O2; s2n_shrc_sv_gcc13_O2;
              s2n_shrc_csize_gcc13_O2; s2n_shrc_cdata_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(S2N_SHRC_COND_CONV S2N_SHRC_CONN_WORD)) THEN
  REWRITE_TAC[];;

(* Reads of words of a region with known contents                            *)

let S2N_SHRC_READ_WORDS = prove
 (`(!(a:int64) n d k s.
      read (memory :> bytes(a,n)) s = d /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s =
          word(d DIV 2 EXP (8 * k))) /\
   (!(a:int64) n d k s.
      read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s =
          word(d DIV 2 EXP (8 * k)))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES64_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64; ARITH_RULE `32 = 8 * 4`;
              ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 4 <= n ==> MIN (n - k) 4 = MIN 4 4`;
               ARITH_RULE `k + 8 <= n ==> MIN (n - k) 8 = MIN 8 8`]);;

(* ------------------------------------------------------------------------- *)
(* The extended contract of the should_send callback of cookie, from the     *)
(* theorem of s2n_server_cookie_should_send: the C bool of a cookie that is  *)
(* not empty and of the byte u, which the second region gives.               *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRC_SCSS_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_cookie_should_send"];;

let S2N_SHRC_COOKIE_SHOULD = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv conn cc u.
     (!s. read (memory :> bytes(xa,xl)) s = xv
          ==> read (memory :> bytes8
                     (word(pc + data_s2n_in_unit_test_value))) s = u)
     ==> s2n_extension_send_should_send_xcontract_gcc13_O2
          (word(pc + s2n_server_cookie_should_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv conn cc
          (~(s2n_shrc_csize_gcc13_O2 cc = word 0) /\ bit 0 u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_should_send_xcontract_gcc13_O2;
              s2n_shrc_csize_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `cc:num`
    then ASSUME_TAC(MATCH_MP (CONJUNCT1 S2N_SHRC_READ_WORDS)
           (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
             `s2n_connection__cookie__size + 4 <= s2n_connection_size`))))
    else NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s0:armstate` o check (fun th ->
    is_forall(concl th) && vfree_in `u:byte` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`;
                `word(cc DIV 2 EXP (8 * s2n_connection__cookie__size)):int32`;
                `u:byte`; `pc:num`; `returnaddress:int64`]
   S2N_SERVER_COOKIE_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC S2N_SHRC_SCSS_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* The extended contract of the send callback of cookie, from the theorem of *)
(* s2n_cookie_send: the cookie cv of the connection, whose bytes the second  *)
(* region gives (none for an empty cookie).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRC_CKS_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_cookie_send"];;

let S2N_SHRC_LENGTH_COOKIE = prove
 (`!cv. LENGTH(tls_cookie cv) = 2 + LENGTH cv`,
  REWRITE_TAC[tls_cookie; LENGTH_TLS_VECTOR]);;

let S2N_SHRC_COOKIE_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc cv.
     ~(word_add conn (word s2n_connection__cookie) = word 0) /\
     (~(s2n_shrc_csize_gcc13_O2 cc = word 0)
      ==> ~(s2n_shrc_cdata_gcc13_O2 cc = word 0) /\
          contained (s2n_shrc_cdata_gcc13_O2 cc,
                     val(s2n_shrc_csize_gcc13_O2 cc)) (xa,xl)) /\
     (!s. read (memory :> bytes(xa,xl)) s = xv
          ==> read (memory :> bytelist(s2n_shrc_cdata_gcc13_O2 cc,
                     val(s2n_shrc_csize_gcc13_O2 cc))) s = cv)
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_cookie_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc (tls_cookie cv)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_shrc_csize_gcc13_O2; s2n_shrc_cdata_gcc13_O2] THEN
  ABBREV_TAC `csize = word(cc DIV 2 EXP (8 * s2n_connection__cookie__size)):
                      int32` THEN
  ABBREV_TAC `cdata = word(cc DIV 2 EXP (8 * s2n_connection__cookie__data)):
                      int64` THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS; S2N_SHRC_LENGTH_COOKIE] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `cc:num`
    then MP_TAC(MATCH_MP (CONJUNCT1 S2N_SHRC_READ_WORDS)
           (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
             `s2n_connection__cookie__size + 4 <= s2n_connection_size`)))) THEN
         MP_TAC(MATCH_MP (CONJUNCT2 S2N_SHRC_READ_WORDS)
           (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
             `s2n_connection__cookie__data + 8 <= s2n_connection_size`))))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s0:armstate` o check (fun th ->
    is_forall(concl th) && vfree_in `cv:byte list` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(cv:byte list) = val(csize:int32)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `cv:byte list`)) THEN
    SIMP_TAC[READ_BYTELIST_EQ_BYTES];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `out:int64`; `cdata:int64`; `csize:int32`;
                `cv:byte list`; `bdata:int64`; `bsize:int32`; `wc:int32`;
                `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
                `stackpointer:int64`; `tga:int64`; `mmf:int64`;
                `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_COOKIE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word 4064):int64,12)
                   (word_add out (word 28),8)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    COND_CASES_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC; ALL_TAC] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `val(wc:int32) + 2 + val(csize:int32) <= val(bsize:int32)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `val(wc:int32) + 2 + LENGTH(cv:byte list) <= val(bsize:int32)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `csize:int32 = word 0` THENL
     [ASM_SIMP_TAC[VAL_WORD_0; NONOVERLAPPING_TRIVIAL] THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(csize:int32 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      FIRST [NONOVERLAPPING_TAC;
             MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
             EXISTS_TAC `xa:int64,xl:num` THEN ASM_REWRITE_TAC[] THEN
             NONOVERLAPPING_TAC;
             ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
             MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
             EXISTS_TAC `xa:int64,xl:num` THEN ASM_REWRITE_TAC[] THEN
             NONOVERLAPPING_TAC]];
    ARM_BIGSTEP_TAC S2N_SHRC_CKS_EXEC "s1" THEN
    S2N_FINAL_TAC THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The extended contract of the send callback of key_share in a             *)
(* HelloRetryRequest, from s2n_server_key_share_send_hrr_spec.ml, for the    *)
(* bytes of the connection with kex_params of s2n_shrc_kex_gcc13_O2 and the  *)
(* library's data as the second region: the KeyShareHelloRetryRequest of    *)
(* the group.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRC_KSS_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_server_key_share_send"];;

let S2N_SHRC_KEX_READ = prove
 (`!(conn:int64) ins cc0 kx wc hwm fl s.
     kx < 2 EXP (8 * 440) /\
     read (memory :> bytes(conn,4280)) s =
     s2n_esg_conn_gcc13_O2 ins cc0 kx wc hwm fl
     ==> read (memory :> bytes(word_add conn (word 592),440)) s = kx`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_esg_conn_gcc13_O2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ins:bool`; `s2n_extension_send_put_gcc13_O2 cc0 592 440 kx`;
                 `wc:int32`; `hwm:int32`; `fl:byte`; `592`; `440`]
                S2N_EXTENSION_SEND_IO_BYTES) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_BYTES] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_SHRC_KSS_LENGTH = prove
 (`!g. LENGTH(tls_key_share_hello_retry_request g) = 2`,
  REWRITE_TAC[tls_key_share_hello_retry_request; LENGTH_TLS_U16]);;

let S2N_SHRC_KSS = prove
 (`!pc tga mmf msf tlsb ea el ev dv conn cc v curve kg ciana kgiana
    (sm:int32) (htype:int32) (mn:int32) hs12 kx wcx hwmx flx.
     val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(curve = word 0 <=> kg = word 0) /\
     s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
     HELLO_RETRY_MSG /\
     val htype < 256 /\ val mn < 32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__state_machine)) =
     sm /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__handshake_type)) =
     htype /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__message_number)) =
     mn /\
     s2n_shrc_kex_gcc13_O2 conn curve kg kx /\
     (~(curve = word 0)
      ==> contained (curve,2) (word(pc + libs2n_data),libs2n_data_size)) /\
     (~(kg = word 0)
      ==> contained (word_add kg (word s2n_kem_group__iana_id),2)
           (word(pc + libs2n_data),libs2n_data_size)) /\
     (!s. read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
          dv
          ==> (~(curve = word 0)
               ==> read (memory :> bytes16 curve) s = ciana) /\
              (~(kg = word 0)
               ==> read (memory :> bytes16(word_add kg
                          (word s2n_kem_group__iana_id))) s = kgiana) /\
              read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                   s =
              num_of_wordlist tls13_handshakes_gcc13_O2 /\
              read (memory :> bytes(word(pc + data_handshakes),32768)) s =
              hs12)
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_server_key_share_send)) 256 pc
          tga mmf msf tlsb ea el ev
          (word(pc + libs2n_data)) libs2n_data_size dv T conn
          (s2n_esg_conn_gcc13_O2 T
            (s2n_extension_send_put_gcc13_O2 (s2n_shrs_conn_gcc13_O2 cc)
              80 3 v) kx wcx hwmx flx)
          (tls_key_share_hello_retry_request
            (if curve = word 0 then kgiana else ciana))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `kx < 2 EXP (8 * s2n_connection__kex_params_size)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_shrc_kex_gcc13_O2")) (concl th))) THEN
    SIMP_TAC[s2n_shrc_kex_gcc13_O2];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2;
              S2N_SHRC_KSS_LENGTH] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `out = word_add conn (word 1872):int64`)) THEN
  (* The structures read through pointers are apart from the stack *)
  SUBGOAL_THEN
   `(~(curve:int64 = word 0)
     ==> nonoverlapping (curve,2)
          (word_sub (stackpointer:int64) (word 240),240)) /\
    (~(kg:int64 = word 0)
     ==> nonoverlapping (word_add kg (word s2n_kem_group__iana_id),2)
          (word_sub (stackpointer:int64) (word 240),240))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `word(pc + libs2n_data):int64,libs2n_data_size` THEN
    ASM_SIMP_TAC[] THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s0:armstate` o check (fun th ->
    is_forall(concl th) && vfree_in `hs12:num` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhand(concl th) = `read (memory :> bytes(conn,4280)) s0`
    then
      MP_TAC(MATCH_MP S2N_SHRC_KEX_READ (CONJ (ASSUME
        `kx < 2 EXP (8 * s2n_connection__kex_params_size)`) th)) THEN
      MAP_EVERY (fun k ->
        MP_TAC(MATCH_MP (CONJUNCT1 S2N_SHRC_READ_WORDS)
          (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
            (mk_binop `(<=):num->num->bool`
              (mk_binop `(+):num->num->num` (mk_small_numeral k) `4`)
              `4280`))))))
       [2060; 2028; 2032]
    else NO_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV(S2N_SHRC_COND_CONV S2N_SHRC_CONN_WORD)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s0:armstate` o CONJUNCT2 o
    REWRITE_RULE[s2n_shrc_kex_gcc13_O2] o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_shrc_kex_gcc13_O2")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `word_add conn (word 1872):int64`;
                `curve:int64`; `kg:int64`;
                `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
                `ciana:int16`; `kgiana:int16`; `bdata:int64`;
                `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
                `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_SERVER_KEY_SHARE_SEND_HRR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_SHRC_KSS_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The lemma.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRC_FIELD_NONZERO = prove
 (`!(a:int64) k n. ~(val a = 0) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN
   `k MOD 2 EXP 64 = k /\ (val(a:int64) + k) MOD 2 EXP 64 = val a + k`
  (fun th -> REWRITE_TAC[th]) THEN
  TRY(CONJ_TAC THEN MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC);;

let S2N_SHRC_HRR_KCALLBACKS_GCC13_O2 = prove
 (S2N_SHRC_HRR_KCALLBACKS_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `v:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `~(word_add conn (word s2n_connection__cookie):int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SHRC_FIELD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[VAL_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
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
  and ksend tac =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SEND_KLIFT THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`;
                          `free:H->int64->H`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_TAC THEN tac in
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_shrc_should_gcc13_O2; s2n_shrc_send_gcc13_O2;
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
    ksend
     (MP_TAC(SPECL (args @ xargs @ [`T`; `conn:int64`; cc';
        `word(cc DIV 2 EXP (8 * 162)):byte`]) S2N_SV_SEND) THEN
      S2N_SHRC_FIELDS_TAC);
    (* cookie *)
    gshould
     (MP_TAC(SPECL (args @ xargs @ [`conn:int64`; cc'; `u:byte`])
        S2N_SHRC_COOKIE_SHOULD) THEN
      S2N_SHRC_FIELDS_TAC THEN ASM_SIMP_TAC[]);
    ksend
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
    ksend
     (MP_TAC(SPECL (args @ [`dv:num`; `conn:int64`; `cc:num`; `v:num`;
        `curve:int64`; `kg:int64`; `ciana:int16`; `kgiana:int16`;
        `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `kx:num`;
        `wc:int32`; `hwm:int32`; `fl:byte`]) S2N_SHRC_KSS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[S2N_SHRC_WORD_BYTES] THEN ASM_SIMP_TAC[WORD_VAL];
        DISCH_THEN ACCEPT_TAC])]);;
