(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contract hypotheses of committed specs discharged for concrete callees    *)
(* from the proved theorems of those callees (kexrecv): callbacks of the key *)
(* exchange methods of the cipher suites, for the contracts of               *)
(* s2n_kex_supported_spec.ml and s2n_configure_kex_spec.ml, with the bytes   *)
(* c1 (the 900 bytes of the connection from 4) and c2 (the 3368 bytes from   *)
(* 912) of the contracts, and the region (xa,xl) with contents xv for what   *)
(* the callbacks read outside the connection:                                *)
(*                                                                           *)
(* - s2n_check_ecdhe: result 0, and the byte 1 if the pointer at 600 (596 in *)
(*   c1, the negotiated curve) is not NULL and 0 if it is.                   *)
(* - s2n_check_tls13 (through the variant s2n_check_tls13_fields, whose      *)
(*   precondition asks the connection for the fields that it reads only):    *)
(*   result 0, and the byte 1 if the protocol version of the connection,     *)
(*   from the fields at 92 (mode), 161, 162 and 163 (in c1), is above TLS    *)
(*   1.2, and 0 if not.                                                      *)
(* - s2n_check_dhe: the pointer config at 8 (4 in c1); the result is -1 if   *)
(*   it is NULL, and else 0 with the byte 1 if the pointer dh at config + 8  *)
(*   is not NULL and 0 if it is. The 8 bytes at config + 8 must be in the    *)
(*   region (xa,xl), whose contents xv fix dh.                               *)
(* - s2n_check_rsa_key: result 0, and the byte 1 if the certificate that     *)
(*   s2n_get_compatible_cert_chain_and_key(conn, 0) finds is not NULL and 0  *)
(*   if it is: the flags ex and wc at 1504 and 1505, the pointers em and wm  *)
(*   at 1440 and 1472 (592, 593, 528 and 560 in c2), the pointer config      *)
(*   at 8 (4 in c1) and the pointer dc at config + 24, which must be in the  *)
(*   region (xa,xl) whose contents xv fix it.                                *)
(* - s2n_kex_configure_noop for the contract of the configure_connection     *)
(*   callbacks: result 0 and nothing changes.                                *)
(*                                                                           *)
(* The if_missing contract s2n_extension_is_missing_if_missing_contract_     *)
(* gcc13_O2 (s2n_extension_is_missing_spec.ml) for:                          *)
(*                                                                           *)
(* - s2n_extension_error_if_missing: always fails with                       *)
(*   S2N_ERR_MISSING_EXTENSION, for any region (wa,wl), which it leaves as   *)
(*   it is.                                                                  *)
(* - s2n_client_renegotiation_if_missing: the region (wa,wl) is the first 4  *)
(*   bytes of the connection, a word of flags with contents cw. If the       *)
(*   handshake is not a renegotiation (bit 3 of the byte at 2056 of the      *)
(*   bytes cc of the connection is clear) it succeeds and the word becomes   *)
(*   cw with bit 3 (secure_renegotiation) cleared; otherwise it fails with   *)
(*   the word unchanged: with S2N_ERR_NOT_IN_UNIT_TEST if bit 0 of the byte  *)
(*   ut at data_s2n_in_unit_test_value is clear, and in the unit tests with  *)
(*   S2N_ERR_MISSING_EXTENSION if bit 3 of the word is set and with          *)
(*   S2N_ERR_NO_RENEGOTIATION if it is not. The flag ut is read outside the  *)
(*   connection: the lemma takes it from the environment (ea,el), which must *)
(*   contain it and whose contents ev must fix it.                           *)
(*                                                                           *)
(* The recv contract s2n_extension_recv_recv_contract_gcc13_O2               *)
(* (s2n_extension_recv_spec.ml) for:                                         *)
(*                                                                           *)
(* - s2n_client_sct_list_recv: success for any data d, and the region (wa,wl)*)
(*   is the 32-bit field ct_level_requested of the connection, which         *)
(*   becomes 1.                                                              *)
(* - s2n_client_npn_recv: success for any data d; the region (wa,wl) is the  *)
(*   first 32-bit word of the connection, which gets bit 16 (npn_negotiated) *)
(*   set exactly if the list of application protocols is not empty, bit 14  *)
(*   of the first word of the configuration is set, the handshake is not a  *)
(*   renegotiation and no protocol has been selected (the conditions of the *)
(*   statement of the callee). The configuration (not NULL) is read outside *)
(*   the connection: the lemma takes its first word and, if the connection  *)
(*   has no list of its own, the blob of its list, from the environment      *)
(*   (ea,el), which must contain them and whose contents ev must fix them.  *)
(* - s2n_client_renegotiation_recv: the region (wa,wl) is the first 32-bit   *)
(*   word of the connection, which gets bit 3 (secure_renegotiation) set on  *)
(*   success of a first handshake (the data are the empty vector, the byte   *)
(*   0) and is not changed otherwise. The success b and the error code err   *)
(*   are those of s2n_client_renegotiation_recv_result_gcc13_O2 (of the     *)
(*   spec) from the flag byte at 2056, the length at 2025 and the bytes at   *)
(*   1977 of the connection (the fields rnb and flen, the bytes cc), the     *)
(*   word cw, the flag ut of the unit tests, which is read outside the      *)
(*   connection (the lemma takes it from the environment (ea,el), which must *)
(*   contain it and whose contents ev must fix it), and the data d. The      *)
(*   address of the finished message (conn + 1977) must not be NULL.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_supported_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_configure_kex_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_ecdhe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_dhe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_rsa_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_tls13_fields_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_configure_noop_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_error_if_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_renegotiation_if_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_sct_list_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_npn_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_renegotiation_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_check_ecdhe"; "s2n_check_dhe"; "s2n_check_rsa_key";
   "s2n_check_tls13"; "s2n_kex_configure_noop"; "s2n_connection__config";
   "s2n_config__dhparams"; "s2n_config__default_certs_by_type";
   "s2n_extension_error_if_missing"; "s2n_client_renegotiation_if_missing";
   "s2n_connection__handshake__renegotiation"; "s2n_connection_size";
   "s2n_client_sct_list_recv"; "s2n_connection__ct_level_requested";
   "s2n_client_npn_recv"; "s2n_connection__application_protocol";
   "s2n_connection__application_protocols_overridden";
   "s2n_connection__application_protocols_overridden__size";
   "s2n_client_renegotiation_recv"; "s2n_connection__handshake__finished_len";
   "s2n_connection__handshake__client_finished";
   "s2n_connection__handshake__renegotiation_bit";
   "data_s2n_in_unit_test_value"; "S2N_ERR_MISSING_EXTENSION";
   "S2N_ERR_NOT_IN_UNIT_TEST"; "S2N_ERR_NO_RENEGOTIATION"];;

let S2N_KR_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_check_ecdhe"; "s2n_check_dhe"; "s2n_check_rsa_key";
    "s2n_check_tls13"; "s2n_kex_configure_noop";
    "s2n_extension_error_if_missing"; "s2n_client_renegotiation_if_missing";
    "s2n_client_sct_list_recv"; "s2n_client_npn_recv";
    "s2n_client_renegotiation_recv"];;

(* ------------------------------------------------------------------------- *)
(* The fields of a region with known contents (as S2N_CD3_READ_BYTES64 of    *)
(* s2n_contracts_discharged_3.ml), and the fields of the bytes c1 of the     *)
(* connection from 4 (k is the offset in c1, so the field is at 4 + k).      *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_READ_BYTES64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_KR_READ_BYTES32 = prove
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

let S2N_KR_READ_BYTES8 = prove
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

(* The same for the region (conn + b, n) of the connection: the field at    *)
(* b + k.                                                                    *)

let S2N_KR_REGION = prove
 (`(!(conn:int64) b n d k s.
      read (memory :> bytes(word_add conn (word b),n)) s = d /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add conn (word(b + k)))) s =
          word(d DIV 2 EXP (8 * k))) /\
   (!(conn:int64) b n d k s.
      read (memory :> bytes(word_add conn (word b),n)) s = d /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add conn (word(b + k)))) s =
          word(d DIV 2 EXP (8 * k))) /\
   (!(conn:int64) b n d k s.
      read (memory :> bytes(word_add conn (word b),n)) s = d /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add conn (word(b + k)))) s =
          word(d DIV 2 EXP (8 * k)))`,
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word b):int64`; `n:num`; `d:num`; `k:num`;
                   `s:armstate`] S2N_KR_READ_BYTES64);
    MP_TAC(ISPECL [`word_add conn (word b):int64`; `n:num`; `d:num`; `k:num`;
                   `s:armstate`] S2N_KR_READ_BYTES32);
    MP_TAC(ISPECL [`word_add conn (word b):int64`; `n:num`; `d:num`; `k:num`;
                   `s:armstate`] S2N_KR_READ_BYTES8)] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_KR_REGION64 = CONJUNCT1 S2N_KR_REGION;;
let S2N_KR_REGION32 = CONJUNCT1(CONJUNCT2 S2N_KR_REGION);;
let S2N_KR_REGION8 = CONJUNCT2(CONJUNCT2 S2N_KR_REGION);;

(* The fact at s0 about the field at k of the bytes cv (c1 or c2) of the     *)
(* region (conn + b, n), with the offset b + k folded; rule is one of the    *)
(* three lemmas above.                                                       *)

let S2N_KR_FIELD_TAC rule cv b n k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = cv &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),_),Var("s0",_)) -> true | _ -> false)
    then
      let th1 = SPECL [`conn:int64`; b; n; cv; k; `s0:armstate`] rule in
      let ant = lhand(concl th1) in
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (MP th1 (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(rand ant))))))
    else NO_TAC);;

let S2N_KR_C1_TAC rule k = S2N_KR_FIELD_TAC rule `c1:num` `4` `900` k;;
let S2N_KR_C2_TAC rule k = S2N_KR_FIELD_TAC rule `c2:num` `912` `3368` k;;

(* ------------------------------------------------------------------------- *)
(* The end of the lemmas: the callee's theorem is run as one step, and the   *)
(* result and the byte are those of its postcondition.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_END_TAC =
  ARM_BIGSTEP_TAC S2N_KR_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* s2n_check_ecdhe.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_CHECK_ECDHE = prove
 (`!pc tga tlsb ea el ev cs csv conn c1 c2 xa xl xv.
     s2n_kex_supported_callback_contract_gcc13_O2
      (word(pc + s2n_check_ecdhe)) 512 pc tga tlsb ea el ev cs csv conn
      c1 c2 xa xl xv (word 0)
      (if (word(c1 DIV 2 EXP (8 * 596)):int64) = word 0
       then word 0 else word 1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_kex_supported_callback_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_KR_C1_TAC S2N_KR_REGION64 `596` THEN
  MP_TAC(SPECL [`cs:int64`; `conn:int64`; `out:int64`;
    `word(c1 DIV 2 EXP (8 * 596)):int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] S2N_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  S2N_KR_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_check_tls13, from the theorem of s2n_check_tls13_fields_spec.ml: the  *)
(* protocol version of the connection from the actual version at 163 (159 in *)
(* c1), the mode at 92 (88) and the client and server versions at 161 and    *)
(* 162 (157 and 158).                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_CHECK_TLS13 = prove
 (`!pc tga tlsb ea el ev cs csv conn c1 c2 xa xl xv.
     s2n_kex_supported_callback_contract_gcc13_O2
      (word(pc + s2n_check_tls13)) 512 pc tga tlsb ea el ev cs csv conn
      c1 c2 xa xl xv (word 0)
      (if S2N_TLS12 <
          val(s2n_connection_protocol_version_gcc13_O2
               (word(c1 DIV 2 EXP (8 * 159))) (word(c1 DIV 2 EXP (8 * 88)))
               (word(c1 DIV 2 EXP (8 * 157))) (word(c1 DIV 2 EXP (8 * 158))))
       then word 1 else word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_kex_supported_callback_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_KR_C1_TAC S2N_KR_REGION8 `159` THEN
  S2N_KR_C1_TAC S2N_KR_REGION32 `88` THEN
  S2N_KR_C1_TAC S2N_KR_REGION8 `157` THEN
  S2N_KR_C1_TAC S2N_KR_REGION8 `158` THEN
  MP_TAC(SPECL [`conn:int64`; `out:int64`;
    `word(c1 DIV 2 EXP (8 * 159)):byte`;
    `word(c1 DIV 2 EXP (8 * 88)):int32`;
    `word(c1 DIV 2 EXP (8 * 157)):byte`;
    `word(c1 DIV 2 EXP (8 * 158)):byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] S2N_CHECK_TLS13_FIELDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  S2N_KR_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_kex_configure_noop for the configure_connection contract: result 0.   *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_KEX_CONFIGURE_NOOP = prove
 (`!pc tga tlsb ea el ev cs csv conn c1 c2 xa xl xv.
     s2n_kex_configure_callback_contract_gcc13_O2
      (word(pc + s2n_kex_configure_noop)) 512 pc tga tlsb ea el ev cs csv
      conn c1 c2 xa xl xv (word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_kex_configure_callback_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`; `returnaddress:int64`]
   S2N_KEX_CONFIGURE_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  S2N_KR_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* A region r contained in (xa,xl) is apart from what (xa,xl) is apart from. *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_ENV_GEN_TAC (xa,xl) rgn =
  SUBGOAL_THEN
   (subst [rgn,`r:int64#num`; xa,`xa:int64`; xl,`xl:num`]
     `!a:int64 m. nonoverlapping (a,m) (xa:int64,xl:num)
                  ==> nonoverlapping (a,m) (r:int64#num)`)
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; xa; xl] THEN
    ASM_REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0;
                    ADD_CLAUSES; LE_REFL];
    ALL_TAC];;

(* for the region (xa,xl) of the contracts of the kex callbacks, and for the *)
(* environment (ea,el)                                                       *)

let S2N_KR_ENV_TAC = S2N_KR_ENV_GEN_TAC (`xa:int64`,`xl:num`);;
let S2N_KR_ENVE_TAC = S2N_KR_ENV_GEN_TAC (`ea:int64`,`el:num`);;

(* ------------------------------------------------------------------------- *)
(* s2n_check_dhe: the pointer config at 8 of the connection (4 in c1) is     *)
(* NULL (the error S2N_ERR_NULL, result -1), or the pointer dh at config + 8 *)
(* decides the byte, with the result 0.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_CHECK_DHE = prove
 (`!pc tga tlsb ea el ev cs csv conn c1 c2 xa xl xv config dh.
     word(c1 DIV 2 EXP (8 * 4)) = (config:int64) /\
     (~(config = word 0)
      ==> contained (word_add config (word s2n_config__dhparams),8) (xa,xl) /\
          (!s. read (memory :> bytes(xa,xl)) s = xv
               ==> read (memory :> bytes64(word_add config
                     (word s2n_config__dhparams))) s = dh))
     ==> s2n_kex_supported_callback_contract_gcc13_O2
          (word(pc + s2n_check_dhe)) 512 pc tga tlsb ea el ev cs csv conn
          c1 c2 xa xl xv
          (if config = word 0 then word 0xffffffff else word 0)
          (if dh = word 0 then word 0 else word 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eqc") (LABEL_TAC "env")) THEN
  REWRITE_TAC[s2n_kex_supported_callback_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_KR_C1_TAC S2N_KR_REGION64 `4` THEN
  REMOVE_THEN "eqc" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ASM_CASES_TAC `config:int64 = word 0` THENL
   [MP_TAC(SPECL [`cs:int64`; `conn:int64`; `out:int64`; `config:int64`;
      `dh:int64`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
      S2N_CHECK_DHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
    ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    SOME_FLAGS; MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    S2N_KR_END_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "env" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `s0:armstate`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  S2N_KR_ENV_TAC `(word_add config (word s2n_config__dhparams):int64,8)` THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word 512),512)
      (word_add config (word s2n_config__dhparams):int64,8)`
  ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
  THEN
  MP_TAC(SPECL [`cs:int64`; `conn:int64`; `out:int64`; `config:int64`;
    `dh:int64`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
    S2N_CHECK_DHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  S2N_KR_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_check_rsa_key: the certificate of type 0 that the connection has      *)
(* (the flags ex and wc, the pointers em and wm, and the default pointer dc  *)
(* of the configuration config), by the theorem of the function.             *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_CHECK_RSA_KEY = prove
 (`!pc tga tlsb ea el ev cs csv conn c1 c2 xa xl xv ex wc em wm config dc.
     word(c2 DIV 2 EXP (8 * 592)) = (ex:byte) /\
     word(c2 DIV 2 EXP (8 * 593)) = (wc:byte) /\
     word(c2 DIV 2 EXP (8 * 528)) = (em:int64) /\
     word(c2 DIV 2 EXP (8 * 560)) = (wm:int64) /\
     word(c1 DIV 2 EXP (8 * 4)) = (config:int64) /\
     contained (word_add config (word s2n_config__default_certs_by_type),8)
               (xa,xl) /\
     (!s. read (memory :> bytes(xa,xl)) s = xv
          ==> read (memory :> bytes64(word_add config
                (word s2n_config__default_certs_by_type))) s = dc)
     ==> s2n_kex_supported_callback_contract_gcc13_O2
          (word(pc + s2n_check_rsa_key)) 512 pc tga tlsb ea el ev cs csv conn
          c1 c2 xa xl xv (word 0)
          (if s2n_compatible_cert_gcc13_O2 ex wc em wm dc = word 0
           then word 0 else word 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let eqs = CONJUNCTS th in
    let env = last eqs in
    let cont = last(butlast eqs) in
    MAP_EVERY (fun (i,th) -> LABEL_TAC ("e"^string_of_int i) th)
      (zip (1--5) (butlast(butlast eqs))) THEN
    ASSUME_TAC cont THEN LABEL_TAC "env" env) THEN
  REWRITE_TAC[s2n_kex_supported_callback_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_KR_C2_TAC S2N_KR_REGION8 `592` THEN
  S2N_KR_C2_TAC S2N_KR_REGION8 `593` THEN
  S2N_KR_C2_TAC S2N_KR_REGION64 `528` THEN
  S2N_KR_C2_TAC S2N_KR_REGION64 `560` THEN
  S2N_KR_C1_TAC S2N_KR_REGION64 `4` THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]))) ["e1"; "e2"; "e3"; "e4"; "e5"] THEN
  REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  S2N_KR_ENV_TAC
   `(word_add config (word s2n_config__default_certs_by_type):int64,8)` THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word 512),512)
      (word_add config (word s2n_config__default_certs_by_type):int64,8)`
  ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
  THEN
  MP_TAC(SPECL [`cs:int64`; `conn:int64`; `out:int64`; `ex:byte`; `wc:byte`;
    `em:int64`; `wm:int64`; `config:int64`; `dc:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
    S2N_CHECK_RSA_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  S2N_KR_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The if_missing callbacks. The 4 bytes of a region as its 32-bit word, and *)
(* the fact at s0 about the field at k of the bytes cc of the connection.    *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_BYTES4 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,4)) s = val(read (memory :> bytes32 a) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_KR_CC_TAC rule k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cc:num` &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),_),Var("s0",_)) -> true | _ -> false)
    then
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       k; `s0:armstate`] rule in
      let ant = lhand(concl th1) in
      ASSUME_TAC(MP th1 (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(rand ant)))))
    else NO_TAC);;

(* The end of the lemmas for the contract: as S2N_KR_END_TAC, with the      *)
(* region of 4 bytes at conn as its word.                                    *)

let S2N_KR_IM_END_TAC =
  ARM_BIGSTEP_TAC S2N_KR_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ONCE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[S2N_KR_BYTES4] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* s2n_extension_error_if_missing: failure, for any region, unchanged.       *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_EXTENSION_ERROR_IF_MISSING = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc wa wl cw.
     s2n_extension_is_missing_if_missing_contract_gcc13_O2
      (word(pc + s2n_extension_error_if_missing)) 256 pc
      tga mmf msf tlsb ea el ev conn cc wa wl cw F cw
      S2N_ERR_MISSING_EXTENSION`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_EXTENSION_ERROR_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  S2N_KR_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_renegotiation_if_missing: the region is the first word of the  *)
(* connection.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_CLIENT_RENEGOTIATION_IF_MISSING = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw ut.
     contained (word(pc + data_s2n_in_unit_test_value),1) (ea,el) /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes8
                     (word(pc + data_s2n_in_unit_test_value))) s = ut)
     ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
          (word(pc + s2n_client_renegotiation_if_missing)) 256 pc
          tga mmf msf tlsb ea el ev conn cc conn 4 cw
          (~bit s2n_connection__handshake__renegotiation_bit
             (word(cc DIV 2 EXP (8 * s2n_connection__handshake__renegotiation))
              :byte))
          (if bit s2n_connection__handshake__renegotiation_bit
                (word(cc DIV 2 EXP
                       (8 * s2n_connection__handshake__renegotiation))
                 :byte)
           then cw else val(word_and (word cw:int32) (word 0xfffffff7)))
          (if ~bit 0 ut then S2N_ERR_NOT_IN_UNIT_TEST
           else if bit 3 (word cw:int32) then S2N_ERR_MISSING_EXTENSION
           else S2N_ERR_NO_RENEGOTIATION)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "env"))
  THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  S2N_KR_ENVE_TAC `(word(pc + data_s2n_in_unit_test_value):int64,1)` THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word 256),256)
      (word(pc + data_s2n_in_unit_test_value):int64,1)`
  ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KR_CC_TAC S2N_KR_READ_BYTES8
   `s2n_connection__handshake__renegotiation:num` THEN
  SUBGOAL_THEN `read (memory :> bytes32 conn) s0 = word cw:int32`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_KR_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `word cw:int32`;
    `word(cc DIV 2 EXP (8 * s2n_connection__handshake__renegotiation)):byte`;
    `ut:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `bit s2n_connection__handshake__renegotiation_bit
      (word(cc DIV 2 EXP (8 * s2n_connection__handshake__renegotiation))
       :byte)` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ASM_CASES_TAC [`bit 0 (ut:byte)`; `bit 3 (word cw:int32)`] THEN
  ASM_REWRITE_TAC[] THEN S2N_KR_IM_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The recv callbacks. s2n_client_sct_list_recv: the field ct_level_requested*)
(* becomes 1, for any data.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_CLIENT_SCT_LIST_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw d err.
     s2n_extension_recv_recv_contract_gcc13_O2
      (word(pc + s2n_client_sct_list_recv)) 512 pc tga mmf msf tlsb ea el ev
      conn cc (word_add conn (word s2n_connection__ct_level_requested)) 4 cw
      d T 1 err`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `pc:num`;
    `returnaddress:int64`]
   S2N_CLIENT_SCT_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  S2N_KR_IM_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_npn_recv: the flag npn_negotiated (bit 16 of the first word of *)
(* the connection) is set if the list of protocols is not empty, the flags   *)
(* of the configuration have bit 14, the handshake is not a renegotiation    *)
(* and no protocol is selected. The configuration (not NULL) is read outside *)
(* the connection, the flags word cfgw at config and, if the connection has  *)
(* no list of protocols of its own (its size osize is 0), the blob of the    *)
(* list at 56 (the data pointer bdata and the 32-bit size bsz at 64): the    *)
(* lemma takes them from the environment (ea,el), which must contain them    *)
(* and whose contents ev must fix them.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_REGION_BOUND_TAC v n =
  let nt = mk_small_numeral n and mt = mk_small_numeral(8 * n) in
  let bnd = subst [mt,`m:num`] `2 EXP m` in
  SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,v),bnd))
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = v
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC(ARITH_RULE
     (subst [nt,`n:num`; mt,`m:num`]
        `x < 2 EXP (8 * n) ==> x < 2 EXP m`)) THEN
    REWRITE_TAC[READ_BYTES_BOUND];
    ALL_TAC];;

let S2N_KR_CLIENT_NPN_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw d err osize config bdata bsz
    cfgw.
     word(cc DIV 2 EXP
           (8 * s2n_connection__application_protocols_overridden__size)) =
     (osize:int32) /\
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = (config:int64) /\
     ~(config = word 0) /\
     contained (config,4) (ea,el) /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes32 config) s = (cfgw:int32)) /\
     (osize = word 0
      ==> contained (word_add config (word 56),12) (ea,el) /\
          (!s. read (memory :> bytes(ea,el)) s = ev
               ==> read (memory :> bytes64(word_add config (word 56))) s =
                   (bdata:int64) /\
                   read (memory :> bytes32(word_add config (word 64))) s =
                   (bsz:int32))) /\
     (~(osize = word 0)
      ==> word(cc DIV 2 EXP
                (8 * s2n_connection__application_protocols_overridden)) =
          bdata)
     ==> s2n_extension_recv_recv_contract_gcc13_O2
          (word(pc + s2n_client_npn_recv)) 512 pc tga mmf msf tlsb ea el ev
          conn cc conn 4 cw d T
          (if s2n_client_npn_recv_should_gcc13_O2 osize config bdata bsz /\
              bit 14 cfgw /\
              ~bit s2n_connection__handshake__renegotiation_bit
                 (word(cc DIV 2 EXP
                        (8 * s2n_connection__handshake__renegotiation)):byte)
              /\
              (word(cc DIV 2 EXP (8 * s2n_connection__application_protocol))
               :byte) = word 0
           then val(word_or (word cw:int32) (word 0x10000)) else cw)
          err`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [h1;h2;h3;h4;h5;h6;h7] ->
        LABEL_TAC "e1" h1 THEN LABEL_TAC "e2" h2 THEN ASSUME_TAC h3 THEN
        LABEL_TAC "c1" h4 THEN LABEL_TAC "v1" h5 THEN LABEL_TAC "c2" h6 THEN
        LABEL_TAC "e3" h7
    | _ -> failwith "S2N_KR_CLIENT_NPN_RECV") THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata':int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  S2N_KR_ENVE_TAC `(config:int64,4)` THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word 512),512) (config:int64,4) /\
    nonoverlapping (tlsb:int64,libs2n_tls_size) (config:int64,4)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KR_CC_TAC S2N_KR_READ_BYTES32
   `s2n_connection__application_protocols_overridden__size:num` THEN
  S2N_KR_CC_TAC S2N_KR_READ_BYTES64 `s2n_connection__config:num` THEN
  S2N_KR_CC_TAC S2N_KR_READ_BYTES8
   `s2n_connection__handshake__renegotiation:num` THEN
  S2N_KR_CC_TAC S2N_KR_READ_BYTES8
   `s2n_connection__application_protocol:num` THEN
  SUBGOAL_THEN `read (memory :> bytes32 conn) s0 = word cw:int32`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_KR_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  S2N_KR_REGION_BOUND_TAC `cw:num` 4 THEN
  REMOVE_THEN "e1" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  REMOVE_THEN "e2" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  REMOVE_THEN "v1" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  let common =
    MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `osize:int32`;
      `config:int64`; `bdata:int64`; `bsz:int32`; `cfgw:int32`;
      `word(cc DIV 2 EXP (8 * s2n_connection__handshake__renegotiation)):byte`;
      `word(cc DIV 2 EXP (8 * s2n_connection__application_protocol)):byte`;
      `word cw:int32`; `pc:num`; `returnaddress:int64`;
      `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`]
     S2N_CLIENT_NPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
    ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    SOME_FLAGS; MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS] THEN
    (ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN REPEAT CONJ_TAC THEN
       NONOVERLAPPING_TAC;
       ALL_TAC])
  and fin osz =
    ASM_CASES_TAC
     (subst [osz,`osize:int32`]
      `s2n_client_npn_recv_should_gcc13_O2 osize config bdata bsz /\
       bit 14 (cfgw:int32) /\
       ~bit s2n_connection__handshake__renegotiation_bit
          (word(cc DIV 2 EXP (8 * s2n_connection__handshake__renegotiation))
           :byte) /\
       (word(cc DIV 2 EXP (8 * s2n_connection__application_protocol):num)
        :byte) = word 0`) THEN
    ASM_REWRITE_TAC[] THEN S2N_KR_IM_END_TAC THEN
    TRY(ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]) in
  ASM_CASES_TAC `osize:int32 = word 0` THENL
   [REMOVE_THEN "c2" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `s0:armstate`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    S2N_KR_ENVE_TAC `(word_add config (word 56):int64,12)` THEN
    SUBGOAL_THEN
     `nonoverlapping (word_sub stackpointer (word 512),512)
        (word_add config (word 56):int64,12) /\
      nonoverlapping (tlsb:int64,libs2n_tls_size)
        (word_add config (word 56):int64,12)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    common THEN fin `word 0:int32`;
    REMOVE_THEN "e3" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    S2N_KR_CC_TAC S2N_KR_READ_BYTES64
     `s2n_connection__application_protocols_overridden:num` THEN
    common THEN fin `osize:int32`]);;

(* ------------------------------------------------------------------------- *)
(* Byte lists in memory: the length, a sublist, the first byte, and the      *)
(* bytes of the finished message of the client in the bytes of the           *)
(* connection.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_SPLIT3 = prove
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

let S2N_KR_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_KR_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_KR_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_KR_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_KR_SPLIT3) THEN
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
  REWRITE_TAC[S2N_KR_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_KR_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_KR_READ8 = prove
 (`!(a:int64) m l s.
     read (memory :> bytelist(a,m)) s = l /\ 0 < m
     ==> read (memory :> bytes8 a) s = HD l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?h t. l = CONS (h:byte) t` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `l:byte list` list_CASES) THEN STRIP_TAC THEN
    ASM_MESON_TAC[LENGTH; LT_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[HD] THEN
  REWRITE_TAC[GSYM VAL_EQ; GSYM READ_MEMORY_BYTES_BYTES8] THEN
  SUBGOAL_THEN `read (memory :> bytes(a:int64,1)) s =
                read (memory :> bytes(a,m)) s MOD 2 EXP (8 * 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[num_of_bytelist]] THEN
  REWRITE_TAC[MULT_CLAUSES; EXP_1; ARITH_RULE `2 EXP 8 = 256`] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_KR_FINISHED = prove
 (`!(conn:int64) cc n s.
     read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
     n <= 2303
     ==> read (memory :> bytelist(word_add conn (word 1977),n)) s =
         s2n_client_renegotiation_recv_finished_gcc13_O2 cc n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_client_renegotiation_recv_finished_gcc13_O2] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word 1977),n)) s =
    (cc DIV 2 EXP (8 * 1977)) MOD 2 EXP (8 * n)`
  (MP_TAC o REWRITE_RULE[READ_BYTES_EQ_BYTELIST]) THENL
   [FIRST_X_ASSUM(fun th ->
      if rand(concl th) = `cc:num` then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
    SUBGOAL_THEN `MIN (s2n_connection_size - 1977) n = n`
    (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_renegotiation_recv: the callback of the extension for the      *)
(* renegotiation_info of a ClientHello, with the first 4 bytes of the        *)
(* connection (the word of flags) as the region of the contract.             *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_CLIENT_RENEGOTIATION_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw d ut rnb flen.
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__renegotiation)) =
     (rnb:byte) /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__finished_len)) =
     (flen:byte) /\
     ~(word_add conn (word 1977):int64 = word 0) /\
     contained (word(pc + data_s2n_in_unit_test_value):int64,1) (ea,el) /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes8
                     (word(pc + data_s2n_in_unit_test_value))) s = (ut:byte))
     ==> s2n_extension_recv_recv_contract_gcc13_O2
          (word(pc + s2n_client_renegotiation_recv)) 512 pc tga mmf msf tlsb
          ea el ev conn cc conn 4 cw d
          (FST(s2n_client_renegotiation_recv_result_gcc13_O2 rnb flen
                (word cw) ut
                (s2n_client_renegotiation_recv_finished_gcc13_O2 cc
                  (val flen)) d))
          (val(s2n_client_renegotiation_recv_word_gcc13_O2 rnb (word cw) d))
          (SND(s2n_client_renegotiation_recv_result_gcc13_O2 rnb flen
                (word cw) ut
                (s2n_client_renegotiation_recv_finished_gcc13_O2 cc
                  (val flen)) d))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [h1;h2;h3;h4;h5] ->
        LABEL_TAC "e1" h1 THEN LABEL_TAC "e2" h2 THEN ASSUME_TAC h3 THEN
        LABEL_TAC "c1" h4 THEN LABEL_TAC "v1" h5
    | _ -> failwith "S2N_KR_CLIENT_RENEGOTIATION_RECV") THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  S2N_KR_ENVE_TAC `(word(pc + data_s2n_in_unit_test_value):int64,1)` THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word 512),512)
      (word(pc + data_s2n_in_unit_test_value):int64,1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_KR_CC_TAC S2N_KR_READ_BYTES8
   `s2n_connection__handshake__renegotiation:num` THEN
  S2N_KR_CC_TAC S2N_KR_READ_BYTES8
   `s2n_connection__handshake__finished_len:num` THEN
  SUBGOAL_THEN `read (memory :> bytes32 conn) s0 = word cw:int32`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_KR_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  S2N_KR_REGION_BOUND_TAC `cw:num` 4 THEN
  REMOVE_THEN "e1" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  REMOVE_THEN "e2" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  REMOVE_THEN "v1" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the length of the data and the cursors *)
  let lenfact =
    FIRST_ASSUM(fun th ->
      if rand(concl th) = `d:byte list`
      then MP_TAC(MATCH_MP S2N_KR_BYTELIST_LENGTH th) else NO_TAC) in
  SUBGOAL_THEN
   `(val(wc:int32) < val(rc:int32) + 1 <=> LENGTH(d:byte list) < 1) /\
    (val wc = val rc + 1 <=> LENGTH d = 1) /\
    (val wc < val rc + 1 + val(flen:byte) <=> LENGTH d < 1 + val flen) /\
    (val wc = val rc + 1 + val flen <=> LENGTH d = 1 + val flen)`
  STRIP_ASSUME_TAC THENL
   [lenfact THEN
    UNDISCH_TAC `val(rc:int32) <= val(wc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(flen:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `flen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  let common =
    MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `bdata:int64`;
      `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`; `word cw:int32`;
      `rnb:byte`; `flen:byte`; `ut:byte`;
      `read (memory :> bytes8(word_add bdata (word(val(rc:int32))))) s0:byte`;
      `SUB_LIST(1,val(flen:byte)) (d:byte list)`;
      `s2n_client_renegotiation_recv_finished_gcc13_O2 cc (val(flen:byte))`;
      `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
      `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
     S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
    ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    SOME_FLAGS; MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; LT_REFL;
                    s2n_client_renegotiation_recv_result_gcc13_O2;
                    s2n_client_renegotiation_recv_word_gcc13_O2;
                    FST; SND] THEN
    (ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN REPEAT CONJ_TAC THEN
       NONOVERLAPPING_TAC;
       ALL_TAC]) THEN
    S2N_KR_IM_END_TAC THEN
    TRY(ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]) in
  (* a case on an equation: the positive case as a boolean rewrite, so    *)
  (* that the term on the left side is not replaced                        *)
  let lcase t pos neg =
    ASM_CASES_TAC t THENL
     [FIRST_X_ASSUM(ASSUME_TAC o EQT_INTRO) THEN pos; neg] in
  (* the first byte of the data, when there is one *)
  let hdfact =
    SUBGOAL_THEN
     `read (memory :> bytes8(word_add bdata (word(val(rc:int32))))) s0 =
      HD(d:byte list)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
        `val(wc:int32) - val(rc:int32)`; `d:byte list`; `s0:armstate`]
        S2N_KR_READ8) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        lenfact THEN
        UNDISCH_TAC `~(LENGTH(d:byte list) < 1)` THEN ARITH_TAC;
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] in
  (* the bytes that are compared, when the data are long enough *)
  let lfacts =
    SUBGOAL_THEN
     `read (memory :> bytelist(word_add bdata (word(val(rc:int32) + 1)),
                               val(flen:byte))) s0 =
      SUB_LIST(1,val flen) (d:byte list)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
        `val(wc:int32) - val(rc:int32)`; `d:byte list`; `1`;
        `val(flen:byte)`; `s0:armstate`] S2N_KR_BYTELIST_SUB) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        lenfact THEN
        UNDISCH_TAC `~(LENGTH(d:byte list) < 1 + val(flen:byte))` THEN
        ARITH_TAC;
        REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytelist(word_add conn (word 1977),val(flen:byte)))
           s0 =
      s2n_client_renegotiation_recv_finished_gcc13_O2 cc (val flen)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KR_FINISHED THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(flen:byte) < 256` THEN ARITH_TAC;
      ALL_TAC] in
  ASM_CASES_TAC `LENGTH(d:byte list) < 1` THENL
   [SUBGOAL_THEN `~(LENGTH(d:byte list) = 1)` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(d:byte list) < 1` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `bit s2n_connection__handshake__renegotiation_bit
                    (rnb:byte)` THENL
     [ASM_CASES_TAC `bit 0 (ut:byte)` THENL
       [ASM_CASES_TAC `bit 3 (word cw:int32)` THENL
         [ASM_CASES_TAC `flen:byte = word 0` THENL
           [common; common];
          common];
        common];
      common];
    hdfact THEN
    ASM_CASES_TAC `bit s2n_connection__handshake__renegotiation_bit
                    (rnb:byte)` THENL
     [ASM_CASES_TAC `bit 0 (ut:byte)` THENL
       [ASM_CASES_TAC `bit 3 (word cw:int32)` THENL
         [ASM_CASES_TAC `flen:byte = word 0` THENL
           [common;
            ASM_CASES_TAC `HD(d:byte list) = flen` THENL
             [ASM_CASES_TAC
               `LENGTH(d:byte list) < 1 + val(flen:byte)` THENL
               [common;
                lfacts THEN
                lcase
                 `SUB_LIST(1,val(flen:byte)) (d:byte list) =
                  s2n_client_renegotiation_recv_finished_gcc13_O2 cc
                   (val flen)`
                 (lcase `LENGTH(d:byte list) = 1 + val(flen:byte)`
                   common common)
                 common];
              common]];
          common];
        common];
      lcase `LENGTH(d:byte list) = 1`
       (ASM_CASES_TAC `HD(d:byte list) = word 0` THENL [common; common])
       common]]);;

(* ------------------------------------------------------------------------- *)
(* The premise of the lemma for s2n_client_renegotiation_recv about the      *)
(* address of the finished message of the client in a connection that does   *)
(* not reach the end of the address space.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KR_CONN_1977_NONZERO = prove
 (`!conn:int64.
     val conn + s2n_connection_size <= 2 EXP 64
     ==> ~(word_add conn (word 1977) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `1977 MOD 2 EXP 64 = 1977 /\
                (val(conn:int64) + 1977) MOD 2 EXP 64 = val conn + 1977`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ARITH_TAC]);;
