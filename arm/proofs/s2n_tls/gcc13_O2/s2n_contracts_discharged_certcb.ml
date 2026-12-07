(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contract hypotheses of committed specs discharged for concrete callees    *)
(* from the proved theorems of those callees (the callbacks of the           *)
(* Certificate message and the destroy_key functions of the ciphers).        *)
(*                                                                           *)
(* - The callbacks of the extension types of the list                        *)
(*   certificate_extensions (status_request and signed_certificate_          *)
(*   timestamp): the extended contracts of s2n_extension_send_spec.ml        *)
(*   (should_send, send and the error form of send) for                      *)
(*   s2n_cert_status_should_send, s2n_server_sct_list_should_send,           *)
(*   s2n_cert_status_send and s2n_server_sct_list_send. They read the        *)
(*   struct s2n_cert_chain_and_key that the pointer ck in the connection     *)
(*   (s2n_connection__handshake_params__our_chain_and_key, a field of the    *)
(*   bytes cc of the connection) points to, so the second region (xa,xl) of  *)
(*   the contracts, of fixed contents xv, must hold the fields that they     *)
(*   read: the lemmas say so in a guard (!s. read (xa,xl) s = xv ==> ...)    *)
(*   about the size of the OCSP response or of the list of timestamps (the   *)
(*   should_send callbacks, which do not read it for a ck that is NULL), and *)
(*   about the blob (its data pointer, its size and its bytes, contained in  *)
(*   the region) for the send callbacks, which do not test ck at all (the    *)
(*   region must hold the blob for any pointer, even NULL). The data are:    *)
(*   the CertificateStatus of the OCSP response ocsp for status_request (the *)
(*   bytes s2n_cert_status_data_gcc13_O2 ocsp of s2n_cert_status_send_       *)
(*   spec.ml, for fewer than 2 EXP 24 bytes), and the bytes of the list for  *)
(*   signed_certificate_timestamp; the error of the error form is            *)
(*   S2N_ERR_STUFFER_IS_FULL for both. The lemmas of the send callbacks      *)
(*   give both contracts, for a stuffer anywhere (ins).                      *)
(* - The contract s2n_cpw_destroy_key_contract_gcc13_O2 of the destroy_key   *)
(*   functions of the ciphers (s2n_crypto_parameters_wipe_spec.ml) for       *)
(*   s2n_stream_cipher_null_destroy_key (which returns 0 and changes         *)
(*   nothing) and, from their theorems, for                                  *)
(*   s2n_aead_cipher_aes_gcm_destroy_key and                                 *)
(*   s2n_aead_chacha20_poly1305_destroy_key (which clean up the AEAD         *)
(*   context of the key with EVP_AEAD_CTX_cleanup): the contract of that     *)
(*   AWS-LC function is a hypothesis of their lemmas (and, for AES-GCM,      *)
(*   whose theorem also covers a NULL key, which the contract excludes, that *)
(*   of __tls_get_addr, which that theorem needs).                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cert_status_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_sct_list_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cert_status_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_sct_list_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stream_cipher_null_destroy_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes_gcm_destroy_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_destroy_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_cert_status_should_send"; "s2n_server_sct_list_should_send";
   "s2n_cert_status_send"; "s2n_server_sct_list_send";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_connection__mode"; "s2n_connection__ct_level_requested";
   "S2N_SERVER"; "s2n_connection_size"; "S2N_ERR_STUFFER_IS_FULL";
   "s2n_cert_chain_and_key__ocsp_status";
   "s2n_cert_chain_and_key__ocsp_status__data";
   "s2n_cert_chain_and_key__ocsp_status__size";
   "s2n_cert_chain_and_key__sct_list";
   "s2n_cert_chain_and_key__sct_list__data";
   "s2n_cert_chain_and_key__sct_list__size";
   "s2n_stream_cipher_null_destroy_key";
   "s2n_aead_cipher_aes_gcm_destroy_key";
   "s2n_aead_chacha20_poly1305_destroy_key"];;

let S2N_CERTCB_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_cert_status_should_send"; "s2n_server_sct_list_should_send";
    "s2n_cert_status_send"; "s2n_server_sct_list_send"];;

(* ------------------------------------------------------------------------- *)
(* The words of a region with known contents (as S2N_CD1_READ_BYTES32 and    *)
(* S2N_CD1_READ_BYTES64 of s2n_contracts_discharged_1.ml), and the fact      *)
(* about the bytes cc of the connection at s0 for a field read.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CERTCB_READ_BYTES32 = prove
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

let S2N_CERTCB_READ_BYTES64 = prove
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

(* The fact about the bytes cc of the connection at s0, for a field read    *)

let S2N_CERTCB_FIELD_TAC rule k =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cc:num` then
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       k; `s0:armstate`] rule in
      let ant = lhand(concl th1) in
      ASSUME_TAC(MP th1 (CONJ th (EQT_ELIM(NUM_REDUCE_CONV(rand ant)))))
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_cert_status_should_send: the C bool that the pointer ck to the chain  *)
(* and key is not NULL and the size sz of its OCSP response, which the       *)
(* second region gives, is not 0.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CERTCB_CERT_STATUS_SHOULD_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv conn cc ck sz.
     word(cc DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     ck /\
     (~(ck = word 0)
      ==> !s. read (memory :> bytes(xa,xl)) s = xv
              ==> read (memory :> bytes32(word_add ck
                     (word s2n_cert_chain_and_key__ocsp_status__size))) s =
                  sz)
     ==> s2n_extension_send_should_send_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_should_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv conn cc
          (~(ck = word 0) /\ ~(sz = word 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_should_send_xcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_CERTCB_FIELD_TAC S2N_CERTCB_READ_BYTES64
   `s2n_connection__handshake_params__our_chain_and_key:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `word(cc DIV 2 EXP
   (8 * s2n_connection__handshake_params__our_chain_and_key)) = (ck:int64)`])
  THEN
  (* The size at s0 for a pointer that is not NULL (the guard)            *)
  SUBGOAL_THEN
   `~(ck:int64 = word 0)
    ==> read (memory :> bytes32(word_add ck
           (word s2n_cert_chain_and_key__ocsp_status__size))) s0 = sz`
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && is_forall(rand(concl th))
      then MP_TAC(SPEC `s0:armstate` (MP th (ASSUME `~(ck:int64 = word 0)`)))
      else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `ck:int64`; `sz:int32`; `pc:num`;
                `returnaddress:int64`]
   S2N_CERT_STATUS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC S2N_CERTCB_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* s2n_server_sct_list_should_send: the C bool of the mode of the connection *)
(* being S2N_SERVER, the level of certificate transparency that the client   *)
(* requested being 1, the pointer ck to the chain and key not being NULL and *)
(* the size sz of its list of timestamps, which the second region gives      *)
(* (for a server, a client that requested them and a ck that is not NULL),   *)
(* not being 0.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CERTCB_SERVER_SCT_LIST_SHOULD_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv conn cc mode ctl ck sz.
     word(cc DIV 2 EXP (8 * s2n_connection__mode)):int32 = mode /\
     word(cc DIV 2 EXP (8 * s2n_connection__ct_level_requested)):int32 =
     ctl /\
     word(cc DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     ck /\
     (mode = word S2N_SERVER /\ ctl = word 1 /\ ~(ck = word 0)
      ==> !s. read (memory :> bytes(xa,xl)) s = xv
              ==> read (memory :> bytes32(word_add ck
                     (word s2n_cert_chain_and_key__sct_list__size))) s = sz)
     ==> s2n_extension_send_should_send_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_should_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv conn cc
          (mode = word S2N_SERVER /\ ctl = word 1 /\ ~(ck = word 0) /\
           ~(sz = word 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_should_send_xcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_CERTCB_FIELD_TAC S2N_CERTCB_READ_BYTES32
   `s2n_connection__mode:num` THEN
  S2N_CERTCB_FIELD_TAC S2N_CERTCB_READ_BYTES32
   `s2n_connection__ct_level_requested:num` THEN
  S2N_CERTCB_FIELD_TAC S2N_CERTCB_READ_BYTES64
   `s2n_connection__handshake_params__our_chain_and_key:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `word(cc DIV 2 EXP (8 * s2n_connection__mode)) = (mode:int32)`;
    ASSUME `word(cc DIV 2 EXP (8 * s2n_connection__ct_level_requested)) =
            (ctl:int32)`;
    ASSUME `word(cc DIV 2 EXP
     (8 * s2n_connection__handshake_params__our_chain_and_key)) =
            (ck:int64)`]) THEN
  (* The size at s0 for a server, a request and a pointer that is not NULL  *)
  SUBGOAL_THEN
   `(mode:int32) = word S2N_SERVER /\ (ctl:int32) = word 1 /\
    ~(ck:int64 = word 0)
    ==> read (memory :> bytes32(word_add ck
           (word s2n_cert_chain_and_key__sct_list__size))) s0 = sz`
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && is_forall(rand(concl th))
      then MP_TAC(SPEC `s0:armstate` (MP th (ASSUME
        `(mode:int32) = word S2N_SERVER /\ (ctl:int32) = word 1 /\
         ~(ck:int64 = word 0)`)))
      else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `mode:int32`; `ctl:int32`; `ck:int64`;
                `sz:int32`; `pc:num`; `returnaddress:int64`]
   S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC S2N_CERTCB_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The send callbacks: the contracts of success and of failure for the data  *)
(* that they write, for a stuffer anywhere (ins: also handshake.io, as the   *)
(* lists pass it). The data come from the second region (xa,xl), which holds *)
(* the blob of the struct s2n_cert_chain_and_key at the pointer ck from the  *)
(* bytes cc of the connection: its data pointer od, its size sz (the length  *)
(* of the data) and the bytes. The blob and its bytes must be contained in   *)
(* the region (so that they are apart from what the callback writes), and    *)
(* the data pointer is not NULL for a blob that is not empty.                *)
(* ------------------------------------------------------------------------- *)

let S2N_CERTCB_NONOV_TAC =
  FIRST [NONOVERLAPPING_TAC;
         MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
         EXISTS_TAC `xa:int64,xl:num` THEN ASM_REWRITE_TAC[] THEN
         NONOVERLAPPING_TAC;
         ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
         MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
         EXISTS_TAC `xa:int64,xl:num` THEN ASM_REWRITE_TAC[] THEN
         NONOVERLAPPING_TAC];;

let S2N_CERTCB_SEND_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC];;

let S2N_CERTCB_SCT_LIST_SEND_PRE =
  ENSURES_INIT_TAC "s0" THEN
  S2N_CERTCB_FIELD_TAC S2N_CERTCB_READ_BYTES64
   `s2n_connection__handshake_params__our_chain_and_key:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `word(cc DIV 2 EXP
     (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
            (ck:int64)`]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && vfree_in `sct:byte list` (concl th)
    then MP_TAC(SPEC `s0:armstate` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(sct:byte list) = val(sz:int32)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `sct:byte list`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* The length of the data as the size, in the other assumptions too       *)
  FIRST_X_ASSUM(fun th ->
    if concl th = `LENGTH(sct:byte list) = val(sz:int32)` then
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC);;

let S2N_CERTCB_SCT_LIST_SEND_CALL =
  MP_TAC(SPECL [`conn:int64`; `out:int64`; `ck:int64`; `od:int64`;
                `sz:int32`; `sct:byte list`; `bdata:int64`; `bsize:int32`;
                `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
                `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
                `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_SERVER_SCT_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS];;

let S2N_CERTCB_SERVER_SCT_LIST_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc ck od sz sct.
     word(cc DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     ck /\
     ~(word_add ck (word s2n_cert_chain_and_key__sct_list) = word 0) /\
     (~(sct = []) ==> ~(od = word 0)) /\
     contained (word_add ck (word s2n_cert_chain_and_key__sct_list),12)
               (xa,xl) /\
     contained (od,val sz) (xa,xl) /\
     (!s. read (memory :> bytes(xa,xl)) s = xv
          ==> read (memory :> bytes64(word_add ck
                 (word s2n_cert_chain_and_key__sct_list__data))) s = od /\
              read (memory :> bytes32(word_add ck
                 (word s2n_cert_chain_and_key__sct_list__size))) s = sz /\
              read (memory :> bytelist(od,val sz)) s = sct)
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc sct /\
         s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc sct
          S2N_ERR_STUFFER_IS_FULL`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2;
              s2n_extension_send_send_error_xcontract_gcc13_O2] THEN
  CONJ_TAC THEN
  (S2N_CERTCB_SEND_INTRO_TAC THEN
   S2N_CERTCB_SCT_LIST_SEND_PRE THEN
   (* In the contract of success the bytes fit (the frame of the callee) *)
   TRY(SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + val(sz:int32))`
       ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
   S2N_CERTCB_SCT_LIST_SEND_CALL THEN
   (ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [S2N_CERTCB_NONOV_TAC;
             DISCH_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
             DISCH_TAC THEN ASM_ARITH_TAC;
             (* a data pointer that is NULL only for an empty list *)
             DISCH_TAC THEN
             FIRST_X_ASSUM(fun th ->
               if is_imp(concl th) &&
                  lhand(concl th) = `~(sct:byte list = [])`
               then MATCH_MP_TAC th else NO_TAC) THEN
             DISCH_THEN SUBST_ALL_TAC THEN
             FIRST_X_ASSUM(MP_TAC o check (fun th ->
               concl th = `~(sz:int32 = word 0)`)) THEN
             REWRITE_TAC[GSYM VAL_EQ_0] THEN
             RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC];
      ALL_TAC]) THEN
   ARM_BIGSTEP_TAC S2N_CERTCB_EXEC "s1" THEN
   S2N_FINAL_TAC THEN
   REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
               READ_ZEROTOP_32] THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV));;

(* ------------------------------------------------------------------------- *)
(* s2n_cert_status_send: the CertificateStatus structure of the OCSP         *)
(* response ocsp (the status type 1 and the response as a vector with a      *)
(* length of 3 bytes), for a response of fewer than 2 EXP 24 bytes.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CERTCB_CERT_STATUS_SEND_PRE =
  ENSURES_INIT_TAC "s0" THEN
  S2N_CERTCB_FIELD_TAC S2N_CERTCB_READ_BYTES64
   `s2n_connection__handshake_params__our_chain_and_key:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `word(cc DIV 2 EXP
     (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
            (ck:int64)`]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && vfree_in `ocsp:byte list` (concl th)
    then MP_TAC(SPEC `s0:armstate` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(ocsp:byte list) = val(sz:int32)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `ocsp:byte list`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* The length of the data as the size, in the other assumptions too       *)
  FIRST_X_ASSUM(fun th ->
    if concl th = `LENGTH(ocsp:byte list) = val(sz:int32)` then
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC);;

let S2N_CERTCB_CERT_STATUS_SEND_CALL =
  MP_TAC(SPECL [`conn:int64`; `out:int64`; `ck:int64`; `od:int64`;
                `sz:int32`; `ocsp:byte list`; `bdata:int64`; `bsize:int32`;
                `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
                `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
                `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CERT_STATUS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS];;

let S2N_CERTCB_CERT_STATUS_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc ck od sz ocsp.
     word(cc DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     ck /\
     ~(word_add ck (word s2n_cert_chain_and_key__ocsp_status) = word 0) /\
     val sz < 2 EXP 24 /\
     (~(ocsp = []) ==> ~(od = word 0)) /\
     contained (word_add ck (word s2n_cert_chain_and_key__ocsp_status),12)
               (xa,xl) /\
     contained (od,val sz) (xa,xl) /\
     (!s. read (memory :> bytes(xa,xl)) s = xv
          ==> read (memory :> bytes64(word_add ck
                 (word s2n_cert_chain_and_key__ocsp_status__data))) s = od /\
              read (memory :> bytes32(word_add ck
                 (word s2n_cert_chain_and_key__ocsp_status__size))) s = sz /\
              read (memory :> bytelist(od,val sz)) s = ocsp)
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc
          (s2n_cert_status_data_gcc13_O2 ocsp) /\
         s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc
          (s2n_cert_status_data_gcc13_O2 ocsp) S2N_ERR_STUFFER_IS_FULL`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2;
              s2n_extension_send_send_error_xcontract_gcc13_O2;
              LENGTH_S2N_CERT_STATUS_DATA] THEN
  CONJ_TAC THEN
  (S2N_CERTCB_SEND_INTRO_TAC THEN
   S2N_CERTCB_CERT_STATUS_SEND_PRE THEN
   SUBGOAL_THEN `~(2 EXP 24 <= val(sz:int32))` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
   (* In the contract of success the bytes fit (the frame of the callee) *)
   TRY(SUBGOAL_THEN
        `~(val(bsize:int32) < val(wc:int32) + 4 + val(sz:int32))`
       ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
   (* The first byte fits or not (it always does for the success)        *)
   ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN
   FIRST [MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC; ALL_TAC] THEN
   S2N_CERTCB_CERT_STATUS_SEND_CALL THEN
   (ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [S2N_CERTCB_NONOV_TAC;
             DISCH_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
             DISCH_TAC THEN ASM_ARITH_TAC;
             (* a data pointer that is NULL only for an empty response *)
             DISCH_TAC THEN
             FIRST_X_ASSUM(fun th ->
               if is_imp(concl th) &&
                  lhand(concl th) = `~(ocsp:byte list = [])`
               then MATCH_MP_TAC th else NO_TAC) THEN
             DISCH_THEN SUBST_ALL_TAC THEN
             FIRST_X_ASSUM(MP_TAC o check (fun th ->
               concl th = `~(sz:int32 = word 0)`)) THEN
             REWRITE_TAC[GSYM VAL_EQ_0] THEN
             RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC];
      ALL_TAC]) THEN
   ARM_BIGSTEP_TAC S2N_CERTCB_EXEC "s1" THEN
   S2N_FINAL_TAC THEN
   REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
               READ_ZEROTOP_32] THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV));;

(* ------------------------------------------------------------------------- *)
(* The destroy_key functions of the ciphers, for the contract of             *)
(* s2n_crypto_parameters_wipe_spec.ml. The decoder of AWS-LC's other objects *)
(* ko' has the type variable K of the theorems of the callees (it is L in    *)
(* the contract, which is generic in it).                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CERTCB_DK_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stream_cipher_null_destroy_key"];;

let S2N_CERTCB_NULL_DESTROY_KEY = prove
 (`!pc tga acf ccf sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko':num->K)
    tlsb ea el ev.
     s2n_cpw_destroy_key_contract_gcc13_O2
      (word(pc + s2n_stream_cipher_null_destroy_key)) pc tga acf ccf sk ka kl
      aeadv blkv cipv ko' tlsb ea el ev`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_cpw_destroy_key_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`key:int64`; `cc:int64`; `ac:int64`; `m:num`;
    `stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`; `returnaddress:int64`]
   S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC S2N_CERTCB_DK_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[AEAD_FRAME_REFL]);;

(* AES-GCM: the callee's stack window (sk + 16) is inside the contract's     *)
(* (sk + 32), its frame has the stack window and AWS-LC's region (ka,kl)     *)
(* for a key that is not NULL, and its result gives the AEAD context as      *)
(* one with no algorithm, whatever the other objects are (they are kept).    *)

let S2N_CERTCB_AES_GCM_DESTROY_KEY = prove
 (`!pc tga acf ccf sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko':num->K)
    tlsb ea el ev.
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_aead_ctx_cleanup_contract acf ea el ev sk ka kl aeadv blkv cipv ko'
     ==> s2n_cpw_destroy_key_contract_gcc13_O2
          (word(pc + s2n_aead_cipher_aes_gcm_destroy_key)) pc tga acf ccf sk
          ka kl aeadv blkv cipv ko' tlsb ea el ev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_cpw_destroy_key_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`key:int64`; `cc:int64`; `ac:int64`; `m:num`;
    `stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`key:int64`; `ac:int64`; `m:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `acf:int64`;
    `sk:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_AEAD_CIPHER_AES_GCM_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [(* The precondition of the contract gives that of the callee *)
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    (* The frame: the callee's window is inside the contract's *)
    SUBGOAL_THEN
     `word_sub stackpointer (word(sk + 16)):int64 =
      word_add (word_sub stackpointer (word(sk + 32))) (word 16)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC;
    (* The result 0, the context still an AEAD context, the cipher context
       of the key (not touched by the callee) still a context *)
    REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AEAD_FRAME_MONO THEN
      MAP_EVERY EXISTS_TAC [`{ac:int64}`; `({}:int64->bool)`;
                            `({}:int64->bool)`] THEN
      ASM_REWRITE_TAC[SUBSET_REFL; EMPTY_SUBSET];
      FIRST_ASSUM(MP_TAC o SPEC `cc:int64` o MATCH_MP AEAD_FRAME_OTHER o
        check (fun th -> can (term_match [] `aead_frame a b c d e f g h i`)
                              (concl th))) THEN
      REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[distinctness "option"]]]);;

(* ChaCha20-Poly1305: as AES-GCM, for a key that is not NULL (the contract   *)
(* asks for that; the function does not test it).                            *)

let S2N_CERTCB_CHACHA20_POLY1305_DESTROY_KEY = prove
 (`!pc tga acf ccf sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko':num->K)
    tlsb ea el ev.
     evp_aead_ctx_cleanup_contract acf ea el ev sk ka kl aeadv blkv cipv ko'
     ==> s2n_cpw_destroy_key_contract_gcc13_O2
          (word(pc + s2n_aead_chacha20_poly1305_destroy_key)) pc tga acf ccf
          sk ka kl aeadv blkv cipv ko' tlsb ea el ev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_cpw_destroy_key_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`key:int64`; `cc:int64`; `ac:int64`; `m:num`;
    `stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`key:int64`; `ac:int64`; `m:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `acf:int64`;
    `sk:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->K`; `ea:int64`; `el:num`; `ev:num`]
   S2N_AEAD_CHACHA20_POLY1305_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `word_sub stackpointer (word(sk + 16)):int64 =
      word_add (word_sub stackpointer (word(sk + 32))) (word 16)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC;
    REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AEAD_FRAME_MONO THEN
      MAP_EVERY EXISTS_TAC [`{ac:int64}`; `({}:int64->bool)`;
                            `({}:int64->bool)`] THEN
      ASM_REWRITE_TAC[SUBSET_REFL; EMPTY_SUBSET];
      FIRST_ASSUM(MP_TAC o SPEC `cc:int64` o MATCH_MP AEAD_FRAME_OTHER o
        check (fun th -> can (term_match [] `aead_frame a b c d e f g h i`)
                              (concl th))) THEN
      REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[distinctness "option"]]]);;
