(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13_spec.ml: the error    *)
(* reports for a NULL key or blob and a wrong size of the key, and otherwise *)
(* the calls of EVP_aead_aes_256_gcm_tls13 and EVP_AEAD_CTX_init through the *)
(* PLT, with their contracts, and the two cases of the result of             *)
(* EVP_AEAD_CTX_init, the second with the error report. The stack region has *)
(* the symbolic size sk + 32, handled as in s2n_evp_hash_reset_proof.ml (the *)
(* frame tactics are copies of those there); the changes of the objects of   *)
(* AWS-LC are composed from the definition of aead_frame.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_AEAD_CIPHER_AES256_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13"; "plt_tls_get_addr";
    "plt_EVP_aead_aes_256_gcm_tls13"; "plt_EVP_AEAD_CTX_init"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stacks of the callees (ALLOC_CONTAINED_TAC).             *)
(* ------------------------------------------------------------------------- *)

let S2N_AES256_DEC_TLS13_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_AES256_DEC_TLS13_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_AES256_DEC_TLS13_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The changes of AWS-LC's objects: an aead_frame goal from the aead_frame   *)
(* assumptions of the calls, by their definition.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_AES256_DEC_TLS13_AEAD_FRAME_TAC =
  let is_aead_frame tm =
    try fst(dest_const(fst(strip_comb tm))) = "aead_frame"
    with Failure _ -> false in
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_aead_frame o concl))) THEN
  REWRITE_TAC[aead_frame; IN_INSERT; NOT_IN_EMPTY; IN_UNION] THEN
  MESON_TAC[];;

(* The end of a path: the postcondition, with its existential, and the       *)
(* frame.                                                                    *)

let S2N_AES256_DEC_TLS13_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(CONJ_TAC THENL
       [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                    UNWIND_THM2] THEN
        ASM_REWRITE_TAC[] THEN S2N_AES256_DEC_TLS13_AEAD_FRAME_TAC;
        ALL_TAC]) THEN
  S2N_AES256_DEC_TLS13_FRAME_TAC;;

let S2N_AEAD_CIPHER_AES256_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_AEAD_CIPHER_AES256_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_AEAD_CIPHER_AES256_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  MAP_EVERY X_GEN_TAC
   [`key:int64`; `inb:int64`; `actx:int64`; `kdata:int64`; `ksize:int32`;
    `kb:byte list`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `agf:int64`; `itf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`; `aeads:num->int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let agc,rest = CONJ_PAIR rest in
    let inc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "aead" (REWRITE_RULE[evp_aead_contract] agc) THEN
    LABEL_TAC "init" (REWRITE_RULE[evp_aead_ctx_init_contract] inc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ASM_CASES_TAC `key:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL key *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN S2N_AES256_DEC_TLS13_END_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(key:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `inb:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL blob *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--6) THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 7 THEN
    ARM_STEPS_TAC ex (35--39) THEN S2N_AES256_DEC_TLS13_END_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(inb:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(key:int64 = word 0) /\ ~(inb:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ksize:int32 = word 32` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* A wrong size of the key *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--9) THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 10 THEN
    ARM_STEPS_TAC ex (38--42) THEN S2N_AES256_DEC_TLS13_END_TAC] THEN
  (* The calls of EVP_aead_aes_256_gcm_tls13 and EVP_AEAD_CTX_init *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ALLOC_STACK_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--11) THEN S2N_PLT_TAC ex 11 THEN
  S2N_CALL_TAC "aead" ex [`m:num`; `read SP s`; `read X30 s`] 16 THEN
  SUBGOAL_THEN
   `~((aeadv:num->int64->(num#byte list)option) m' actx = NONE)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `actx:int64` o MATCH_MP AEAD_FRAME_OTHER o
      check (fun th -> match concl th with
         Comb(_,Var("m'",_)) ->
           (try fst(dest_const(fst(strip_comb(concl th)))) = "aead_frame"
            with Failure _ -> false)
       | _ -> false)) THEN
    REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (17--23) THEN S2N_PLT_TAC ex 23 THEN
  S2N_CALL_TAC "init" ex
   [`actx:int64`; `6`; `kdata:int64`; `word 32:int64`; `kb:byte list`;
    `m':num`; `read SP s`; `read X30 s`] 28 THEN
  ASM_CASES_TAC `word_zx(r:int64):int32 = word 1` THENL
   [FIRST_X_ASSUM(fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP th) THEN ASSUME_TAC th);
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (29--32) THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THENL
   [(* Success *)
    ARM_STEPS_TAC ex (33--35) THEN S2N_AES256_DEC_TLS13_END_TAC;
    (* Failure: the error report *)
    S2N_ERROR_REPORT_TAC (ex,cs) 33 THEN
    ARM_STEPS_TAC ex (61--65) THEN S2N_AES256_DEC_TLS13_END_TAC]);;
