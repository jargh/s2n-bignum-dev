(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_x509_validator_init_spec.ml: a split on the   *)
(* trust store pointer being NULL (the error report), the stores of the      *)
(* first fields, a split on the AWS-LC store of the trust store, the call of *)
(* X509_STORE_CTX_new through the PLT with a split on its result (the error  *)
(* report for NULL), and the call of OPENSSL_sk_new_null with the stores of  *)
(* the other fields. The stack region has the symbolic size sk + 32, handled *)
(* as in s2n_evp_hash_new_proof.ml (the frame tactics are copies of those    *)
(* there).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_X509_VALIDATOR_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_x509_validator_init"; "plt_tls_get_addr"; "plt_X509_STORE_CTX_new";
    "plt_OPENSSL_sk_new_null"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stack of the callee (ALLOC_CONTAINED_TAC).               *)
(* ------------------------------------------------------------------------- *)

let S2N_XVI_SUBSUMED_TAC =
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

let S2N_XVI_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_XVI_SUBSUMED_TAC;;

let S2N_X509_VALIDATOR_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_X509_VALIDATOR_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_X509_VALIDATOR_INIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let ctxnew k =
    ARM_STEPS_TAC ex [k] THEN S2N_PLT_TAC ex k THEN
    S2N_CALL_TAC "ctxnew" ex
     [`read (memory :> bytes(ka,kl)) s`; `read SP s`; `read X30 s`] (k + 5)
  and sknew k =
    ARM_STEPS_TAC ex [k] THEN S2N_PLT_TAC ex k THEN
    S2N_CALL_TAC "sknew" ex
     [`read (memory :> bytes(ka,kl)) s`; `read SP s`; `read X30 s`] (k + 5)
  and finish wits =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC wits THEN
      RULE_ASSUM_TAC(REWRITE_RULE[X509_FRAME_CONS0]) THEN
      ASM_REWRITE_TAC[X509_FRAME_CONS0] THEN CONV_TAC WORD_BLAST;
      S2N_XVI_FRAME_TAC] in
  MAP_EVERY X_GEN_TAC
   [`validator:int64`; `trust_store:int64`; `ocsp:byte`; `xs:int64`;
    `vt:num`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `cnf:int64`; `snf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `xv:num->int64->x509_obj option`; `xo:num->K`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let nwc,rest = CONJ_PAIR rest in
    let snc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "ctxnew" (REWRITE_RULE[x509_store_ctx_new_contract] nwc) THEN
    LABEL_TAC "sknew" (REWRITE_RULE[openssl_sk_new_null_contract] snc) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `trust_store:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
    [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
     CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
     ALL_TAC]) THENL
   [(* A NULL trust store: the error report *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN S2N_XVI_FRAME_TAC;
    ALL_TAC] THEN
  (* The first fields; ocsp is the low byte of X2 *)
  SUBGOAL_THEN `~(val(trust_store:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_X509_VALIDATOR_TAIL_SPLIT) THEN
  SUBGOAL_THEN `ocsp:byte = word_zx(x2:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `read (W2 :> bottom_16 :> bottom_8) s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                    READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--12) THEN
  ASM_CASES_TAC `xs:int64 = word 0` THENL
   [(* No AWS-LC store: no store context, then the stack *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `xs:int64 = word 0`)) THEN
    ARM_STEPS_TAC ex [13] THEN sknew 14 THEN ARM_STEPS_TAC ex (20--30) THEN
    finish [`word 0:int64`; `r:int64`; `m':num`];
    ALL_TAC] THEN
  (* The store context *)
  SUBGOAL_THEN `~(val(xs:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC ex [13] THEN ctxnew 14 THEN ARM_STEPS_TAC ex (20--21) THEN
  ASM_CASES_TAC `r:int64 = word 0` THENL
   [(* NULL: the error report *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `r:int64 = word 0`)) THEN
    S2N_PC_TAC[VAL_EQ_0] THEN run THEN
    finish [`word 0:int64`; `word 0:int64`; `m':num`];
    ALL_TAC] THEN
  (* A new store context, then the stack *)
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP th) THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN `~(val(r:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_PC_TAC[VAL_EQ_0] THEN sknew 22 THEN ARM_STEPS_TAC ex (28--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`r:int64`; `r':int64`; `m'':num`] THEN
    MP_TAC(ISPECL [`xv:num->int64->x509_obj option`; `xo:num->K`; `m:num`;
                   `m':num`; `m'':num`; `r:int64`; `r':int64`;
                   `X509_store_ctx`; `X509_cert_stack 0`] X509_FRAME_NEW2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_BLAST;
    S2N_XVI_FRAME_TAC]);;
