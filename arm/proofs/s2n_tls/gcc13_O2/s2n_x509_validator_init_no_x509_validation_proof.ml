(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_x509_validator_init_no_x509_validation_spec.ml: a split on the        *)
(* validator being NULL (the error report), and otherwise the                *)
(* stores of the fields around the call of OPENSSL_sk_new_null through the   *)
(* PLT with its contract. The three flags at 16 are stored as one 32-bit     *)
(* word, split into the fields by S2N_XVN_FLAGS. The stack region has the    *)
(* symbolic size sk + 32, handled as in s2n_evp_hash_new_proof.ml (the frame *)
(* tactics are copies of those there).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_no_x509_validation_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_x509_validator_init_no_x509_validation"; "plt_tls_get_addr";
    "plt_OPENSSL_sk_new_null"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stack of the callee (ALLOC_CONTAINED_TAC).               *)
(* ------------------------------------------------------------------------- *)

let S2N_XVN_SUBSUMED_TAC =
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

let S2N_XVN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_XVN_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The 32-bit word 0x70001 stored at offset 16: skip_cert_validation 1,      *)
(* check_stapled_ocsp 0 and max_chain_depth 7.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_XVN_FLAGS = prove
 (`!(a:int64) s.
     read (memory :> bytes32(word_add a (word 16))) s = word 458753
     ==> read (memory :> bytes8(word_add a (word 16))) s = word 1 /\
         read (memory :> bytes8(word_add a (word 17))) s = word 0 /\
         read (memory :> bytes16(word_add a (word 18))) s = word 7`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONV_RULE(READ_MEMORY_SPLIT_CONV 2)) THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC
   [`validator:int64`; `vt:num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `snf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `xv:num->int64->x509_obj option`; `xo:num->K`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              WORD_RULE `word_sub (word_add (x:int64) y) y = x`;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let snc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "sknew" (REWRITE_RULE[openssl_sk_new_null_contract] snc) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `validator:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
    [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
     CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
     ALL_TAC]) THENL
   [(* A NULL validator: the error report *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN S2N_XVN_FRAME_TAC;
    ALL_TAC] THEN
  (* The fields and the call of OPENSSL_sk_new_null *)
  SUBGOAL_THEN `~(val(validator:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_X509_VALIDATOR_TAIL_SPLIT) THEN
  ARM_STEPS_TAC ex (1--12) THEN S2N_PLT_TAC ex 12 THEN
  S2N_CALL_TAC "sknew" ex
   [`read (memory :> bytes(ka,kl)) s`; `read SP s`; `read X30 s`] 17 THEN
  ARM_STEPS_TAC ex (18--26) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_XVN_FLAGS) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`r:int64`; `m':num`] THEN ASM_REWRITE_TAC[];
    S2N_XVN_FRAME_TAC]);;
