(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_write_spec.ml: the iovec in the frame, *)
(* the call of s2n_record_writev through its contract (the corrected one,    *)
(* which the theorem of s2n_record_writev meets), and on its success the     *)
(* comparison of the number of bytes written with the size of the blob       *)
(* (split on whether the data fit in one record), with the error report of   *)
(* S2N_ERR_FRAGMENT_LENGTH_TOO_LARGE when they do not.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECORD_WRITE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_write"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: zero extensions of small numbers, the sign bit of the result of   *)
(* s2n_record_writev, the comparison of the size with that result, and the   *)
(* address of the iovec in the frame is not NULL.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RW_ZX_WORD = prove
 (`!n. n < 2 EXP 32 ==> word_zx(word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_RW_BIT31 = prove
 (`!n. n < 2 EXP 16 ==> ~bit 31 (word_zx (word n:int64):int32)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64; BIT_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n /\ n DIV 2 EXP 31 = 0`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; MATCH_MP_TAC DIV_LT] THEN
    UNDISCH_TAC `n < 2 EXP 16` THEN ARITH_TAC;
    ASM_REWRITE_TAC[ODD]]);;

let S2N_RW_CMP = prove
 (`!a b. a < 2 EXP 32 /\ b < 2 EXP 32
         ==> (val(word_sub (word_zx(word_zx(word a:int32):int64):int32)
                  (word_zx(word_zx(word_zx(word b:int64):int32):int64):int32))
              = 0 <=> a = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32; DIMINDEX_64; VAL_EQ_0;
              WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `a < 2 EXP 64 /\ b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [UNDISCH_TAC `a < 2 EXP 32`; UNDISCH_TAC `b < 2 EXP 32`]
    THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_RW_NONZERO = prove
 (`!(x:int64) n. 0 < n /\ nonoverlapping (x,n) (word 0,1) ==> ~(x = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[nonoverlapping_modulo; NOT_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[CONG_REFL] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A field x of the crypto parameters p (the sequence number at sa, the IV   *)
(* at ivp, the AEAD context pointer at keyp + 8: conjuncts of the contract)  *)
(* is apart from y if p is.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RW_FIELD_FACT x y =
  SUBGOAL_THEN
   (vsubst [x,`x:int64#num`; y,`y:int64#num`]
     `nonoverlapping (x:int64#num) (y:int64#num)`)
   ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(p:int64),s2n_crypto_parameters_size` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
             FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_RECORD_WRITE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let final =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    TRY(DISJ2_TAC THEN EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `ct:byte`; `b:int64`; `bd:int64`;
    `data:byte list`; `odata:int64`; `osize:int32`; `orc:int32`;
    `owc:int32`; `sv:num`; `cv1:num`; `mx:num`;
    `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `cfl:int32`;
    `cfg:int64`; `ovr:int32`; `mfl:int16`; `htype:int32`; `mode:int32`;
    `spv:byte`; `ip:int64`; `cp:int64`; `spp:int64`; `p:int64`; `cs:int64`;
    `ra:int64`; `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`;
    `riv:byte`; `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`;
    `actx:int64`; `encf:int64`; `a:num`; `k:byte list`; `m:num`;
    `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let ctxth,rest2 = CONJ_PAIR
      (REWRITE_RULE[s2n_record_write_writev_contract2_gcc13_O2] wvc) in
    let fieldsth,wvc' = CONJ_PAIR rest2 in
    let ctxparts = CONJUNCTS
      (REWRITE_RULE[s2n_record_write_writev_ctx2_gcc13_O2] ctxth) in
    let mxpos = el 0 ctxparts and mxbnd = el 1 ctxparts in
    let sl8 = find (fun th -> concl th = `sl = 8`) ctxparts in
    let fparts = CONJUNCTS
      (REWRITE_RULE[s2n_record_write_writev_fields2_gcc13_O2] fieldsth) in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC mxpos THEN ASSUME_TAC mxbnd THEN
    MAP_EVERY ASSUME_TAC [el 0 fparts; el 1 fparts; el 2 fparts] THEN
    LABEL_TAC "wv" wvc' THEN
    STRIP_ASSUME_TAC rest THEN SUBST_ALL_TAC sl8) THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  MAP_EVERY (S2N_RW_FIELD_FACT `(sa:int64),8`)
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`; `(b:int64),24`;
    `(word_sub (stackpointer:int64) (word 4144):int64),4144`] THEN
  MAP_EVERY (fun x -> S2N_RW_FIELD_FACT x
     `(word_sub (stackpointer:int64) (word 4144):int64),4144`)
   [`(ivp:int64),12`; `(word_add (keyp:int64) (word 8):int64),8`] THEN
  (ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The iovec and the arguments of s2n_record_writev *)
  ARM_STEPS_TAC ex (1--11) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_RW_ZX_WORD
    (ASSUME `LENGTH(data:byte list) < 2 EXP 32`)]) THEN
  SUBGOAL_THEN `read W3 s11 = word 1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  (* The call, by the contract *)
  (REMOVE_THEN "wv" (fun th ->
    MP_TAC(SPECL [`word_add (word_sub stackpointer (word 48)) (word 32):int64`;
      `bd:int64`; `data:byte list`; `0`; `LENGTH(data:byte list)`;
      `cfl:int32`; `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
      `sv:num`; `m:num`; `read X30 s11`; `read SP s11`] th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES;
                ADD_CLAUSES; LE_REFL] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      TRY(MATCH_MP_TAC S2N_RW_NONZERO THEN EXISTS_TAC `16` THEN
          CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC] THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ARM_BIGSTEP_TAC ex "s12")) THENL
   [(* s2n_record_writev failed *)
    run THEN final;
    ALL_TAC] THEN
  (* It wrote MIN (LENGTH data) mx bytes: compare with the size *)
  SUBGOAL_THEN `MIN (LENGTH(data:byte list)) mx < 2 EXP 16` ASSUME_TAC THENL
   [UNDISCH_TAC `mx < 2 EXP 16` THEN ARITH_TAC; ALL_TAC] THEN
  run THEN
  S2N_PC_TAC[MATCH_MP S2N_RW_BIT31
    (ASSUME `MIN (LENGTH(data:byte list)) mx < 2 EXP 16`)] THEN
  run THEN
  SUBGOAL_THEN
   `(val(word_sub
          (word_zx(word_zx(word(LENGTH(data:byte list)):int32):int64):int32)
          (word_zx(word_zx(word_zx(word(MIN (LENGTH data) mx):int64):int32)
                    :int64):int32)) = 0 <=>
     LENGTH data <= mx)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`LENGTH(data:byte list)`;
                  `MIN (LENGTH(data:byte list)) mx`] S2N_RW_CMP) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `LENGTH(data:byte list) < 2 EXP 32` THEN
      UNDISCH_TAC `MIN (LENGTH(data:byte list)) mx < 2 EXP 16` THEN
      ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(data:byte list) <= mx` THEN S2N_PC_TAC[] THEN
  run THEN final));;
