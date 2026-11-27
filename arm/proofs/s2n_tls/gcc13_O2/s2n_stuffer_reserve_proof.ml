(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_reserve_spec.ml: the error of         *)
(* s2n_stuffer_validate for a NULL stuffer, the error report for a NULL      *)
(* reservation, the stores of the reservation and the call of                *)
(* s2n_stuffer_skip_write and the return of its error, the return for a      *)
(* length of zero, and the error report for a NULL address of the bytes      *)
(* (which joins the code of the other one) or the call of memset through the *)
(* PLT.                                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_RESERVE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_reserve"; "plt_tls_get_addr"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: chains of zero extensions (the code moves the 8-bit length        *)
(* through registers and memory of several sizes) and a conversion that      *)
(* removes them; the value of the length zero-extended; the address of the   *)
(* bytes is NULL only if the data pointer of the blob and the write cursor   *)
(* are both zero; and the bytes stored by memset as a list.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESERVE_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_STUFFER_RESERVE_ZX_CONV =
  SIMP_CONV[S2N_STUFFER_RESERVE_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8;
            DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_STUFFER_RESERVE_VAL_ZX = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_STUFFER_RESERVE_NULL = prove
 (`!(bdata:int64) (bsize:int32) (wc:int32).
     val bdata + val bsize <= 2 EXP 64 /\ val wc < val bsize
     ==> (val(word_add bdata (word(val wc))) = 0 <=>
          bdata = word 0 /\ wc = word 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(wc:int32) MOD 2 EXP 64 = val wc /\
                (val(bdata:int64) + val wc) MOD 2 EXP 64 = val bdata + val wc`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_STUFFER_RESERVE_REPLICATE = prove
 (`!n (a:int64) (b:byte) s.
     (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = b)
     ==> read (memory :> bytelist(a,n)) s = REPLICATE n b`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[REPLICATE; READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; CONS_11] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LT_0; WORD_ADD_0; READ_COMPONENT_COMPOSE; BYTES8_ELEMENT;
                READ_ELEMENT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i + 1`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `i + 1 < SUC n <=> i < n`] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_SYM]]);;

let S2N_STUFFER_RESERVE_REPLICATE_OFFSET = prove
 (`!n (a:int64) k (b:byte) s.
     (!i. i < n ==> read (memory :> bytes8 (word_add a (word(k + i)))) s = b)
     ==> read (memory :> bytelist(word_add a (word k),n)) s = REPLICATE n b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_STUFFER_RESERVE_REPLICATE THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The length is the low byte of the ghost x2 of X2; after the    *)
(* AND that extracts it, the register values are rewritten in terms of the   *)
(* length l (len, or word 0 once a length of zero is substituted). The       *)
(* callee s2n_stuffer_skip_write is used with the contents of the stuffer in *)
(* the state of the call as its ghost values. Before the call of memset, the *)
(* address and the length in X0 and X2 are put in the forms of the frame.    *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESERVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_RESERVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_RESERVE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sv = sim S2N_STUFFER_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sw = sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  (* A register fact tm at the state k - 1, from the assumptions           *)
  let wtac k tm =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] tm) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN TRY(CONV_TAC S2N_STUFFER_RESERVE_ZX_CONV) THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] in
  (* The length l as the low byte of x2, and the first 7 steps            *)
  let lenarg l =
    SUBGOAL_THEN (mk_eq(`word_and (word_zx (x2:int64):int32) (word 255)`,
                        mk_comb(`word_zx:byte->int32`,l)))
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = `read (W2 :> bottom_16 :> bottom_8) s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                      READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN CONV_TAC WORD_BLAST;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--7) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = `word_and (word_zx (x2:int64):int32) (word 255)`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) in
  let skip l k =
    wtac k (mk_eq(`read W1 s`,mk_comb(`word_zx:byte->int32`,l))) THEN
    sw [`stuffer:int64`; mk_comb(`word_zx:byte->int32`,l);
        `read (memory :> bytes32(word_add (stuffer:int64) (word 8))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 28))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 32))) s`;
        `read (memory :> bytes8(word_add (stuffer:int64) (word 36))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k in
  let run l = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_validate",
    (fun k -> sv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k);
    layout "s2n_stuffer_skip_write", skip l]) in
  (* A branch whose condition has chains of zero extensions               *)
  let zxpc ths =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct
        then ASSUME_TAC(CONV_RULE(RAND_CONV S2N_STUFFER_RESERVE_ZX_CONV) th)
        else NO_TAC)) THEN
    S2N_PC_TAC ths in
  (* The value of the 64-bit register r in the current state in the form v *)
  let regfix r v =
    W(fun (asl,w) ->
      let rt = mk_comb(mk_comb(
                 `read:(armstate,int64)component->armstate->int64`,r),
                 rand w) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = rt then
          let th' = prove(mk_eq(rhs(concl th),v),
                      TRY(CONV_TAC S2N_STUFFER_RESERVE_ZX_CONV) THEN
                      FIRST [REWRITE_TAC[word_zx] THEN NO_TAC;
                             CONV_TAC WORD_BLAST]) in
          ASSUME_TAC(TRANS th th')
        else NO_TAC)) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and finish =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[VAL_WORD_0; REPLICATE; READ_COMPONENT_COMPOSE;
                bytelist_clauses] THEN
    TRY(CONV_TAC S2N_STUFFER_RESERVE_ZX_CONV) THEN REWRITE_TAC[word_zx] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN
    CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `reservation:int64`; `len:byte`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    STRIP_ASSUME_TAC rest) THEN
  (* A NULL stuffer: the error of s2n_stuffer_validate *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run `len:byte` THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* A NULL reservation: the error report *)
  ASM_CASES_TAC `reservation:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run `len:byte` THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(reservation:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `len:byte` S2N_STUFFER_RESERVE_VAL_ZX) THEN STRIP_TAC THEN
  (* The bytes do not fit: the error of s2n_stuffer_skip_write *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + val(len:byte)` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    preserve THEN lenarg `len:byte` THEN run `len:byte` THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) + val(len:byte) < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* A length of zero: nothing to fill *)
  ASM_CASES_TAC `len:byte = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    preserve THEN lenarg `word 0:byte` THEN run `word 0:byte` THEN finish;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(val(len:byte) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) < val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  (* A NULL address of the bytes: the error report *)
  ASM_CASES_TAC `bdata:int64 = word 0 /\ wc:int32 = word 0` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    preserve THEN lenarg `len:byte` THEN run `len:byte` THEN zxpc[] THEN
    run `len:byte` THEN finish;
    ALL_TAC] THEN
  (* The bytes filled by memset *)
  MP_TAC(ISPECL [`bdata:int64`; `bsize:int32`; `wc:int32`]
    S2N_STUFFER_RESERVE_NULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  preserve THEN lenarg `len:byte` THEN run `len:byte` THEN zxpc[] THEN
  run `len:byte` THEN zxpc[word_zx] THEN run `len:byte` THEN
  regfix `X0` `word_add (bdata:int64) (word(val(wc:int32)))` THEN
  regfix `X2` `word_zx (len:byte):int64` THEN
  S2N_CALL_TAC "memset" ex
   [`word_add (bdata:int64) (word(val(wc:int32)))`; `word 119:int64`;
    `word_zx (len:byte):int64`; `read X30 s`] 35 THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `word 119:int64`)) (concl th))) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP S2N_STUFFER_RESERVE_REPLICATE_OFFSET) THEN
  run `len:byte` THEN finish);;
