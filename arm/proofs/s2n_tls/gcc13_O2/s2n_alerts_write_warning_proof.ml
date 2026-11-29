(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_alerts_write_warning_spec.ml: the call of     *)
(* s2n_connection_is_quic_enabled (on paths split by cfg being NULL and by   *)
(* the QUIC flags), the stores of the two bytes of the alert and of the blob *)
(* in the frame, the call of s2n_blob_init, and the call of s2n_record_write *)
(* by its theorem specialized to the two bytes (split on mx < 2, when the    *)
(* alert does not fit in one record).                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alerts_write_warning_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ALERTS_WRITE_WARNING_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_alerts_write_warning"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: two bytes in memory as a list; the addresses in the frame are not *)
(* NULL; zero extensions of bytes; s2n_blob_init for 2 bytes and             *)
(* s2n_record_write for the two bytes [1; w].                                *)
(* ------------------------------------------------------------------------- *)

let S2N_AWW_BYTELIST2 = prove
 (`!(a:int64) x y s.
     read (memory :> bytelist(a,2)) s = [x; y] <=>
     read (memory :> bytes8 a) s = x /\
     read (memory :> bytes8 (word_add a (word 1))) s = y`,
  REWRITE_TAC[ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`;
              READ_COMPONENT_COMPOSE; bytelist_clauses; CONS_11;
              BYTES8_ELEMENT; READ_ELEMENT]);;

let S2N_AWW_FRAME_NONZERO = prove
 (`!sp:int64 k. 4208 <= val sp /\ k < 64
                ==> ~(word_add (word_sub sp (word 64)) (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD_SUB_CASES; VAL_WORD;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `4208 <= x ==> 64 <= x`] THEN
  SUBGOAL_THEN `k MOD 18446744073709551616 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(sp:int64) - 64 + k) MOD 18446744073709551616 = val sp - 64 + k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_AWW_ZX = prove
 (`(!x:byte. word_zx(word_zx(word_zx(word_zx x:int32):int64):int32):byte =
             x) /\
   (!x:byte. word_zx(word_zx x:int32):byte = x) /\
   (!x:byte. word_zx x:int32 = word 0 <=> x = word 0)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_AWW_BLOB_INIT =
  let th = SPECL [`b:int64`; `data:int64`; `word 2:int32`]
             S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove(`(word 2:int32 = word 0 <=> F)`,
                  CONV_TAC(DEPTH_CONV WORD_RED_CONV)) in
  GENL [`b:int64`; `data:int64`] (REWRITE_RULE[nth] th);;

let S2N_AWW_RECORD_WRITE =
  let vs = [`conn:int64`; `ct:byte`; `b:int64`; `bd:int64`; `w:byte`;
            `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
            `sv:num`; `cv1:num`; `cv2:num`; `cv3:num`; `mx:num`;
            `rcd:num->byte->byte list->byte list`;
            `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`;
            `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
            `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
            `ea:int64`; `el:num`; `ev:num`] in
  let th = SPECL [`conn:int64`; `ct:byte`; `b:int64`; `bd:int64`;
                  `[word 1:byte; w]`; `odata:int64`; `osize:int32`;
                  `orc:int32`; `owc:int32`; `sv:num`; `cv1:num`; `cv2:num`;
                  `cv3:num`; `mx:num`;
                  `rcd:num->byte->byte list->byte list`;
                  `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`;
                  `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                  `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`]
             S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL vs (REWRITE_RULE[ARITH_RULE `2 < 2 EXP 32`]
            (CONV_RULE(DEPTH_CONV LENGTH_CONV) th));;

(* The two addresses in the frame (sp - 32 and sp - 24) are not NULL.        *)

let S2N_AWW_NONZERO_TAC k =
  let th = SPECL [`stackpointer:int64`; mk_small_numeral k]
                 (REWRITE_RULE[IMP_CONJ] S2N_AWW_FRAME_NONZERO) in
  let th' = MP th (ASSUME `4208 <= val(stackpointer:int64)`) in
  ASSUME_TAC(MP (CONV_RULE(LAND_CONV NUM_REDUCE_CONV) th') TRUTH);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ALERTS_WRITE_WARNING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ALERTS_WRITE_WARNING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ALERTS_WRITE_WARNING_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and qe = sim S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bi = sim S2N_AWW_BLOB_INIT
  and rw = sim S2N_AWW_RECORD_WRITE in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let bicall k =
    SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,state(k-1)),
                        `word 2:int32`)) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    bi [`read X0 s`; `read X1 s`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  let rwcall k =
    let bd = `word_add (word_sub stackpointer (word 64)) (word 32):int64` in
    SUBGOAL_THEN
     (vsubst [state(k-1),`s:armstate`]
       `read (memory :> bytelist(word_add (word_sub stackpointer (word 64))
                                          (word 32),2)) s = [word 1; w]`)
     ASSUME_TAC THENL
     [REWRITE_TAC[S2N_AWW_BYTELIST2] THEN
      REWRITE_TAC[WORD_RULE
       `word_add (word_add (word_sub stackpointer (word 64)) (word 32))
                 (word 1):int64 =
        word_add (word_sub stackpointer (word 64)) (word 33)`] THEN
      ASM_REWRITE_TAC[S2N_AWW_ZX; WORD_ZX_ZX_32_64] THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [state(k-1),`s:armstate`]
       `read (W1 :> bottom_16 :> bottom_8) s = word 21`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    rw [`conn:int64`; `word 21:byte`; `read X2 s`; bd; `w:byte`;
        `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`; `sv:num`;
        `cv1:num`; `cv2:num`; `cv3:num`; `mx:num`;
        `rcd:num->byte->byte list->byte list`;
        `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> qe [`conn:int64`; `cflags:byte`; `cfg:int64`; `fflags:byte`;
                  `pc:num`; `read X30 s`] k);
    layout "s2n_blob_init", bicall;
    layout "s2n_record_write", rwcall]) in
  let pcres =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_AWW_ZX; VAL_EQ_0; BIT_WORD_ZX;
               BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8;
               DIMINDEX_32; DIMINDEX_64; ARITH; WORD_ZX_0;
               VAL_WORD_0] in
  let rec go n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else pcres THEN go (n - 1)) in
  (* The two bytes as the record's data when they fit (2 <= mx) *)
  let sublist =
    SUBGOAL_THEN `SUB_LIST(0,MIN 2 mx) [word 1:byte; w] = [word 1; w]`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC SUB_LIST_REFL THEN REWRITE_TAC[LENGTH] THEN
      UNDISCH_TAC `2 <= mx` THEN ARITH_TAC; ALL_TAC] in
  let start =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MAP_EVERY S2N_AWW_NONZERO_TAC [32; 40]
  and final =
    S2N_FINAL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cflags:byte`; `cfg:int64`;
    `fflags:byte`; `w:byte`; `odata:int64`; `osize:int32`; `orc:int32`;
    `owc:int32`; `sv:num`; `cv1:num`; `cv2:num`; `cv3:num`; `mx:num`;
    `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let mxpos,wvc' = CONJ_PAIR
      (REWRITE_RULE[s2n_record_write_writev_contract_gcc13_O2] wvc) in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN ASSUME_TAC wvc THEN
    ASSUME_TAC mxpos THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  (fun gl ->
     let quic = if exists (fun (_,th) -> concl th = `cfg:int64 = word 0`)
                          (fst gl)
                then `bit 2 (cflags:byte)`
                else `bit 2 (cflags:byte) \/ bit 1 (fflags:byte)` in
     (ASM_CASES_TAC quic THEN ASM_REWRITE_TAC[] THENL
       [(* QUIC: nothing is written *)
        start THEN go 3 THEN final;
        (* The alert, split on whether it fits in one record *)
        ASM_CASES_TAC `2 <= mx` THEN ASM_REWRITE_TAC[] THEN
        start THEN go 4 THEN TRY sublist THEN final]) gl));;
