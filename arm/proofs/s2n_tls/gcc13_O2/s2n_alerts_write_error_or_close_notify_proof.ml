(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_alerts_write_error_or_close_notify_spec.ml:   *)
(* the call of s2n_connection_is_quic_enabled, the choice of the alert (on   *)
(* paths split by the pending alerts and by cfg being NULL), the stores of   *)
(* its two bytes and of the blob in the frame, the call of s2n_blob_init,    *)
(* the call of s2n_record_write through its contract (with the bytes of the *)
(* record as a list), and the store of alert_sent.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alerts_write_error_or_close_notify_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_alerts_write_error_or_close_notify"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: two bytes in memory as a list; the addresses in the frame are not *)
(* NULL; zero extensions of bytes; s2n_blob_init for 2 bytes.                *)
(* ------------------------------------------------------------------------- *)

let S2N_AW_BYTELIST2 = prove
 (`!(a:int64) x y s.
     read (memory :> bytelist(a,2)) s = [x; y] <=>
     read (memory :> bytes8 a) s = x /\
     read (memory :> bytes8 (word_add a (word 1))) s = y`,
  REWRITE_TAC[ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`;
              READ_COMPONENT_COMPOSE; bytelist_clauses; CONS_11;
              BYTES8_ELEMENT; READ_ELEMENT]);;

let S2N_AW_FRAME_NONZERO = prove
 (`!sp:int64 k. 4160 <= val sp /\ k < 64
                ==> ~(word_add (word_sub sp (word 64)) (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD_SUB_CASES; VAL_WORD;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `4160 <= x ==> 64 <= x`] THEN
  SUBGOAL_THEN `k MOD 18446744073709551616 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(sp:int64) - 64 + k) MOD 18446744073709551616 = val sp - 64 + k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_AW_ZX = prove
 (`(!x:byte. word_zx(word_zx(word_zx(word_zx x:int32):int64):int32):byte =
             x) /\
   (!x:byte. word_zx(word_zx x:int32):byte = x) /\
   (!x:byte. word_zx x:int32 = word 0 <=> x = word 0)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_AW_BLOB_INIT =
  let th = SPECL [`b:int64`; `data:int64`; `word 2:int32`]
             S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove(`(word 2:int32 = word 0 <=> F)`,
                  CONV_TAC(DEPTH_CONV WORD_RED_CONV)) in
  GENL [`b:int64`; `data:int64`] (REWRITE_RULE[nth] th);;

(* The two addresses in the frame (sp - 32 and sp - 24) are not NULL.        *)

let S2N_AW_NONZERO_TAC k =
  let th = SPECL [`stackpointer:int64`; mk_small_numeral k]
                 (REWRITE_RULE[IMP_CONJ] S2N_AW_FRAME_NONZERO) in
  let th' = MP th (ASSUME `4160 <= val(stackpointer:int64)`) in
  ASSUME_TAC(MP (CONV_RULE(LAND_CONV NUM_REDUCE_CONV) th') TRUTH);;

(* ------------------------------------------------------------------------- *)
(* The proof. The alert is fixed on each path (by the cases of w and r);     *)
(* the call of s2n_record_write uses its contract with the two bytes of the *)
(* alert as the list l, and its result is split.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and qe = sim S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bi = sim S2N_AW_BLOB_INIT in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let bicall k =
    SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,state(k-1)),
                        `word 2:int32`)) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    bi [`read X0 s`; `read X1 s`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  let rwcall l k =
    let bd = `word_add (word_sub stackpointer (word 64)) (word 32):int64` in
    SUBGOAL_THEN
     (list_mk_comb(`(=):byte list->byte list->bool`,
       [list_mk_comb(`read:(armstate,byte list)component->armstate->
                           byte list`,
          [mk_comb(`(:>) memory:(int64->byte,byte list)component->
                                (armstate,byte list)component`,
                   mk_comb(`bytelist:int64#num->(int64->byte,byte list)
                                     component`,
                           mk_pair(bd,`2`))); state(k-1)]); l]))
     ASSUME_TAC THENL
     [REWRITE_TAC[S2N_AW_BYTELIST2] THEN
      REWRITE_TAC[WORD_RULE
       `word_add (word_add (word_sub stackpointer (word 64)) (word 32))
                 (word 1):int64 =
        word_add (word_sub stackpointer (word 64)) (word 33)`] THEN
      ASM_REWRITE_TAC[S2N_AW_ZX; WORD_ZX_ZX_32_64; WORD_SUB_0; VAL_EQ_0] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
      CONV_TAC WORD_BLAST;
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [state(k-1),`s:armstate`]
       `read (W1 :> bottom_16 :> bottom_8) s = word 21`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    REMOVE_THEN "rwc" (fun th ->
      MP_TAC(REWRITE_RULE[ARITH_RULE `2 < 2 EXP 32`]
       (CONV_RULE(DEPTH_CONV LENGTH_CONV)
        (SPECL [`conn:int64`; `word 21:byte`; mk_comb(`read X2`,state(k-1));
                bd; l; `rv:num`; mk_comb(`read X30`,state(k-1));
                mk_comb(`read SP`,state(k-1))] th))) THEN
      ASM_REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                      MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                      MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
      REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      TRY(ANTS_TAC THENL
       [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
        ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
        TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
        NONOVERLAPPING_TAC;
        ALL_TAC]) THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))
      THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
      ASM_REWRITE_TAC[] THEN
      ARM_BIGSTEP_TAC ex ("s"^string_of_int k) THEN
      RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV)) THEN
      LABEL_TAC "rwc" th) THEN
    let tm = list_mk_comb(`ok:num->byte->byte list->bool`,
                          [`rv:num`; `word 21:byte`; l]) in
    ASM_CASES_TAC tm THEN
    W(fun (asl,w) ->
      let cth = snd(hd asl) in
      let x0 = mk_comb(`read X0:armstate->int64`,state k) in
      RULE_ASSUM_TAC(fun th ->
        if is_eq(concl th) && lhand(concl th) = x0
        then REWRITE_RULE[cth] th else th)) in
  let run l = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> qe [`conn:int64`; `cflags:byte`; `cfg:int64`; `fflags:byte`;
                  `pc:num`; `read X30 s`] k);
    layout "s2n_blob_init", bicall;
    layout "s2n_record_write", rwcall l]) in
  let rec go l n =
    if n = 0 then ALL_TAC else
    run l THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_AW_ZX; VAL_EQ_0; BIT_WORD_ZX;
                      BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8;
                      DIMINDEX_32; DIMINDEX_64; ARITH; WORD_ZX_0;
                      VAL_WORD_0] THEN
           W(fun (asl,w) ->
             let pct = mk_comb(`read PC:armstate->int64`,rand w) in
             FIRST_X_ASSUM(fun th ->
               if is_eq(concl th) && lhand(concl th) = pct
               then ASSUME_TAC(CONV_RULE(RAND_CONV
                      (DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV[])) th)
               else failwith "PC")) THEN
           go l (n - 1)) in
  let path l =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MAP_EVERY S2N_AW_NONZERO_TAC [32; 40] THEN
    go l 8 THEN S2N_FINAL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cflags:byte`; `cfg:int64`;
    `fflags:byte`; `w:byte`; `r:byte`; `rr:int64`; `rrl:num`; `rrv:num`;
    `rw:int64`; `rwl:num`; `rv:num`;
    `ok:num->byte->byte list->bool`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let rwc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    LABEL_TAC "rwc"
     (REWRITE_RULE[s2n_alerts_write_record_write_contract_gcc13_O2] rwc) THEN
    STRIP_ASSUME_TAC rest) THEN
  REWRITE_TAC[s2n_alerts_write_alert_gcc13_O2; tls_alert] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  (fun gl ->
     let quic = if exists (fun (_,th) -> concl th = `cfg:int64 = word 0`)
                          (fst gl)
                then `bit 2 (cflags:byte)`
                else `bit 2 (cflags:byte) \/ bit 1 (fflags:byte)` in
     (ASM_CASES_TAC quic THEN ASM_REWRITE_TAC[tls_alert] THENL
       [path `[word 0:byte]`;
        ASM_CASES_TAC `w:byte = word 0` THEN ASM_REWRITE_TAC[tls_alert] THENL
         [ASM_CASES_TAC `r:byte = word 0` THEN ASM_REWRITE_TAC[tls_alert]
          THENL
           [path `[word 1:byte; word 0]`; path `[word 2:byte; r]`];
          path `[word 2:byte; w]`]]) gl));;
