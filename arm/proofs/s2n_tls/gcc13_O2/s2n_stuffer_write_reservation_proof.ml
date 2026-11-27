(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_write_reservation_spec.ml: the call   *)
(* of s2n_stuffer_reservation_validate and the return of its error, the call *)
(* of s2n_stuffer_validate (whose error cannot happen), the error reports    *)
(* for a length of more than 4 and for a value that does not fit in the      *)
(* length (CMP and B.HI, B.EQ for a length of 4, which skips the second      *)
(* check, LSL and CMP and B.CS), which share their code, and the call of     *)
(* s2n_stuffer_write_network_order, with the write cursor of the stuffer set *)
(* to rwc before and back to wc after them.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_reservation_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_write_reservation"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: chains of zero extensions and a conversion that removes them; the *)
(* values of zero extensions; the conditions HI and EQ after a CMP with 4    *)
(* and CS after a CMP; the value 1 << 8 * len for a length of at most 3;     *)
(* the high water mark is unchanged when raised to a value below it; no      *)
(* bytes for a length of zero; and s2n_stuffer_write_network_order for the   *)
(* length 4.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_RESERVATION_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_STUFFER_WRITE_RESERVATION_ZX_CONV =
  SIMP_CONV[S2N_STUFFER_WRITE_RESERVATION_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_STUFFER_WRITE_RESERVATION_VAL_ZX = prove
 (`(!b:byte. val(word_zx b:int32) = val b) /\
   (!w:int32. val(word_zx w:int64) = val w)`,
  CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_STUFFER_WRITE_RESERVATION_HI4 = prove
 (`!a:int32.
     (&(val a) - &4:int = &(val(word_sub a (word 4))) /\
      ~(val(word_sub a (word 4)) = 0)) <=> 4 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 4:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_STUFFER_WRITE_RESERVATION_EQ4 = prove
 (`!a:int32. val(word_sub a (word 4)) = 0 <=> val a = 4`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_STUFFER_WRITE_RESERVATION_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_STUFFER_WRITE_RESERVATION_SHIFT = prove
 (`!len:byte.
     val len <= 3
     ==> val(word_jshl (word 1:int32) (word_shl (word_zx len:int32) 3)) =
         2 EXP (8 * val len)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `len = word 0:byte \/ len = word 1 \/ len = word 2 \/
                len = word 3`
  MP_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_ARITH_TAC;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV)]);;

let S2N_STUFFER_WRITE_RESERVATION_HWM = prove
 (`!(hwm:int32) n. n <= val hwm ==> word(MAX (val hwm) n) = hwm`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
  REWRITE_TAC[WORD_VAL] THEN
  SUBGOAL_THEN `n = val(hwm:int32)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[WORD_VAL]]);;

let S2N_STUFFER_WRITE_RESERVATION_TLS_UINT_0 = prove
 (`!n. tls_uint 0 n = []`,
  REWRITE_TAC[tls_uint; bytelist_of_num; REVERSE]);;

let S2N_STUFFER_WRITE_RESERVATION_NETWORK_ORDER4 =
  let nums = prove
   (`val(word 4:byte) = 4 /\ ~(word 4:byte = word 0) /\ ~(8 < 4) /\
     4 <= 8 /\ word_zx(word 4:byte):int32 = word 4`,
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV)
  and th = S2N_STUFFER_WRITE_NETWORK_ORDER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `n:int64`]
   (REWRITE_RULE[nums]
     (SPEC `word 4:byte` (SPECL [`stuffer:int64`; `n:int64`] th)));;

(* ------------------------------------------------------------------------- *)
(* The proof. The value u is the low half of the ghost x1 of X1. The callees *)
(* are used with the fields in the state of the call as their ghost values,  *)
(* so that they also apply when NULL pointers make the fields unknown. For a *)
(* length of 4 the length is substituted before the simulation; for a       *)
(* shorter one, the cases of a length of zero and of a NULL data pointer of  *)
(* the blob are split at the call of s2n_stuffer_write_network_order.        *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rv =
    sim S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sv = sim S2N_STUFFER_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wn =
    sim S2N_STUFFER_WRITE_NETWORK_ORDER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wn4 = sim S2N_STUFFER_WRITE_RESERVATION_NETWORK_ORDER4 in
  let zxconv = S2N_STUFFER_WRITE_RESERVATION_ZX_CONV in
  let rvcall k =
    rv [`reservation:int64`;
        `read (memory :> bytes64 (reservation:int64)) s`;
        `read (memory :> bytes32 (word_add (reservation:int64) (word 8))) s`;
        `read (memory :> bytes8 (word_add (reservation:int64) (word 12))) s`;
        `read (memory :> bytes32
               (word_add (read (memory :> bytes64 (reservation:int64)) s)
                         (word 24))) s`;
        `read (memory :> bytes32
               (word_add (read (memory :> bytes64 (reservation:int64)) s)
                         (word 28))) s`;
        `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k
  and svcall k =
    sv [`st:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  (* The value of a component c in the current state in the form v        *)
  let regfix c v =
    W(fun (asl,w) ->
      let rt = mk_comb(mk_icomb(`read:(A,B)component->A->B`,c),rand w) in
      let th = snd(find (fun (_,th) ->
                 is_eq(concl th) && lhand(concl th) = rt) asl) in
      SUBGOAL_THEN (mk_eq(rhs(concl th),v))
       (fun eth -> FIRST_X_ASSUM(fun th' ->
          if concl th' = concl th then ASSUME_TAC(TRANS th' eth)
          else NO_TAC)) THENL
       [CONV_TAC zxconv; ALL_TAC]) in
  (* The arguments of s2n_stuffer_write_network_order, for the length l   *)
  let wnargs l k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    regfix `X1` `word_zx (word_zx (x1:int64):int32):int64` THEN
    regfix `memory :> bytes32 (word_add (st:int64) (word 28))` `rwc:int32`
    THEN
    SUBGOAL_THEN (vsubst [s,`s:armstate`; l,`l:byte`]
                   `read (W2 :> bottom_16 :> bottom_8) s = l`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
      ALL_TAC] in
  let wnghosts =
    [`read (memory :> bytes64 (st:int64)) s`;
     `read (memory :> bytes32(word_add (st:int64) (word 8))) s`;
     `rwc:int32`;
     `read (memory :> bytes32(word_add (st:int64) (word 32))) s`;
     `read (memory :> bytes8(word_add (st:int64) (word 36))) s`;
     `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
     `ea:int64`; `el:num`; `ev:num`] in
  (* The call for a symbolic length, with the cases of a length of zero   *)
  (* and of a NULL data pointer of the blob (substituted before the call) *)
  let wncall k =
    let call = wn ([`st:int64`; `word_zx (word_zx (x1:int64):int32):int64`;
                    `len:byte`] @ wnghosts) k in
    wnargs `len:byte` k THEN
    ASM_CASES_TAC `len:byte = word 0` THENL
     [call;
      ASM_CASES_TAC `bdata:int64 = word 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN call; call]]
  (* The call for the length 4                                             *)
  and wncall4 k =
    let call = wn4 ([`st:int64`; `word_zx (word_zx (x1:int64):int32):int64`]
                    @ wnghosts) k in
    wnargs `word 4:byte` k THEN
    ASM_CASES_TAC `bdata:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN call; call] in
  let run wnc = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_reservation_validate", rvcall;
    layout "s2n_stuffer_validate", svcall;
    layout "s2n_stuffer_write_network_order", wnc]) in
  (* A branch whose condition has chains of zero extensions               *)
  let zxpc ths =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct
        then ASSUME_TAC(CONV_RULE(RAND_CONV zxconv) th)
        else NO_TAC)) THEN
    S2N_PC_TAC ths in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `u:int32` `x1:int64`
  and finish =
    S2N_FINAL_TAC THEN
    ASSUM_LIST(fun ths -> REWRITE_TAC
     (mapfilter (MATCH_MP S2N_STUFFER_WRITE_RESERVATION_HWM) ths)) THEN
    REWRITE_TAC[VAL_WORD_0; READ_COMPONENT_COMPOSE; bytelist_clauses;
                S2N_STUFFER_WRITE_RESERVATION_TLS_UINT_0;
                S2N_STUFFER_WRITE_RESERVATION_VAL_ZX] THEN
    TRY(CONV_TAC zxconv) THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  let hi = zxpc[S2N_STUFFER_WRITE_RESERVATION_HI4]
  and eq = zxpc[S2N_STUFFER_WRITE_RESERVATION_EQ4] in
  MAP_EVERY X_GEN_TAC [`reservation:int64`; `u:int32`; `st:int64`;
    `rwc:int32`; `len:byte`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `hwm:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  (* A NULL reservation or stuffer, or reserved bytes not between the     *)
  (* cursors: the errors of s2n_stuffer_reservation_validate              *)
  ASM_CASES_TAC `reservation:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run wncall THEN finish; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `st:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run wncall THEN finish; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(st:int64) = 0) /\ ~(val(reservation:int64) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC
   `val(wc:int32) < val(rwc:int32) + val(len:byte) \/ val rwc < val(rc:int32)`
  THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run wncall THEN finish; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_disj(dest_neg(concl th)))) THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(rwc:int32) + val(len:byte) <= val(hwm:int32) /\
    val rwc <= val(bsize:int32) /\ ~(val bsize < val rwc + val len)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(val(wc:int32) < val(rwc:int32) + val(len:byte))` THEN
    UNDISCH_TAC `val(wc:int32) <= val(hwm:int32)` THEN
    UNDISCH_TAC `val(hwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC S2N_STUFFER_WRITE_RESERVATION_VAL_ZX THEN
  DISCH_THEN(ASSUME_TAC o SPEC `len:byte` o CONJUNCT1) THEN
  (* A length of more than 4: the error report *)
  ASM_CASES_TAC `4 < val(len:byte)` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run wncall THEN hi THEN run wncall THEN finish;
    ALL_TAC] THEN
  (* A value that does not fit: the error report (shared with the other) *)
  ASM_CASES_TAC `2 EXP (8 * val(len:byte)) <= val(u:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(val(len:byte) = 4)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `u:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      UNDISCH_TAC `2 EXP (8 * val(len:byte)) <= val(u:int32)` THEN
      ASM_CASES_TAC `val(len:byte) = 4` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(len:byte) <= 3` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    preserve THEN run wncall THEN hi THEN run wncall THEN eq THEN
    run wncall THEN
    zxpc[S2N_STUFFER_WRITE_RESERVATION_CS;
         MATCH_MP S2N_STUFFER_WRITE_RESERVATION_SHIFT
          (ASSUME `val(len:byte) <= 3`)] THEN
    run wncall THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(len:byte) <= 8 /\ ~(8 < val len)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(len:byte) = 4` THENL
   [(* The length 4: no check of the value *)
    SUBGOAL_THEN `len:byte = word 4` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word 4:byte) = 4` ASSUME_TAC THENL
     [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                          REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    preserve THEN run wncall4 THEN TRY(hi THEN run wncall4) THEN
    TRY(eq THEN run wncall4) THEN finish;
    ALL_TAC] THEN
  (* A shorter length *)
  SUBGOAL_THEN `val(len:byte) <= 3` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  preserve THEN run wncall THEN hi THEN run wncall THEN eq THEN
  run wncall THEN
  zxpc[S2N_STUFFER_WRITE_RESERVATION_CS;
       MATCH_MP S2N_STUFFER_WRITE_RESERVATION_SHIFT
        (ASSUME `val(len:byte) <= 3`)] THEN
  run wncall THEN finish);;
