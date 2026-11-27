(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_write_network_order_spec.ml: the      *)
(* return for a length of zero, the error reports for a NULL stuffer and a   *)
(* length of more than 8, the call of s2n_stuffer_skip_write and the return  *)
(* of its error, the error report for a NULL data pointer of the blob (which *)
(* joins the code of the first one), and the loop that stores the bytes,     *)
(* which is unrolled for each length from 1 to 8.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_network_order_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITE_NETWORK_ORDER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_write_network_order"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: chains of zero extensions and a conversion that removes them; the *)
(* value of the length zero-extended; the condition HI after a CMP with 8;   *)
(* the old write cursor, as the code computes it from the new one; and the   *)
(* expansions, for a numeral k, of k bytes in memory as a list of bytes and  *)
(* of tls_uint k (val n) as the bytes of n, the most significant first.      *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_NETWORK_ORDER_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_STUFFER_WRITE_NETWORK_ORDER_ZX_CONV =
  SIMP_CONV[S2N_STUFFER_WRITE_NETWORK_ORDER_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_STUFFER_WRITE_NETWORK_ORDER_VAL_ZX = prove
 (`!b:byte. val(word_zx b:int32) = val b`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_STUFFER_WRITE_NETWORK_ORDER_HI8 = prove
 (`!a:int32.
     (&(val a) - &8:int = &(val(word_sub a (word 8))) /\
      ~(val(word_sub a (word 8)) = 0)) <=> 8 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 8:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_STUFFER_WRITE_NETWORK_ORDER_CURSOR = prove
 (`!(wc:int32) k.
     val wc + k < 2 EXP 32
     ==> word_sub (word_zx (word_add wc (word k)):int64) (word k) =
         word(val wc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k < 2 EXP 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_STUFFER_WRITE_NETWORK_ORDER_BYTELIST_SUC = prove
 (`!(a:int64) k s.
     read (memory :> bytelist(a,SUC k)) s =
     CONS (read (memory :> bytes8 a) s)
          (read (memory :> bytelist(word_add a (word 1),k)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT]);;

let S2N_STUFFER_WRITE_NETWORK_ORDER_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let rec S2N_STUFFER_WRITE_NETWORK_ORDER_BYTELIST_CONV tm =
  let k = dest_small_numeral(rand(rand(rand(lhand tm)))) in
  if k = 0 then REWR_CONV S2N_STUFFER_WRITE_NETWORK_ORDER_BYTELIST_0 tm
  else (LAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV num_CONV))) THENC
        REWR_CONV S2N_STUFFER_WRITE_NETWORK_ORDER_BYTELIST_SUC THENC
        RAND_CONV S2N_STUFFER_WRITE_NETWORK_ORDER_BYTELIST_CONV) tm;;

let S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT_SUC = prove
 (`!k n. tls_uint (SUC k) n =
         APPEND (tls_uint k (n DIV 256)) [word(n MOD 256)]`,
  REWRITE_TAC[tls_uint; bytelist_of_num; REVERSE]);;

let S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT_0 = prove
 (`!n. tls_uint 0 n = []`,
  REWRITE_TAC[tls_uint; bytelist_of_num; REVERSE]);;

let rec S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT_CONV tm =
  let k = dest_small_numeral(lhand tm) in
  if k = 0 then REWR_CONV S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT_0 tm
  else (LAND_CONV num_CONV THENC
        REWR_CONV S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT_SUC THENC
        LAND_CONV S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT_CONV) tm;;

let S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT k =
  let n = `n:int64` in
  let bytes = map (fun i -> list_mk_comb(`word_subword:int64->num#num->byte`,
                      [n; mk_pair(mk_small_numeral(8 * i),`8`)]))
                  (rev (0--(k-1))) in
  let tm = mk_eq(mk_comb(mk_comb(`tls_uint`,mk_small_numeral k),
                         `val(n:int64)`),
                 mk_list(bytes,`:byte`)) in
  prove(tm,
    CONV_TAC(LAND_CONV S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT_CONV) THEN
    REWRITE_TAC[APPEND; CONS_11; word_subword; DIV_DIV] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The length is the low byte of the ghost x2 of X2; after the    *)
(* ANDS that extracts it, the register values are rewritten in terms of the  *)
(* length l (len, or a numeral word once it is substituted). The callee      *)
(* s2n_stuffer_skip_write is used with the contents of the stuffer in the    *)
(* state of the call as its ghost values. For the loop, the length is split  *)
(* into the cases 1 to 8, and the address of the first byte in X2 is put in  *)
(* the form of the frame before the stores.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_NETWORK_ORDER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_STUFFER_WRITE_NETWORK_ORDER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WRITE_NETWORK_ORDER_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sw = sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let zxconv = S2N_STUFFER_WRITE_NETWORK_ORDER_ZX_CONV in
  (* The 32-bit length: word k for a numeral word k, word_zx l otherwise  *)
  let lenm l =
    if is_comb l && is_const(rator l) && fst(dest_const(rator l)) = "word"
    then mk_comb(`word:num->int32`,rand l)
    else mk_comb(`word_zx:byte->int32`,l) in
  let wtac k tm =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] tm) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN TRY(CONV_TAC zxconv) THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] in
  (* The length l as the low byte of x2, and the first 4 steps            *)
  let lenarg l =
    SUBGOAL_THEN (mk_eq(`word_and (word_zx (x2:int64):int32) (word 255)`,
                        mk_comb(`word_zx:byte->int32`,l)))
    (ASSUME_TAC o CONV_RULE(RAND_CONV(TRY_CONV WORD_REDUCE_CONV))) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = `read (W2 :> bottom_16 :> bottom_8) s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                      READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN CONV_TAC WORD_BLAST;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--4) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = `word_and (word_zx (x2:int64):int32) (word 255)`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) in
  let skip m k =
    wtac k (mk_eq(`read W1 s`,m)) THEN
    sw [`stuffer:int64`; m;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 8))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 28))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 32))) s`;
        `read (memory :> bytes8(word_add (stuffer:int64) (word 36))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k in
  let run l = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_skip_write", skip (lenm l)]) in
  (* A branch whose condition has chains of zero extensions               *)
  let zxpc ths =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct
        then ASSUME_TAC(CONV_RULE(RAND_CONV zxconv) th)
        else NO_TAC)) THEN
    S2N_PC_TAC ths in
  (* The value of the 64-bit register r in the current state in the form v *)
  let regfix r v ths =
    W(fun (asl,w) ->
      let rt = mk_comb(mk_comb(
                 `read:(armstate,int64)component->armstate->int64`,r),
                 rand w) in
      let th = snd(find (fun (_,th) ->
                 is_eq(concl th) && lhand(concl th) = rt) asl) in
      SUBGOAL_THEN (mk_eq(rhs(concl th),v))
       (fun eth -> FIRST_X_ASSUM(fun th' ->
          if concl th' = concl th then ASSUME_TAC(TRANS th' eth)
          else NO_TAC)) THENL
       [TRY(CONV_TAC zxconv) THEN
        FIRST [REWRITE_TAC ths THEN NO_TAC;
               REWRITE_TAC[word_zx] THEN NO_TAC; CONV_TAC WORD_BLAST];
        ALL_TAC]) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and finish =
    S2N_FINAL_TAC THEN TRY(CONV_TAC zxconv) THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE
  and hi = zxpc[S2N_STUFFER_WRITE_NETWORK_ORDER_HI8] in
  (* The bytes of a length k (a numeral), stored by the loop               *)
  let is_bytelist_read t =
    match t with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytelist",_),_))),_) -> true
    | _ -> false in
  let loop k =
    let kt = mk_small_numeral k in
    let kb = mk_comb(`word:num->byte`,kt) in
    let cth = ASSUME(subst [kt,`k:num`] `val(wc:int32) + k < 2 EXP 32`) in
    SUBGOAL_THEN (concl cth) ASSUME_TAC THENL
     [UNDISCH_TAC `val(wc:int32) + val(len:byte) < 2 EXP 32` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `len:byte` WORD_VAL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      if concl th = subst [kt,`k:num`] `val(word k:byte) = k`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]
      else NO_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN (subst [kt,`k:num`] `val(word k:int32) = k`) ASSUME_TAC
    THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    preserve THEN lenarg kb THEN ARM_STEPS_TAC ex (5--13) THEN
    skip (lenm kb) 14 THEN ARM_STEPS_TAC ex (15--22) THEN
    regfix `X2` `word_add (bdata:int64) (word(val(wc:int32)))`
     [MATCH_MP S2N_STUFFER_WRITE_NETWORK_ORDER_CURSOR cth] THEN
    run kb THEN S2N_FINAL_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV (fun t ->
      if is_bytelist_read t
      then S2N_STUFFER_WRITE_NETWORK_ORDER_BYTELIST_CONV t
      else failwith "")) THEN
    REWRITE_TAC[S2N_STUFFER_WRITE_NETWORK_ORDER_TLS_UINT k] THEN
    CONV_TAC(ONCE_DEPTH_CONV(CHANGED_CONV
      (REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
       NUM_REDUCE_CONV))) THEN
    ASM_REWRITE_TAC[CONS_11] THEN REWRITE_TAC[word_jushr; DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST) THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int64`; `len:byte`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  (* A length of zero: the return of 0 at once *)
  ASM_CASES_TAC `len:byte = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    preserve THEN lenarg `word 0:byte` THEN run `word 0:byte` THEN finish;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(val(len:byte) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPEC `len:byte` S2N_STUFFER_WRITE_NETWORK_ORDER_VAL_ZX) THEN
  DISCH_TAC THEN
  (* A NULL stuffer: the error report *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN lenarg `len:byte` THEN run `len:byte` THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* A length of more than 8: the error report *)
  ASM_CASES_TAC `8 < val(len:byte)` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN lenarg `len:byte` THEN run `len:byte` THEN hi THEN
    run `len:byte` THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(len:byte) <= 8` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The bytes do not fit: the error of s2n_stuffer_skip_write *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + val(len:byte)` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    preserve THEN lenarg `len:byte` THEN run `len:byte` THEN hi THEN
    run `len:byte` THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) + val(len:byte) < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + val(len:byte))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (* A NULL data pointer of the blob: the error report *)
  ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN lenarg `len:byte` THEN run `len:byte` THEN hi THEN
    run `len:byte` THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bdata:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The stores of the bytes, for each length *)
  SUBGOAL_THEN
   `val(len:byte) = 1 \/ val len = 2 \/ val len = 3 \/ val len = 4 \/
    val len = 5 \/ val len = 6 \/ val len = 7 \/ val len = 8`
  MP_TAC THENL [UNDISCH_TAC `~(val(len:byte) = 0)` THEN
                UNDISCH_TAC `~(8 < val(len:byte))` THEN ARITH_TAC;
                ALL_TAC] THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
   [W(fun (asl,w) ->
      let k = dest_small_numeral(rhs(concl(snd(hd asl)))) in loop k);
    ALL_TAC]) THEN
  DISCH_TAC THEN loop 8);;
