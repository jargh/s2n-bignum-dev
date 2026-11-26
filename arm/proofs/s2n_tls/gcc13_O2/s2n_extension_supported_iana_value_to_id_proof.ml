(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_supported_iana_value_to_id_spec.ml: *)
(* the error report for a NULL out; for iana < 60 the load from the table    *)
(* in the writable data, the store of the id and the error report when it is *)
(* 21; for iana >= 60 the search loop, unrolled for the 21 entries of the    *)
(* table of the image (with a case split at each entry of 60 or more, the    *)
(* others being different from iana), with a return for each entry found     *)
(* and the store of 21 and the error report when none is.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_supported_iana_value_to_id_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_extension_supported_iana_value_to_id"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Zero and sign extensions, and the conditions of the branches.             *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ZX_ZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_AND = prove
 (`!x:int64.
     word_and (word_zx x:int32) (word 65535) = word_zx(word_zx x:int16)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_VAL = prove
 (`!y:int16. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_SX = prove
 (`!y:int16. word_sx(word_zx y:int32):int64 = word_zx y`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* The condition of the "b.hi" after the comparison of iana with 59          *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_HI59 = prove
 (`!w:int32.
     (&(val w) - &59:int = &(val(word_sub w (word 59))) /\
      ~(val(word_sub w (word 59)) = 0)) <=> 59 < val w`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN ASM_ARITH_TAC);;

(* The flag Z after the comparison of an entry c of the table with iana, and *)
(* after the comparison of the id with 21                                    *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_EQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> (val(word_sub (word c) (word_zx y):int32) = 0 <=> val y = c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_VAL; VAL_WORD;
              DIMINDEX_32] THEN
  SUBGOAL_THEN `c MOD 2 EXP 32 = c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_B21 = prove
 (`!b:byte. val(word_sub (word_zx b:int32) (word 21)) = 0 <=> b = word 21`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN CONV_TAC WORD_BLAST);;

(* A 16-bit value equal to a word, and an IANA value of 60 or more           *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_WEQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> ((y = word c <=> val y = c) /\ (word c = y <=> val y = c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_NE = prove
 (`!n c. c < 60 /\ ~(n < 60) ==> ~(n = c)`,
  ARITH_TAC);;

(* The simplification of chains of zero extensions, and of the conditions    *)
(* of the branches on the entries of the table and on the id                 *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ZX_CONV =
  SIMP_CONV[S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ZX_GEN; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_COND_CONV =
  SIMP_CONV[S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ZX_GEN; WORD_ZX_TRIVIAL;
            S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_EQ;
            S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_B21;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

(* ------------------------------------------------------------------------- *)
(* The two tables: the address of the byte of the table in the writable data *)
(* as the load computes it from iana < 60, and the 16-bit entries of the     *)
(* table rodata_s2n_supported_extensions of the image, at word(pc + a) for   *)
(* their addresses a, from the loading of the image.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_TABLE_ADDR = prove
 (`!pc (x0:int64).
     word_add (word_add (word pc) (word data_s2n_extension_ianas_to_ids))
      (word_sx (word_zx (word_zx (word_zx
         (word_zx (word_zx x0:int16):int32):int64):int32):int32):int64) =
     word(pc + data_s2n_extension_ianas_to_ids + val(word_zx x0:int16))`,
  REPEAT GEN_TAC THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ZX_CONV) THEN
  REWRITE_TAC[S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_SX] THEN
  REWRITE_TAC[word_zx; GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_BYTES16 = prove
 (`!(a:int64) n N k s.
     read (memory :> bytes(a,n)) s = N /\ k + 2 <= n
     ==> read (memory :> bytes16 (word_add a (word k))) s =
         word((N DIV 2 EXP (8 * k)) MOD 2 EXP 16)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes16; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 2 <= n ==> MIN (n - k) 2 = 2`]);;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ENTRIES =
  let chunk = "rodata_s2n_supported_extensions" in
  let base = layout chunk in
  let th1 = REWRITE_RULE
   [s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk; bytes_loaded;
    READ_BYTELIST_EQ_BYTES]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let th2 = UNDISCH(CONV_RULE (RAND_CONV
   (DEPTH_CONV LENGTH_CONV THENC REWRITE_CONV[] THENC
    REWRITE_CONV[num_of_bytelist] THENC DEPTH_CONV WORD_NUM_RED_CONV THENC
    NUM_REDUCE_CONV)) th1) in
  let n = snd(dest_pair(rand(rand(rand(rator(lhand(concl th2))))))) in
  let addr_conv t =
    if is_comb t &&
       (try fst(dest_const(fst(strip_comb t))) = "word_add"
        with Failure _ -> false)
    then (REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV) t
    else failwith "addr_conv" in
  let entry i =
    let th3 = SPECL [mk_comb(`word:num->int64`,
                       mk_binop `(+):num->num->num` `pc:num`
                        (mk_small_numeral base));
                     n; rand(concl th2); mk_small_numeral(2 * i);
                     `s:armstate`]
                    S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_BYTES16 in
    let th4 = MP th3 (CONJ th2 (EQT_ELIM(NUM_REDUCE_CONV
                (rand(lhand(concl th3)))))) in
    CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
               LAND_CONV(ONCE_DEPTH_CONV addr_conv)) th4 in
  let k = dest_small_numeral n / 2 in
  GEN_ALL(DISCH_ALL(end_itlist CONJ (map entry (0--(k - 1)))));;

(* The values of the entries, from the definition of the list               *)

let s2n_extension_supported_iana_value_to_id_entries =
  map (dest_small_numeral o rand)
      (dest_list(rhs(concl s2n_supported_extensions_gcc13_O2)));;

(* ------------------------------------------------------------------------- *)
(* The search loop. ytm is iana (the low half of x0), assumed to be at least *)
(* 60, from which the theorems ~(val iana = c) for the entries c < 60 come   *)
(* (S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_SMALL f applies f to them).    *)
(* The branch on an entry is resolved with these and the case splits on the  *)
(* entries of 60 or more. The iteration for the entry i takes the steps      *)
(* 10 + 6 i to 15 + 6 i, after the comparison of iana with 59.               *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_SMALL f =
  let ytm = `val(word_zx (x0:int64):int16)` in
  let bound = mk_neg(mk_binop `(<):num->num->bool` ytm `60`) in
  let small = filter (fun c -> c < 60)
                s2n_extension_supported_iana_value_to_id_entries in
  FIRST_ASSUM(fun bth ->
    if concl bth = bound then
      f (map (fun c ->
           let ctm = mk_small_numeral c in
           MP (SPECL [ytm; ctm] S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_NE)
              (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<):num->num->bool` ctm `60`))) bth))
         small)
    else NO_TAC);;

(* The conditional branch at the current state, its condition simplified by  *)
(* conv and rewritten with ths and the assumptions                           *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_PC_TAC conv ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    CONV_TAC(LAND_CONV(RAND_CONV conv)) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

(* The same for the branches of the loop, which rewrites the condition with *)
(* the case splits and the theorems for the entries < 60 only (rewriting    *)
(* with all the assumptions makes the later steps very slow)                *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_LOOP_PC_TAC =
  let ytm = `val(word_zx (x0:int64):int16)` in
  let is_case t =
    (is_eq t && lhand t = ytm) ||
    (is_neg t && is_eq(dest_neg t) && lhand(dest_neg t) = ytm) in
  S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_SMALL (fun ths ->
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let cases = filter (is_case o concl) (map snd asl) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct then
          ASSUME_TAC(CONV_RULE(RAND_CONV
           (S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_COND_CONV THENC
            REWRITE_CONV (ths @ cases))) th)
        else failwith "the PC")));;

(* The end of a path of the loop: the membership of iana in the list and its *)
(* index, by evaluation                                                      *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_LOOP_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[MEM] THEN
  SIMP_TAC[S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_WEQ; ARITH] THEN
  S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_SMALL ASM_REWRITE_TAC THEN
  CONV_TAC WORD_RULE;;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_LOOP_TAC (ex,cs) =
  let ytm = `val(word_zx (x0:int64):int16)`
  and entries = s2n_extension_supported_iana_value_to_id_entries in
  let last = length entries - 1
  and branch = S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_LOOP_PC_TAC
  and finish = S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_LOOP_FINAL_TAC in
  let rec loop i =
    let k = 10 + 6 * i and c = el i entries in
    let found =
      ARM_STEPS_TAC ex ((k + 3)--(k + 6)) THEN finish
    and next =
      ARM_STEPS_TAC ex ((k + 3)--(k + 5)) THEN
      (if i = last then
         ARM_STEPS_TAC ex [k + 6] THEN
         S2N_ERROR_REPORT_TAC (ex,cs) (k + 7) THEN
         ARM_STEPS_TAC ex ((k + 35)--(k + 38)) THEN finish
       else loop (i + 1)) in
    ARM_STEPS_TAC ex [k; k + 1; k + 2] THEN
    (if c < 60 then branch THEN next
     else ASM_CASES_TAC (mk_eq(ytm,mk_small_numeral c)) THEN
          branch THENL [found; next]) in
  loop 0;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = prove(
S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 ,let ex = S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let ytm = `val(word_zx (x0:int64):int16)` in
  let branch = S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_PC_TAC in
  (* The steps up to the comparison of iana with 59 (resolved by the case   *)
  (* split on it)                                                          *)
  let prefix =
    S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN ARM_STEPS_TAC ex [5] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (6--9) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ZX_ZX;
      S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_AND]) THEN
    branch ALL_CONV
     [S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_HI59;
      S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_VAL;
      ARITH_RULE `59 < n <=> ~(n < 60)`]
  and finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ZX_CONV THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`iana:int16`; `out:int64`; `ids:num->byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL out *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN finish;
    ALL_TAC] THEN
  (* iana as the low half of X0 *)
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `iana:int16 = word_zx(x0:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read (W0 :> bottom_16) s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                    DIMINDEX_16] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(word_zx (x0:int64):int16) < 60` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The load from the table in the writable data, with the byte for    *)
    (* iana at the address that the load computes                         *)
    prefix THEN
    ARM_STEPS_TAC ex [10; 11] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex [12] THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term ((=) `ids:num->byte`)) (concl th)
      then FIRST_ASSUM(fun bth ->
             if concl bth = mk_binop `(<):num->num->bool` ytm `60`
             then ASSUME_TAC(REWRITE_RULE
                   [GSYM S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_TABLE_ADDR]
                   (MP (SPEC ytm th) bth))
             else NO_TAC)
      else failwith "the table") THEN
    ARM_STEPS_TAC ex (13--16) THEN
    ASM_CASES_TAC `ids(val(word_zx (x0:int64):int16)):byte = word 21` THEN
    branch S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_COND_CONV [] THENL
     [(* The id of an unsupported extension *)
      ARM_STEPS_TAC ex [17] THEN S2N_ERROR_REPORT_TAC (ex,cs) 18 THEN
      ARM_STEPS_TAC ex (46--49) THEN finish;
      ARM_STEPS_TAC ex (17--19) THEN finish];
    (* The search in the table of the image *)
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_ENTRIES) THEN
    prefix THEN S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_LOOP_TAC (ex,cs)]);;
