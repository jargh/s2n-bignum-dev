(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_hello_get_parsed_extension_spec.ml:    *)
(* the error reports for a NULL list or out, then the call of                *)
(* s2n_extension_supported_iana_value_to_id (by the cases of its             *)
(* postcondition: a supported type below 60 or not, an unsupported type     *)
(* below 60 or not), after which the id in the byte at sp + 63 is the id of  *)
(* the type (for a type of 60 or more, from the index that the callee gives  *)
(* and the distinct values of the list); then the entry of the id (its       *)
(* address 32 id by UBFIZ, normalized at once), the test of its data pointer *)
(* and the comparison of its type with the 32-bit argument, which the proof  *)
(* takes as the low half of the ghost x0 of x0.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_get_parsed_extension_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CHGPE_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_hello_get_parsed_extension"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The ids: below 21 just for the supported types, 21 otherwise, the id of  *)
(* the entry k of the list is k, and a byte below 21 is not 21.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CHGPE_INDEX_BOUND = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; LT_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LT_0; LT_SUC]);;

let S2N_CHGPE_INDEX_LE = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0; LE_SUC]);;

let S2N_CHGPE_ID_LT = prove
 (`!t. s2n_extension_id_gcc13_O2 t < 21 <=>
       MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_CHGPE_INDEX_BOUND) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_CHGPE_ID_21 = prove
 (`!t. ~MEM t s2n_supported_extensions_gcc13_O2
       ==> s2n_extension_id_gcc13_O2 t = 21`,
  GEN_TAC THEN REWRITE_TAC[GSYM S2N_CHGPE_ID_LT] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_CHGPE_INDEX_LE) THEN
  REWRITE_TAC[s2n_extension_id_gcc13_O2; s2n_supported_extensions_gcc13_O2;
              LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_CHGPE_EL_ID = prove
 (`!k. k < 21
       ==> s2n_extension_id_gcc13_O2
            (EL k s2n_supported_extensions_gcc13_O2) = k`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2; s2n_supported_extensions_gcc13_O2]
  THEN
  CONV_TAC(EXPAND_CASES_CONV THENC
           ONCE_DEPTH_CONV EL_CONV THENC
           REWRITE_CONV[s2n_extension_index_gcc13_O2] THENC
           DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV[] THENC
           NUM_REDUCE_CONV));;

let S2N_CHGPE_BYTE21 = prove
 (`!k. k < 21 ==> ~(word k:byte = word 21)`,
  CONV_TAC(EXPAND_CASES_CONV THENC DEPTH_CONV WORD_RED_CONV));;

(* ------------------------------------------------------------------------- *)
(* The address of the entry (UBFIZ of the id byte), the comparison of the    *)
(* type of the entry with the argument (zero extensions through w0, x0 and  *)
(* w20, x20), and the slot of the id in the frame (not NULL as the stack is  *)
(* aligned).                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CHGPE_UBFIZ = prove
 (`!k. k < 21
       ==> word_shl (word_subword (word_zx (word_zx (word k:byte):int32):int64)
                       (0,8):int64) 5 = word(32 * k)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_CHGPE_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_CHGPE_ZX_CONV =
  SIMP_CONV[S2N_CHGPE_ZX_GEN; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_CHGPE_TYPE_EQ = prove
 (`!(e:int16) (x:int64).
     val(word_sub (word_zx(word_zx(word_zx e:int32):int64):int32)
                  (word_zx(word_zx(word_zx x:int32):int64):int32)) = 0 <=>
     val e = val(word_zx x:int32)`,
  REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV S2N_CHGPE_ZX_CONV) THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32] THEN
  MP_TAC(ISPEC `e:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CHGPE_SLOT_NONZERO = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 64)) (word 63) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_sub sp (word 64)) (word 63):int64 = word_sub sp (word 1)`;
   WORD_SUB_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[aligned; DIMINDEX_64; VAL_WORD_1] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Simulation: the callee-saved registers, the run to the end of a path      *)
(* (error reports included), the call of the callee with the slot of the id, *)
(* and the end of a path.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHGPE_PRESERVE_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21`;;

let S2N_CHGPE_CS = S2N_CALCULATE_STACKTRACE_TAC S2N_CHGPE_EXEC;;

let S2N_CHGPE_RUN_TAC =
  S2N_RUN_TAC (S2N_CHGPE_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_CHGPE_CS [`pc:num`; `read X30 s`] k)]);;

let S2N_CHGPE_CALL_TAC =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_CHGPE_EXEC,
    S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`iana:int16`;
    `word_add (word_sub stackpointer (word 64)) (word 63):int64`;
    `(\i. word(s2n_extension_id_gcc13_O2(word i))):num->byte`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 13;;

let S2N_CHGPE_FINISH_TAC =
  S2N_CHGPE_RUN_TAC THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  CONV_TAC WORD_RULE;;

(* A supported type: its id, at the call (the error case of the callee for  *)
(* a type below 60 rewritten away)                                           *)

let S2N_CHGPE_ID_TAC =
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_CHGPE_ID_LT]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_VAL]) THEN
  ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_CHGPE_BYTE21 th])
    else NO_TAC);;

(* The id is in the slot: the entry of the id, its data pointer and its type *)

let S2N_CHGPE_ENTRY_TAC =
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `edata:num->int64`)) (concl th)
    then MP_TAC(SPEC `id:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ARM_STEPS_TAC S2N_CHGPE_EXEC (14--17) THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_CHGPE_UBFIZ th]) else NO_TAC) THEN
  SUBGOAL_THEN
   `read (memory :> bytes16 (word_add (word_add list (word(32 * id)))
                                      (word 24))) s17 =
    (etype:num->int16) id`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
  ARM_STEPS_TAC S2N_CHGPE_EXEC (18--19) THEN
  ASM_CASES_TAC `(edata:num->int64) id = word 0` THEN
  S2N_PC_TAC[VAL_EQ_0] THENL
   [S2N_CHGPE_FINISH_TAC;
    ARM_STEPS_TAC S2N_CHGPE_EXEC (20--22) THEN
    ASM_CASES_TAC
     `val((etype:num->int16) id) = val(word_zx (x0:int64):int32)` THEN
    S2N_PC_TAC[S2N_CHGPE_TYPE_EQ] THEN S2N_CHGPE_FINISH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_GET_PARSED_EXTENSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_HELLO_GET_PARSED_EXTENSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`t:int32`; `list:int64`; `out:int64`;
    `edata:num->int64`; `etype:num->int16`; `pc:num`; `returnaddress:int64`;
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
  ASM_CASES_TAC `list:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CHGPE_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_CHGPE_FINISH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(list:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CHGPE_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_CHGPE_FINISH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
      can (find_term ((=) `list:int64`)) (lhand(concl th))
    then MP_TAC th else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CHGPE_SLOT_NONZERO o check (fun th ->
    concl th = `aligned 16 (stackpointer:int64)`)) THEN
  S2N_CHGPE_PRESERVE_TAC THEN GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `t:int32` `x0:int64` THEN
  ARM_STEPS_TAC S2N_CHGPE_EXEC (1--12) THEN
  SUBGOAL_THEN
   `read (W0 :> bottom_16) s12 = word_zx(word_zx (x0:int64):int32):int16`
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf;
                READ_SUBWORD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  ABBREV_TAC `iana = word_zx(word_zx (x0:int64):int32):int16` THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `val(iana:int16) < 60` THENL
   [(* A supported type below 60: the id from the table *)
    S2N_CHGPE_CALL_TAC THEN S2N_CHGPE_ID_TAC THEN S2N_CHGPE_ENTRY_TAC;
    (* A supported type of 60 or more: the index of the search is the id *)
    S2N_CHGPE_CALL_TAC THEN S2N_CHGPE_ID_TAC THEN
    SUBGOAL_THEN
     `read (memory :> bytes8 (word_add (word_sub stackpointer (word 64))
                                       (word 63))) s13 = word id`
    ASSUME_TAC THENL
     [MP_TAC(SPEC
       `val(read (memory :> bytes8 (word_add (word_sub stackpointer (word 64))
                                             (word 63))) s13)`
        S2N_CHGPE_EL_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    S2N_CHGPE_ENTRY_TAC;
    (* An unsupported type below 60: the id 21 from the table *)
    FIRST_ASSUM(fun th -> if concl th =
        `~MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
      then ASSUME_TAC(MATCH_MP S2N_CHGPE_ID_21 th) else NO_TAC) THEN
    S2N_CHGPE_CALL_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_cond(concl th) then
      FIRST_ASSUM(fun th21 -> if concl th21 =
          `s2n_extension_id_gcc13_O2 iana = 21`
        then STRIP_ASSUME_TAC(REWRITE_RULE[WORD_VAL; th21] th) else NO_TAC)
      else NO_TAC) THEN
    S2N_CHGPE_FINISH_TAC;
    (* An unsupported type of 60 or more *)
    S2N_CHGPE_CALL_TAC THEN S2N_CHGPE_FINISH_TAC]);;
