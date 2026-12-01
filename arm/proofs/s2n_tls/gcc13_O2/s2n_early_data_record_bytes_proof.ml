(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_early_data_record_bytes_spec.ml: the          *)
(* conditions of the conditional frame (a NULL conn, a negative length, the  *)
(* result of s2n_is_early_data_io) and those of the facts about the          *)
(* configuration and the first PSK are split first; then each path is        *)
(* simulated by S2N_RUN_TAC, with the branches resolved by case splits       *)
(* (BRANCH_TAC, as in s2n_connection_get_max_early_data_size_proof.ml), and  *)
(* the outcomes of s2n_connection_get_max_early_data_size split before its   *)
(* call (in its handler). The carry of ADDS and the condition HI of the      *)
(* final CMP are resolved with CARRY and HI.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_record_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_early_data_record_bytes"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The slot of the limit in the frame is not NULL.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_EDRB_OUT = prove
 (`!sp:int64. nonoverlapping (word_sub sp (word 224),224) (word 0,1)
              ==> ~(word_add (word_sub sp (word 48)) (word 44) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`220`; `0`]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* A branch on a condition c of the PC: split on c (in the form that the     *)
(* rewrites give it) unless it or its negation is an assumption, and resolve *)
(* the PC; it fails if the PC stays conditional.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_EDRB_PC_THS = [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];;

let s2n_edrb_pc (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_EDRB_BRANCH_TAC ths =
  W(fun (asl,w) ->
    let c,_ = dest_cond(s2n_edrb_pc (asl,w)) in
    let c' = rhs(concl(REWRITE_CONV (S2N_EDRB_PC_THS @ ths) c)) in
    let known = exists (fun (_,th) -> let t = concl th in
                          t = c' || t = mk_neg c' ||
                          (is_neg c' && t = dest_neg c')) asl in
    (if known then ALL_TAC
     else ASM_CASES_TAC (if is_neg c' then dest_neg c' else c')) THEN
    S2N_PC_TAC (S2N_EDRB_PC_THS @ ths) THEN
    W(fun g -> if is_cond(s2n_edrb_pc g)
               then FAIL_TAC "S2N_EDRB_BRANCH_TAC: unresolved"
               else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The sum without carry, and the zero extension of the limit.               *)
(* ------------------------------------------------------------------------- *)

let S2N_EDRB_ADD = prove
 (`!x y:int64. ~(2 EXP 64 <= val x + val y)
               ==> val(word_add x y) = val x + val y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_EDRB_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let S2N_EDRB_HI = prove
 (`!a b:int64. val b <= val a /\ ~(a = b) <=> val b < val a`,
  REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC);;

(* The condition HI of the final comparison in the form of the statement,    *)
(* for a sum without carry                                                   *)

let S2N_EDRB_FIX_TAC =
  W(fun (asl,w) ->
    let ovf = `2 EXP 64 <= val(eb:int64) + val(n:int64)` in
    let addths =
      if exists (fun (_,th) -> concl th = mk_neg ovf) asl
      then [MATCH_MP S2N_EDRB_ADD (ASSUME (mk_neg ovf))] else [] in
    RULE_ASSUM_TAC(fun th ->
      if can (find_term (fun x -> is_var x && type_of x = `:armstate`))
             (concl th)
      then th
      else REWRITE_RULE([S2N_EDRB_HI; S2N_EDRB_ZX] @ addths) th));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let io = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
             S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let gmax = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_is_early_data_io",
    (fun k -> io [`conn:int64`; `fl:int32`; `mode:int32`; `eds:int32`;
                  `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
                  `pc:num`; `read X30 s`; `read SP s`] k);
    layout "s2n_connection_get_max_early_data_size",
    (fun k ->
       ASM_CASES_TAC `bit 10 (fl:int32)` THEN
       ASM_CASES_TAC `plen:int32 = word 0` THEN
       W(fun (asl,w) ->
         if exists (fun (_,th) -> concl th = `plen:int32 = word 0`) asl
         then ALL_TAC
         else ASM_CASES_TAC
               `s2n_max_early_data_array_ok_gcc13_O2 psize pg plen es`) THEN
       gmax [`conn:int64`; `read X1 s`; `fl:int32`; `cfg:int64`;
             `cmax:int32`; `smax:int32`; `pdata:int64`; `psize:int32`;
             `pg:byte`; `plen:int32`; `es:int32`; `ptype:int32`;
             `pmax:int32`; `mode:int32`; `htype:int32`; `pc:num`;
             `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
             `ea:int64`; `el:num`; `ev:num`] k)]) in
  let final =
    S2N_EDRB_FIX_TAC THEN S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let rec go g =
    (run THEN
     W(fun g' -> if is_cond(s2n_edrb_pc g')
                 then S2N_EDRB_BRANCH_TAC [] THEN go
                 else final)) g in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `n:int64`; `eb:int64`; `fl:int32`;
    `mode:int32`; `eds:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `cfg:int64`; `cmax:int32`; `smax:int32`; `pdata:int64`;
    `psize:int32`; `pg:byte`; `plen:int32`; `es:int32`; `ptype:int32`;
    `pmax:int32`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let hb,rest = CONJ_PAIR rest in
    let mb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC hb THEN ASSUME_TAC mb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN init THEN go;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `mt = s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
          (val(mn:int32))` THEN
  ASM_CASES_TAC `bit 63 (n:int64)` THEN ASM_REWRITE_TAC[] THENL
   [(* A negative length *)
    STRIP_TAC THEN init THEN go;
    ALL_TAC] THEN
  ASM_CASES_TAC `s2n_early_data_io_gcc13_O2 mt fl mode eds` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* Not early data *)
    STRIP_TAC THEN init THEN go] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `pdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_EDRB_OUT) THEN
  init THEN go);;
