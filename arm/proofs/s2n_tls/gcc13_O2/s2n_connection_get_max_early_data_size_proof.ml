(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_get_max_early_data_size_spec.ml:   *)
(* the conditions of the conditional frame (NULL conn or out) are split      *)
(* first; then, on the main path, the branches on the flag, a NULL           *)
(* configuration, an empty list, the mode, the validity of the array, a NULL *)
(* first element, the type of the PSK and the result of                      *)
(* s2n_handshake_type_check_flag, each by a case split before the branch or  *)
(* the call it depends on, with S2N_RUN_TAC between them. s2n_array_get is   *)
(* used through a corollary of its theorem for the index 0 with its outcomes *)
(* merged into success for a valid array and failure otherwise (ARRAY_GET).  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_max_early_data_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_get_max_early_data_size"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* s2n_array_get for the index 0 of a nonempty array that is not NULL and an *)
(* output that is not NULL: success with the address of the first element    *)
(* exactly if the array is valid.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CGMEDS_ARRAY_GET =
  let th = SPECL [`array:int64`; `word 0:int32`]
             S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs,body = strip_forall(concl th) in
  let hyps,ens = dest_imp body in
  let ensc,eargs = strip_comb ens in
  let stp,p,q,c = match eargs with [a;b;d;e] -> a,b,d,e
                  | _ -> failwith "S2N_CGMEDS_ARRAY_GET" in
  let q' =
   `\s. read PC s = returnaddress /\
        (if s2n_max_early_data_array_ok_gcc13_O2 size g len es
         then read X0 s = word 0 /\
              read (memory :> bytes64 ep) s = data
         else read X0 s = word 0xffffffff /\
              (read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_SAFETY \/
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_INTEGER_OVERFLOW))` in
  let extra = `~(array:int64 = word 0) /\ ~(ep:int64 = word 0) /\
               ~(len:int32 = word 0)` in
  let stmt = list_mk_forall(`array:int64`::vs,
               mk_imp(mk_conj(extra,hyps),
                      list_mk_comb(ensc,[stp;p;q';c]))) in
  prove(stmt,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[s2n_max_early_data_array_ok_gcc13_O2; VAL_WORD_0;
                  MULT_CLAUSES; WORD_ADD_0] THEN
      SUBGOAL_THEN `~(val(len:int32) <= 0)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REWRITE_TAC[LE; VAL_EQ_0]; ALL_TAC] THEN
      MAP_EVERY ASM_CASES_TAC
       [`es:int32 = word 0`; `2 EXP 32 <= val(len:int32) * val(es:int32)`;
        `val(size:int32) < val(len:int32) * val(es:int32)`;
        `size:int32 = word 0`; `bit 0 (g:byte)`] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MATCH_MP_TAC(SPECL vs th) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The flag NEGOTIATED as the code tests it, and the unsigned comparison of  *)
(* CSEL ... LS.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CGMEDS_FLAG = prove
 (`!x:int32. word_and (word 1) x = word 0 <=> ~bit 0 x`,
  BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* The field address of the list of PSKs and the slot of the element in the  *)
(* frame are not NULL.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CGMEDS_NONZERO = prove
 (`!(conn:int64) k n.
     val conn + n <= 2 EXP 64 /\ ~(conn = word 0) /\ k < n
     ==> ~(word_add conn (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(conn:int64) + k) MOD 2 EXP 64 = val conn + k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_CGMEDS_EP = prove
 (`!sp:int64. nonoverlapping (word_sub sp (word 176),176) (word 0,1)
              ==> ~(word_add (word_sub sp (word 64)) (word 56) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`168`; `0`]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The fact read Wn s = v from read Xn s = word v (for the 32-bit arguments  *)
(* of the callees).                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CGMEDS_WFACT_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    ASSUME_TAC(CONV_RULE(RAND_CONV(TRY_CONV WORD_REDUCE_CONV)) wth));;

(* ------------------------------------------------------------------------- *)
(* A branch on a condition c of the PC: split on c (in the form that the     *)
(* rewrites give it) unless it or its negation is an assumption, and resolve *)
(* the PC; it fails if the PC stays conditional.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CGMEDS_PC_THS = [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];;

let s2n_cgmeds_pc (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_CGMEDS_BRANCH_TAC =
  W(fun (asl,w) ->
    let c,_ = dest_cond(s2n_cgmeds_pc (asl,w)) in
    let c' = rhs(concl(REWRITE_CONV S2N_CGMEDS_PC_THS c)) in
    let known = exists (fun (_,th) -> let t = concl th in
                          t = c' || t = mk_neg c' ||
                          (is_neg c' && t = dest_neg c')) asl in
    (if known then ALL_TAC
     else ASM_CASES_TAC (if is_neg c' then dest_neg c' else c')) THEN
    S2N_PC_TAC S2N_CGMEDS_PC_THS THEN
    W(fun g -> if is_cond(s2n_cgmeds_pc g)
               then FAIL_TAC "S2N_CGMEDS_BRANCH_TAC: unresolved"
               else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The unsigned comparison of CMP and CSEL ... LS, and the end of a path.    *)
(* ------------------------------------------------------------------------- *)

let S2N_CGMEDS_LS = prove
 (`!a b:int32.
     ~(&(val a) - &(val b):int = &(val(word_sub a b)) /\
       ~(val(word_sub a b) = 0)) <=> val a <= val b`,
  REWRITE_TAC[S2N_WORD_HI_LEMMA; NOT_LT]);;

let S2N_CGMEDS_FINAL_TAC =
  S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_max_early_data_size_gcc13_O2; GSYM S2N_CGMEDS_FLAG;
              WORD_ZX_ZX_32_64; S2N_CGMEDS_LS] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let aget = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
               S2N_CGMEDS_ARRAY_GET) in
  let cflag = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_array_get",
    (fun k ->
      ASM_CASES_TAC `s2n_max_early_data_array_ok_gcc13_O2 psize pg len es`
      THEN S2N_CGMEDS_WFACT_TAC 1 THEN
      aget [`word_add conn (word 1552):int64`; `read X2 s`; `pdata:int64`;
            `psize:int32`; `pg:byte`; `len:int32`; `es:int32`; `pc:num`;
            `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
            `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_handshake_type_check_flag",
    (fun k ->
      ASM_CASES_TAC `word_and (word 1) (htype:int32) = word 0` THEN
      S2N_CGMEDS_WFACT_TAC 1 THEN
      cflag [`conn:int64`; `word 1:int32`; `htype:int32`; `pc:num`;
             `read X30 s`] k)]) in
  let rec go g =
    (run THEN
     W(fun g' -> if is_cond(s2n_cgmeds_pc g')
                 then S2N_CGMEDS_BRANCH_TAC THEN go
                 else S2N_CGMEDS_FINAL_TAC)) g in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `fl:int32`; `cfg:int64`;
    `cmax:int32`; `smax:int32`; `pdata:int64`; `psize:int32`; `pg:byte`;
    `len:int32`; `es:int32`; `ptype:int32`; `pmax:int32`; `mode:int32`;
    `htype:int32`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN init THEN go;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL out *)
    STRIP_TAC THEN init THEN go;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The cases of the facts about the configuration and the first PSK *)
  (ASM_CASES_TAC `bit 10 (fl:int32)` THEN ASM_REWRITE_TAC[] THENL
    [ALL_TAC; ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[]])
  THEN
  (ASM_CASES_TAC `len:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
    [ALL_TAC; ASM_CASES_TAC `pdata:int64 = word 0` THEN ASM_REWRITE_TAC[]])
  THEN
  STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP S2N_CGMEDS_NONZERO (CONJ
    (ASSUME `val(conn:int64) + s2n_connection_size <= 2 EXP 64`)
    (CONJ (ASSUME `~(conn:int64 = word 0)`) (ARITH_RULE `1552 < 4280`))))
  THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CGMEDS_EP) THEN
  init THEN go);;
