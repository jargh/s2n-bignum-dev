(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tools shared by the proofs of this build: the contracts of __tls_get_addr *)
(* for s2n_errno and the debug information, the simulation of error reports, *)
(* of 32-bit arguments and of whole paths (S2N_RUN_TAC), the end of a path   *)
(* (S2N_FINAL_TAC), and a few lemmas.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The contract of __tls_get_addr for one thread-local variable, from        *)
(* tls_get_addr_contract f ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb): the     *)
(* theorem !returnaddress. ensures ... for the variable whose tls_index pair *)
(* is at idx and which is at var.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS_VAR_CONTRACT th idx var =
  let th1 = REWRITE_RULE[tls_get_addr_contract] th in
  let th2 = SPECL [idx; var] th1 in
  GEN_ALL(MP (SPEC_ALL th2)
   (EQT_ELIM(REWRITE_CONV[s2n_tls_vars_gcc13_O2; MEM; PAIR_EQ]
     (lhand(concl(SPEC_ALL th2))))));;

(* The assumptions "tls_dbg" and "tls_errno" for the debug information (by  *)
(* the pair that error reports use) and s2n_errno, from the contract th.    *)

let S2N_TLS_CONTRACTS_TAC th =
  LABEL_TAC "tls_dbg" (S2N_TLS_VAR_CONTRACT th
     `word(pc + got_tls_s2n_debug_info_2):int64`
     `word_add (tlsb:int64) (word tls_s2n_debug_info)`) THEN
  LABEL_TAC "tls_errno" (S2N_TLS_VAR_CONTRACT th
     `word(pc + got_tls_s2n_errno):int64`
     `word_add (tlsb:int64) (word tls_s2n_errno)`);;

(* ------------------------------------------------------------------------- *)
(* An error report, as the compiler emits it at the place of an error: the   *)
(* address of the debug information from __tls_get_addr, the two pointers of *)
(* the debug information stored there, the address of s2n_errno from        *)
(* __tls_get_addr, the error code (MOV and MOVK) stored there, and the call  *)
(* of s2n_calculate_stacktrace. S2N_ERROR_REPORT_TAC (execth,cstac) k does   *)
(* the 28 steps from the ADRP at step k up to the return of                  *)
(* s2n_calculate_stacktrace, with cstac its S2N_SUBROUTINE_SIM_TAC.          *)
(* ------------------------------------------------------------------------- *)

let S2N_ERROR_REPORT_TAC (ex,cstac) k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 2)) THEN S2N_PLT_TAC ex (k + 2) THEN
  S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] (k + 7) THEN
  ARM_STEPS_TAC ex ((k + 8)--(k + 10)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 11)--(k + 14)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 15)--(k + 16)) THEN S2N_PLT_TAC ex (k + 16) THEN
  S2N_CALL_TAC "tls_errno" ex [`read X30 s`] (k + 21) THEN
  ARM_STEPS_TAC ex ((k + 22)--(k + 26)) THEN
  cstac [`pc:num`; `read X30 s`] (k + 27);;

(* The S2N_SUBROUTINE_SIM_TAC for s2n_calculate_stacktrace in execth        *)

let S2N_CALCULATE_STACKTRACE_TAC execth =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, execth,
    S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* S2N_WARG_TAC w x: the 32-bit argument w, given by an assumption           *)
(* read Wn s0 = w, is the low half of the ghost x of read Xn; substitute     *)
(* word_zx x for w (as the proof of s2n_blob_init does).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_WARG_TAC w x =
  SUBGOAL_THEN (mk_eq(w,mk_comb(`word_zx:int64->int32`,x)))
   SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = w &&
      (match lhand(concl th) with
         Comb(Comb(Const("read",_),_),Var("s0",_)) -> true
       | _ -> false))) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    MESON_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* S2N_JOINED_ERROR_REPORT_TAC: an error report that, after the ADRPs and    *)
(* ADDs of its debug strings, branches into the code of another one: the 29  *)
(* steps from the ADRP at step k to the return of s2n_calculate_stacktrace,  *)
(* as S2N_ERROR_REPORT_TAC with one more step for the branch.                *)
(* ------------------------------------------------------------------------- *)

let S2N_JOINED_ERROR_REPORT_TAC (ex,cstac) k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 2)) THEN S2N_PLT_TAC ex (k + 2) THEN
  S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] (k + 7) THEN
  ARM_STEPS_TAC ex ((k + 8)--(k + 10)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 11)--(k + 15)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 16)--(k + 17)) THEN S2N_PLT_TAC ex (k + 17) THEN
  S2N_CALL_TAC "tls_errno" ex [`read X30 s`] (k + 22) THEN
  ARM_STEPS_TAC ex ((k + 23)--(k + 27)) THEN
  cstac [`pc:num`; `read X30 s`] (k + 28);;

(* ------------------------------------------------------------------------- *)
(* S2N_RUN_TAC (execth,subs) simulates, from the current state sN of the     *)
(* goal eventually arm P sN, one instruction at a time while the PC of the   *)
(* current state has the form word(pc + n) for a numeral n: S2N_ADRP_TAC     *)
(* after an ADRP, the PLT stub of __tls_get_addr and its contract (the       *)
(* assumption labelled tls_dbg or tls_errno, by the value of X0) at          *)
(* plt_tls_get_addr, and f k, with k the step after the bl, at the entry n   *)
(* of a function in the image for a pair (n,f) in subs (e.g. an              *)
(* S2N_SUBROUTINE_SIM_TAC). It stops at a branch that the simulation could   *)
(* not resolve, or at the return (the PC is then returnaddress).             *)
(* ------------------------------------------------------------------------- *)

let S2N_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* S2N_PC_TAC ths rewrites the PC of the current state with ths and the      *)
(* assumptions, to resolve a branch on a condition that they decide.         *)

let S2N_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

(* Linear arithmetic with the assumptions about numbers, including those     *)
(* about val (which SIMPLE_ARITH_TAC leaves out), but not about states.      *)

let (S2N_VAL_ARITH_TAC:tactic) =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="]
  and avoiders = ["read"; "write"; "word"] in
  let avoiderp tm =
    match tm with Const(n,_) -> mem n avoiders | _ -> false in
  let filtered tm =
    (is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm))) &&
    not(can (find_term avoiderp) tm) in
  W(fun (asl,w) ->
    let asl' = filter (fun (_,th) -> filtered(concl th)) asl in
    MAP_EVERY (MP_TAC o snd) asl' THEN CONV_TAC ARITH_RULE);;

(* ------------------------------------------------------------------------- *)
(* The end of a path. ENSURES_FINAL_STATE_TAC leaves the frame condition     *)
(* when callees wrote the stack below the frame of the function: the stores  *)
(* at word_sub stackpointer (word k) for different k cannot be compared by   *)
(* SUBSUMED_MAYCHANGE_TAC, so S2N_MONOTONE_MAYCHANGE_TAC puts all addresses  *)
(* relative to the stack pointer in the form word_add stackpointer (word n)  *)
(* first.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_STACK_ADDR_CONV =
  let pth = WORD_RULE `word_sub (x:int64) y = word_add x (word_neg y)` in
  GEN_REWRITE_CONV TOP_DEPTH_CONV [pth] THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM WORD_ADD_ASSOC] THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let S2N_MONOTONE_MAYCHANGE_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC S2N_STACK_ADDR_CONV THEN
  SUBSUMED_MAYCHANGE_TAC;;

let S2N_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the condition HI (C set and Z clear) after a CMP a, b; the        *)
(* double zero extension of a 32-bit value through a 64-bit register; the    *)
(* 24 bytes of a blob as the three 64-bit words that the code copies.        *)
(* ------------------------------------------------------------------------- *)

let S2N_WORD_HI_LEMMA = prove
 (`!a b:N word.
     (&(val a) - &(val b):int = &(val(word_sub a b)) /\
      ~(val(word_sub a b) = 0)) <=> val b < val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC(TAUT `~p /\ ~q ==> (p /\ r <=> q)`) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MP_TAC(ISPEC `b:N word` VAL_BOUND) THEN
    SIMP_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
    DISCH_TAC THEN MATCH_MP_TAC(INT_ARITH
     `~(x = &0) ==> ~(a - b:int = a + (x - b))`) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; EXP_EQ_0; ARITH_EQ]]);;

let WORD_ZX_ZX_32_64 = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;


let S2N_READ_BYTES24 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,24)) s =
     val(read (memory :> bytes64 a) s) +
     2 EXP 64 * val(read (memory :> bytes64 (word_add a (word 8))) s) +
     2 EXP 128 * val(read (memory :> bytes64 (word_add a (word 16))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64;
              ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `24 = 8 + 16`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `16 = 8 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
