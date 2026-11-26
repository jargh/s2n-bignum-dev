(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_read_bytes_spec.ml. Of the five error *)
(* reports in the code, four can happen: for NULL data, a NULL stuffer, too  *)
(* few bytes and a NULL data pointer of the blob (after the store of the     *)
(* read cursor); the fifth, after a failed s2n_ensure_memmove_trace, cannot, *)
(* and neither can the returns after a failed s2n_blob_validate. The         *)
(* function returns 0 without calling s2n_ensure_memmove_trace for a size of *)
(* zero.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_READ_BYTES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_read_bytes"; "plt_tls_get_addr"];;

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
(* Lemmas: the condition HI (C set and Z clear) after a CMP a, b, the        *)
(* double zero extension of a 32-bit value through a 64-bit register, the   *)
(* address of the bytes read (computed from the advanced read cursor) and   *)
(* its being non-NULL.                                                       *)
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

let S2N_CURSOR_LEMMA = prove
 (`!rc size:int32.
     val rc + val size < 2 EXP 32
     ==> word_sub (word_zx (word_add size rc):int64) (word_zx size) =
         word(val rc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_NONNULL_LEMMA = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32).
     ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
     val rc < val bsize
     ==> ~(word_add bdata (word(val rc)) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `val(rc:int32) < 2 EXP 64 /\ val(bdata:int64) + val rc < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_READ_BYTES_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and mt = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k);
    layout "s2n_ensure_memmove_trace",
    (fun k -> mt [`data:int64`;
                  `word_add (bdata:int64) (word(val(rc:int32))):int64`;
                  `word_zx(word_zx (x2:int64):int32):int64`; `x:num`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]) in
  (* The start of a path, with the size as the low half of X2 *)
  let init =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `size:int32 = word_zx(x2:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `read W2 s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN
      MESON_TAC[];
      ALL_TAC]
  and preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2`
  and hi = S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA]
  and finish =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; READ_MEMORY_BYTES_TRIVIAL] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `data:int64`; `size:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `x:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  (* NULL data or a NULL stuffer *)
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(data:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  preserve THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Too few bytes before the write cursor *)
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + val(size:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(word_sub wc rc:int32) < val(size:int32)`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
      S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    init THEN run THEN hi THEN run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(val(word_sub wc rc:int32) < val(size:int32)) /\
    val rc + val size <= val wc`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  (* A NULL data pointer of the blob, after the store of the read cursor *)
  ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [init THEN run THEN hi THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bdata:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sub (word_zx (word_add size rc):int64) (word_zx size) =
    word(val(rc:int32))`
  (LABEL_TAC "cursor") THENL
   [MATCH_MP_TAC S2N_CURSOR_LEMMA THEN MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  (* The paths of success, up to the test of the size *)
  init THEN run THEN hi THEN run THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ASM_CASES_TAC `val(word_zx (x2:int64):int32) = 0` THEN
  S2N_PC_TAC[] THENL
   [(* Nothing to copy *)
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `x:num`)) THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    run THEN finish;
    (* The copy by s2n_ensure_memmove_trace *)
    USE_THEN "cursor" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN `~(word_add (bdata:int64) (word(val(rc:int32))) = word 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_NONNULL_LEMMA THEN EXISTS_TAC `bsize:int32` THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `val(word_zx(word_zx (x2:int64):int32):int64) = val(word_zx x2:int32)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    run THEN finish]);;
