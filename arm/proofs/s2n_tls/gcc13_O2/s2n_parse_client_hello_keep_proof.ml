(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_parse_client_hello_keep_spec.ml: the proof of *)
(* s2n_parse_client_hello_proof.ml (the same paths and stages) for the       *)
(* statement that also says what the block of the raw message holds after    *)
(* the call, S2N_CHV2_ERASED l (the message with the random zeroed).         *)
(*                                                                           *)
(* The paths are split before the simulation on a NULL connection, a         *)
(* HelloRetryRequest (with the SSLv2 flag or not) and none; after the common *)
(* prefix (the copy of the struct to the stack, of the random, and in the    *)
(* retry case the zeroing of the struct) on no unread bytes, a failing       *)
(* allocation, the decoder's result and an empty session id; and in the      *)
(* retry case on the result of the comparison and on whether the first       *)
(* message was empty (for the free of the copy). Each path is simulated by a *)
(* driver that steps to given addresses, doing the PLT calls, the error      *)
(* reports and the calls of image functions on the way (S2N_PCHK_RUN_GEN_TAC *)
(* and S2N_PCHK_DRIVE_TAC).                                                  *)
(*                                                                           *)
(* WHAT IS NEW. (a) The call of s2n_client_hello_parse_raw is that of its    *)
(* strengthened statement (s2n_client_hello_parse_raw_keep_spec.ml), whose   *)
(* post gives the contents of the message; S2N_PCHK_PARSE_OK and             *)
(* S2N_PCHK_PARSE_ERR derive from it the lemmas that the simulation uses     *)
(* (with the frame of the committed ones, which the conditional frame of the *)
(* callee is subsumed by). After the call the contents of the block are      *)
(* carried as the abbreviation Y1 (as in the committed proof), with the      *)
(* extra fact that they are the bytes of S2N_CHV2_ERASED l, to the end of    *)
(* the path, across the frees of the copy of the first ClientHello. (b) The  *)
(* flags byte of the struct (conn + 3586) is zero after the memset of the    *)
(* retry path and the byte of the entry otherwise: it is carried with the    *)
(* 840 bytes of the struct (the abbreviation Y), whose guard has it as a     *)
(* second conjunct (S2N_PCHK_BYTE3586).                                      *)
(*                                                                           *)
(* The calls that take part in the allocator interface                       *)
(* (s2n_collect_client_hello and s2n_free) are made by S2N_PCHK_SUB_TAC, as  *)
(* in s2n_collect_client_hello_proof.ml. The free of the copy uses a theorem *)
(* proved here from the code of s2n_free, s2n_blob_zero,                     *)
(* s2n_free_without_wipe and s2n_blob_validate whose frame has no TLS block, *)
(* so that the error code survives it (S2N_PCHK_FREE). The comparison of the *)
(* two ClientHellos (from 0x52490 to 0x5241c) is one theorem                 *)
(* (S2N_PCHK_COMPARE) about a fixed memory M, from one theorem per table     *)
(* entry (S2N_PCHK_ITER) and a loop (S2N_PCHK_LOOP). Facts about memory that *)
(* the simulation would lose are carried as abbreviations of the contents of *)
(* the struct (X_old, Y), the message (Y1) and other ranges, with pure facts *)
(* about them. The helpers are named S2N_PCHK_ (s2n_pchk_ for the            *)
(* definitions).                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_parse_client_hello_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_parse_client_hello"; "plt_tls_get_addr";
                         "plt_memcpy"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Helpers for the simulation: zero extensions, the carry of CMP with an     *)
(* immediate, the resolution of the PC of a branch and the driver that       *)
(* steps to given addresses, with the calls on the way.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_VAL_ZX16 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_PCHK_ZX16_EQ = prove
 (`!(x:int16) n. n < 65536 ==> (word_zx x:int32 = word n <=> val x = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; S2N_PCHK_VAL_ZX16] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_PCHK_NOCARRY_IMM = prove
 (`!(x:int32) n.
     n < 2 EXP 32
     ==> (&(val x) - &n:int = &(val(word_sub x (word n))) <=> n <= val x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int32`; `word n:int32`] NOCARRY_WORD_SUB) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let s2n_pchk_is_arith tm =
  let numty = `:num` in
  let is_num_relop t =
    exists (fun op -> is_binary op t &&
                      (let x,_ = dest_binary op t in type_of x = numty))
           ["=";"<";"<=";">";">="] in
  (is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm))) &&
  not(can (find_term (fun t -> match t with
                        Const("read",_) -> true | _ -> false)) tm);;

let S2N_PCHK_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let afacts = filter (s2n_pchk_is_arith o concl) (map snd asl) in
    let decide c =
      let hyp = if afacts = [] then `T` else list_mk_conj(map concl afacts) in
      try EQT_INTRO(MP (ARITH_RULE(mk_imp(hyp,c))) (end_itlist CONJ afacts))
      with Failure _ ->
      EQF_INTRO(MP (ARITH_RULE(mk_imp(hyp,mk_neg c)))
                   (end_itlist CONJ afacts)) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    SIMP_TAC[S2N_PCHK_NOCARRY_IMM; ARITH] THEN
    ASM_SIMP_TAC ths THEN
    W(fun (asl,w) ->
      match lhand w with
        Comb(Comb(Const("=",_),_),r) when is_cond r ->
          let c = lhand(rator r) in
          (try REWRITE_TAC[decide c] with Failure _ -> ALL_TAC)
      | _ -> ALL_TAC) THEN
    DISCH_TAC);;

let S2N_PCHK_DRIVE_TAC run stops ths =
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let rec loop k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      match pc_offset v with
        Some n when mem n stops -> ALL_TAC
      | _ -> if is_var v then ALL_TAC
             else S2N_PCHK_PC_TAC ths THEN loop (k - 1)) in
  loop 16;;

let S2N_PCHK_W2_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let x2 = rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) &&
               lhand(concl th) =
               mk_comb(`read X2:armstate->int64`,s)) asl))) in
    let tm = mk_eq(mk_comb(`read W2:armstate->int32`,s),
                   mk_comb(`word_zx:int64->int32`,x2)) in
    SUBGOAL_THEN tm (fun th ->
      ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64] THENC
                                     TRY_CONV WORD_REDUCE_CONV)) th)) THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32];
      ALL_TAC]);;

let S2N_PCHK_RUN_GEN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_PCHK_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_PCHK_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_PCHK_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if mem n stops then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_PCHK_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_PCHK_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* One entry of the table of extensions in the comparison (ITER), and the    *)
(* loop over the 21 entries (LOOP).                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_EXEC = S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_EXEC;;

let S2N_PCHK_PC_THS =
  [VAL_EQ_0; WORD_SUB_EQ_0; S2N_PCHK_ZX16_EQ; S2N_PCHK_VAL_ZX16; BIT_WORD_ZX;
   BIT_WORD; DIMINDEX_32; DIMINDEX_64; EXP; DIV_1; ARITH];;

let S2N_PCHK_CTE_TAC = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PCHK_EXEC,
    S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_PCHK_ITER_RUN_TAC =
  S2N_PCHK_DRIVE_TAC
   (S2N_PCHK_RUN_GEN_TAC (S2N_PCHK_EXEC,
     [layout "s2n_calculate_stacktrace",
      (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_PCHK_EXEC
                 [`pc:num`; `read X30 s`] k);
      layout "s2n_constant_time_equals",
      (fun k -> S2N_PCHK_W2_TAC k THEN S2N_PCHK_CTE_TAC
                 [`np:int64`; `op:int64`; `os:int32`; `nb:byte list`;
                  `ob:byte list`; `pc:num`; `read X30 s`] k)],
     [0x52510; 0x5241c]))
   [0x52510; 0x5241c] S2N_PCHK_PC_THS;;

let S2N_PCHK_ITER_LEAF_TAC ok =
  W(fun (asl,w) ->
    let tm = find_term (fun t ->
      try fst(dest_const(fst(strip_comb t))) = "s2n_pch_entry_ok_gcc13_O2"
      with Failure _ -> false) w in
    SUBGOAL_THEN (if ok then tm else mk_neg tm) (fun th -> REWRITE_TAC[th])
    THENL
     [REWRITE_TAC[s2n_pch_entry_ok_gcc13_O2; MEM] THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PCHK_ITER_RUN_TAC THEN S2N_FINAL_TAC;;

let S2N_PCHK_ITER = prove
 (`!pc e0 e1 os ot op ob ns nt np nb tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(os = word 0) ==> ~(op = word 0)) /\
     (~(ns = word 0) ==> ~(np = word 0))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x52520) /\
               read X20 s = e1 /\ read X23 s = e0 /\
               read (memory :> bytes64 e0) s = op /\
               read (memory :> bytes32(word_add e0 (word 8))) s = os /\
               read (memory :> bytes16(word_add e0 (word 24))) s = ot /\
               read (memory :> bytes64 e1) s = np /\
               read (memory :> bytes32(word_add e1 (word 8))) s = ns /\
               read (memory :> bytes16(word_add e1 (word 24))) s = nt /\
               read (memory :> bytelist(op,val os)) s = ob /\
               read (memory :> bytelist(np,val ns)) s = nb /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. if s2n_pch_entry_ok_gcc13_O2 ((os,ob),ot) ((ns,nb),nt)
               then read PC s = word(pc + 0x52510)
               else read PC s = word(pc + 0x5241c) /\
                    read X21 s = word 0xffffffff /\
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_BAD_MESSAGE)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
           (if s2n_pch_entry_ok_gcc13_O2 ((os,ob),ot) ((ns,nb),nt)
            then MAYCHANGE [X18]
            else MAYCHANGE [X18; X21] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`,
  let leaf = S2N_PCHK_ITER_LEAF_TAC in
  let compare =
    ASM_CASES_TAC `os:int32 = ns` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      ASM_CASES_TAC `ob:byte list = nb` THENL [leaf true; leaf false];
      leaf false] in
  MAP_EVERY X_GEN_TAC
   [`pc:num`; `e0:int64`; `e1:int64`; `os:int32`; `ot:int16`; `op:int64`;
    `ob:byte list`; `ns:int32`; `nt:int16`; `np:int64`; `nb:byte list`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `os:int32 = word 0` THENL
   [ASM_CASES_TAC `ns:int32 = word 0` THENL
     [leaf true;
      ASM_CASES_TAC `val(nt:int16) = 42` THENL
       [leaf false;
        ASM_CASES_TAC `val(nt:int16) <= 42` THENL
         [ASM_CASES_TAC `val(nt:int16) = 41` THENL [leaf true; leaf false];
          ASM_CASES_TAC `val(nt:int16) <= 44` THENL
           [leaf true;
            ASM_CASES_TAC `val(nt:int16) = 51` THENL
             [leaf true; leaf false]]]]];
    ASM_CASES_TAC `val(ot:int16) = 42` THENL
     [ASM_CASES_TAC `ns:int32 = word 0` THENL [leaf true; leaf false];
      ASM_CASES_TAC `val(ot:int16) <= 42` THENL
       [ASM_CASES_TAC `val(ot:int16) = 41` THENL [leaf true; compare];
        ASM_CASES_TAC `val(ot:int16) <= 44` THENL
         [leaf true;
          ASM_CASES_TAC `val(ot:int16) = 51` THENL [leaf true; compare]]]]]);;

let s2n_pchk_blob_nn_gcc13_O2 = new_definition
 `s2n_pchk_blob_nn_gcc13_O2 (b:int64) (m:int64->byte) <=>
    ~(read (bytes32(word_add b (word 8))) m = word 0)
    ==> ~(read (bytes64 b) m = word 0)`;;

let s2n_pchk_entry_gcc13_O2 = new_definition
 `s2n_pchk_entry_gcc13_O2 (e:int64) (m:int64->byte) =
    (s2n_pch_blob_gcc13_O2 e m,read (bytes16(word_add e (word 24))) m)`;;

let S2N_PCHK_LOOP_END = prove
 (`!(conn:int64) i.
     i <= 20
     ==> (word_add (word_add conn (word(2808 + 32 * i))) (word 32) =
          word_add conn (word 3480) <=> i = 20)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              WORD_RULE `word_add (x:int64) a = word_add x b <=> a = b`] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  W(fun (asl,w) -> let t = lhand(lhand w) in
     SUBGOAL_THEN (mk_eq(t,rand(rand t))) SUBST1_TAC THENL
      [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
       ASM_ARITH_TAC;
       ALL_TAC]) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC);;

let S2N_PCHK_LOOP_NEXT = prove
 (`!(x:int64) a i.
     word_add (word_add x (word(a + 32 * i))) (word 32) =
     word_add x (word(a + 32 * (i + 1)))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_PCHK_ITER_INST e0 e1 =
  let parts e =
    map (vsubst [e,`e:int64`])
     [`FST(s2n_pch_blob_gcc13_O2 e M)`;
      `read (bytes16(word_add e (word 24))) (M:int64->byte)`;
      `read (bytes64 e) (M:int64->byte)`;
      `SND(s2n_pch_blob_gcc13_O2 e M)`] in
  REWRITE_RULE[PAIR; GSYM s2n_pchk_entry_gcc13_O2]
   (SPECL ([`pc:num`; e0; e1] @ parts e0 @ parts e1 @
           [`tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`])
          S2N_PCHK_ITER);;

let S2N_PCHK_BIGSTEP_TAC th sname pretac =
  MP_TAC th THEN ARM_BIGSTEP_TAC S2N_PCHK_EXEC sname THEN
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),_) -> ALL_TAC
    | _ -> pretac);;

let S2N_PCHK_MEM_TAC =
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; s2n_pch_blob_gcc13_O2] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];;

let S2N_PCHK_ALL_STEP = prove
 (`!P i n. P i
           ==> ((!k. i <= k /\ k < n ==> P k) <=>
                (!k. i + 1 <= k /\ k < n ==> P k))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_CASES_TAC `k:num = i` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let S2N_PCHK_ALL_LAST = prove
 (`!P i. P i ==> (!k. i <= k /\ k < i + 1 ==> P k)`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `k:num = i` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let S2N_PCHK_LOOP_GOAL = `!n i pc sp conn M tga tlsb ea el ev.
     i + SUC n = 21 /\
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     read (bytes64(word(pc + got_tls_get_addr))) M = tga /\
     read (bytes8(word(pc + data_s_s2n_stack_traces_enabled))) M = word 0 /\
     read (bytes(ea,el)) M = ev /\
     (!k. k < 21
          ==> s2n_pchk_blob_nn_gcc13_O2 (word_add sp (word(160 + 32 * k))) M /\
              s2n_pchk_blob_nn_gcc13_O2 (word_add conn (word(2808 + 32 * k)))
               M)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x52520) /\
               read X19 s = word_add conn (word 3480) /\
               read X20 s = word_add conn (word(2808 + 32 * i)) /\
               read X23 s = word_add sp (word(160 + 32 * i)) /\
               read memory s = M)
          (\s. read PC s = word(pc + 0x5241c) /\
               (~(!k. i <= k /\ k < 21
                      ==> s2n_pch_entry_ok_gcc13_O2
                           (s2n_pchk_entry_gcc13_O2
                             (word_add sp (word(160 + 32 * k))) M)
                           (s2n_pchk_entry_gcc13_O2
                             (word_add conn (word(2808 + 32 * k))) M))
                ==> read X21 s = word 0xffffffff /\
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_BAD_MESSAGE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X20; X23; X30] ,,
           (if !k. i <= k /\ k < 21
                   ==> s2n_pch_entry_ok_gcc13_O2
                        (s2n_pchk_entry_gcc13_O2
                          (word_add sp (word(160 + 32 * k))) M)
                        (s2n_pchk_entry_gcc13_O2
                          (word_add conn (word(2808 + 32 * k))) M)
            then MAYCHANGE [X18]
            else MAYCHANGE [X18; X21] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_PCHK_IS_ENSURES th =
  try fst(dest_const(fst(strip_comb(concl th)))) = "ensures"
  with Failure _ -> false;;

let S2N_PCHK_LOOP_ITER_TAC ihtac =
  let e0 = `word_add sp (word(160 + 32 * i)):int64`
  and e1 = `word_add conn (word(2808 + 32 * i)):int64` in
  let ith = S2N_PCHK_ITER_INST e0 e1 in
  let ok_tm = `s2n_pch_entry_ok_gcc13_O2
                (s2n_pchk_entry_gcc13_O2 (word_add sp (word(160 + 32 * i))) M)
                (s2n_pchk_entry_gcc13_O2 (word_add conn (word(2808 + 32 * i)))
                 M)` in
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC ith THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && fst(dest_forall(concl th)) = `k:num` &&
      can (find_term (fun t -> t = `s2n_pchk_blob_nn_gcc13_O2`)) (concl th)))
    THEN ASM_REWRITE_TAC[s2n_pchk_blob_nn_gcc13_O2; s2n_pch_blob_gcc13_O2] THEN
    SIMP_TAC[];
    DISCH_TAC] THEN
  ASM_CASES_TAC ok_tm THENL
   [FIRST_X_ASSUM(fun cth ->
      FIRST_X_ASSUM(ASSUME_TAC o
        REWRITE_RULE[cth; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] o
        check S2N_PCHK_IS_ENSURES) THEN ASSUME_TAC cth) THEN
    ihtac;
    SUBGOAL_THEN
     `~(!k. i <= k /\ k < 21
            ==> s2n_pch_entry_ok_gcc13_O2
                 (s2n_pchk_entry_gcc13_O2 (word_add sp (word(160 + 32 * k))) M)
                 (s2n_pchk_entry_gcc13_O2
                   (word_add conn (word(2808 + 32 * k))) M))`
     (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[LE_REFL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun cth ->
      FIRST_X_ASSUM(ASSUME_TAC o
        REWRITE_RULE[cth; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] o
        check S2N_PCHK_IS_ENSURES) THEN ASSUME_TAC cth) THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(fun th ->
      if S2N_PCHK_IS_ENSURES th
      then S2N_PCHK_BIGSTEP_TAC th "s1" S2N_PCHK_MEM_TAC
      else NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;

let S2N_PCHK_P = `\k. s2n_pch_entry_ok_gcc13_O2
                  (s2n_pchk_entry_gcc13_O2
                    (word_add sp (word(160 + 32 * k))) M)
                  (s2n_pchk_entry_gcc13_O2
                    (word_add conn (word(2808 + 32 * k))) M)`;;

let S2N_PCHK_ITER_STEP_TAC =
  FIRST_X_ASSUM(fun th ->
    if S2N_PCHK_IS_ENSURES th &&
       not(can (find_term (fun t -> t = `i + 1`)) (concl th))
    then S2N_PCHK_BIGSTEP_TAC th "s1" S2N_PCHK_MEM_TAC
    else NO_TAC) THEN
  ARM_STEPS_TAC S2N_PCHK_EXEC (2--5);;

let S2N_PCHK_LOOP_BASE_TAC =
  SUBGOAL_THEN `!k. i <= k /\ k < 21
                    ==> s2n_pch_entry_ok_gcc13_O2
                         (s2n_pchk_entry_gcc13_O2
                           (word_add sp (word(160 + 32 * k))) M)
                         (s2n_pchk_entry_gcc13_O2
                           (word_add conn (word(2808 + 32 * k))) M)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN SUBGOAL_THEN `k:num = i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 20` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCHK_ITER_STEP_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PCHK_LOOP_STEP_TAC =
  MP_TAC(BETA_RULE(ISPECL [S2N_PCHK_P; `i:num`; `21`] S2N_PCHK_ALL_STEP)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`i + 1`; `pc:num`; `sp:int64`; `conn:int64`; `M:int64->byte`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] o
   check (fun th -> is_forall(concl th) &&
                    fst(dest_forall(concl th)) = `i:num`)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `i <= 20 /\ ~(i = 20)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `!k. i + 1 <= k /\ k < 21
        ==> s2n_pch_entry_ok_gcc13_O2
             (s2n_pchk_entry_gcc13_O2 (word_add sp (word(160 + 32 * k))) M)
             (s2n_pchk_entry_gcc13_O2 (word_add conn (word(2808 + 32 * k))) M)`
  THEN
  FIRST_X_ASSUM(fun cth ->
    FIRST_X_ASSUM(ASSUME_TAC o
      REWRITE_RULE[cth; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] o
      check (fun th -> S2N_PCHK_IS_ENSURES th &&
                       can (find_term (fun t -> t = `i + 1`)) (concl th)))
    THEN ASSUME_TAC cth THEN REWRITE_TAC[cth]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCHK_ITER_STEP_TAC THEN
  S2N_PCHK_PC_TAC [VAL_EQ_0; WORD_SUB_EQ_0; S2N_PCHK_LOOP_END] THEN
  FIRST_X_ASSUM(fun th ->
    if S2N_PCHK_IS_ENSURES th &&
       can (find_term (fun t -> t = `i + 1`)) (concl th)
    then S2N_PCHK_BIGSTEP_TAC th "s6"
          (ASM_REWRITE_TAC[S2N_PCHK_LOOP_NEXT])
    else NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PCHK_LOOP = prove
 (S2N_PCHK_LOOP_GOAL,
  INDUCT_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `pc:num`; `sp:int64`; `conn:int64`;
    `M:int64->byte`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THENL
   [S2N_PCHK_LOOP_ITER_TAC S2N_PCHK_LOOP_BASE_TAC;
    S2N_PCHK_LOOP_ITER_TAC S2N_PCHK_LOOP_STEP_TAC]);;

let S2N_PCHK_ADD_ASSOC = prove
 (`!(x:int64) a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word(a + b))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_PCHK_WORD_NORM_CONV =
  let conv tm =
    match tm with
      Comb(Const("word",_),e) when type_of e = `:num` && not(is_numeral e) ->
        RAND_CONV NUM_NORMALIZE_CONV tm
    | _ -> failwith "S2N_PCHK_WORD_NORM_CONV" in
  ONCE_DEPTH_CONV conv;;

let S2N_PCHK_RETRY_SPLIT = prove
 (`!test (sp:int64) (conn:int64) M.
    s2n_pch_retry_ok_gcc13_O2 test
      (s2n_pch_view_gcc13_O2 (word_add sp (word 104)) M)
      (s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) M) <=>
    read (bytes8(word_add sp (word 936))) M =
    read (bytes8(word_add conn (word 3584))) M /\
    read (bytes32(word_add sp (word 920))) M =
    read (bytes32(word_add conn (word 3568))) M /\
    read (bytelist(read (bytes64(word_add sp (word 912))) M,
                   val(read (bytes32(word_add sp (word 920))) M))) M =
    read (bytelist(read (bytes64(word_add conn (word 3560))) M,
                   val(read (bytes32(word_add conn (word 3568))) M))) M /\
    (test
     ==> read (bytelist(word_add sp (word 128),32)) M =
         read (bytelist(word_add conn (word 2776),32)) M /\
         read (bytes32(word_add sp (word 896))) M =
         read (bytes32(word_add conn (word 3544))) M /\
         read (bytelist(read (bytes64(word_add sp (word 888))) M,
                        val(read (bytes32(word_add sp (word 896))) M))) M =
         read (bytelist(read (bytes64(word_add conn (word 3536))) M,
                        val(read (bytes32(word_add conn (word 3544))) M))) M /\
         read (bytes32(word_add sp (word 872))) M =
         read (bytes32(word_add conn (word 3520))) M /\
         read (bytelist(read (bytes64(word_add sp (word 864))) M,
                        val(read (bytes32(word_add sp (word 872))) M))) M =
         read (bytelist(read (bytes64(word_add conn (word 3512))) M,
                        val(read (bytes32(word_add conn (word 3520))) M)))
                  M) /\
    (!k. 0 <= k /\ k < 21
         ==> s2n_pch_entry_ok_gcc13_O2
              (s2n_pchk_entry_gcc13_O2 (word_add sp (word(160 + 32 * k))) M)
              (s2n_pchk_entry_gcc13_O2 (word_add conn (word(2808 + 32 * k)))
               M))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_pch_retry_ok_gcc13_O2; s2n_pch_view_gcc13_O2;
              s2n_pchk_entry_gcc13_O2; s2n_pch_blob_gcc13_O2; PAIR_EQ;
              S2N_PCHK_ADD_ASSOC; LE_0] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  CONV_TAC S2N_PCHK_WORD_NORM_CONV THEN SIMP_TAC[] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The comparison of the two ClientHellos after a HelloRetryRequest,         *)
(* from 0x52490 to 0x5241c (COMPARE).                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_pchk_nn_gcc13_O2 = new_definition
 `s2n_pchk_nn_gcc13_O2 (ch:int64) (m:int64->byte) <=>
    s2n_pchk_blob_nn_gcc13_O2 (word_add ch (word 784)) m /\
    s2n_pchk_blob_nn_gcc13_O2 (word_add ch (word 760)) m /\
    s2n_pchk_blob_nn_gcc13_O2 (word_add ch (word 808)) m /\
    !k. k < 21
        ==> s2n_pchk_blob_nn_gcc13_O2 (word_add ch (word(56 + 32 * k))) m`;;

let S2N_PCHK_BIT_COND = prove
 (`!u v:byte. bit 0 (if bit 0 u then u else v) <=> bit 0 u \/ bit 0 v`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PCHK_INTEST_TAC = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PCHK_EXEC,
    S2N_IN_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_PCHK_COMPARE_GOAL = `!pc sp conn M u v tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 (sp:int64) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     read (bytes64(word(pc + got_tls_get_addr))) M = tga /\
     read (bytes8(word(pc + data_s_s2n_stack_traces_enabled))) M = word 0 /\
     read (bytes(ea,el)) M = ev /\
     read (bytes8(word(pc + data_s2n_in_unit_test_value))) M = u /\
     read (bytes8(word(pc + data_s2n_in_integ_test_value))) M = v /\
     read (bytelist(word_add sp (word 72),32)) M =
     read (bytelist(word_add sp (word 128),32)) M /\
     ~(word_add sp (word 72) = word 0) /\
     ~(word_add conn (word 2776) = word 0) /\
     s2n_pchk_nn_gcc13_O2 (word_add sp (word 104)) M /\
     s2n_pchk_nn_gcc13_O2 (word_add conn (word 2752)) M
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x52490) /\
               read SP s = sp /\ read X19 s = conn /\
               read X20 s = word_add conn (word 2752) /\
               read X23 s = word_add sp (word 72) /\
               read X24 s = word_add conn (word 2776) /\
               read memory s = M)
          (\s. read PC s = word(pc + 0x5241c) /\
               (~s2n_pch_retry_ok_gcc13_O2 (bit 0 u \/ bit 0 v)
                  (s2n_pch_view_gcc13_O2 (word_add sp (word 104)) M)
                  (s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) M)
                ==> read X21 s = word 0xffffffff /\
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_BAD_MESSAGE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X23; X30] ,,
           (if s2n_pch_retry_ok_gcc13_O2 (bit 0 u \/ bit 0 v)
                (s2n_pch_view_gcc13_O2 (word_add sp (word 104)) M)
                (s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) M)
            then MAYCHANGE [X18]
            else MAYCHANGE [X18; X21] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_PCHK_NN_UNFOLD_TAC =
  let norm = REWRITE_RULE[S2N_PCHK_ADD_ASSOC] in
  let norm2 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o norm in
  REPEAT(FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("s2n_pchk_nn_gcc13_O2",_),_),_) ->
        let th1 = REWRITE_RULE[s2n_pchk_nn_gcc13_O2] th in
        let a,rest = CONJ_PAIR th1 in
        let b,rest = CONJ_PAIR rest in
        let c,d = CONJ_PAIR rest in
        let unf x = norm2(REWRITE_RULE[s2n_pchk_blob_nn_gcc13_O2] (norm2 x)) in
        MAP_EVERY ASSUME_TAC [unf a; unf b; unf c;
          CONV_RULE S2N_PCHK_WORD_NORM_CONV (norm d)]
    | _ -> NO_TAC));;

let S2N_PCHK_CMP_ABBREVS =
   [`lv0 = read (bytes8(word_add sp (word 936))) (M:int64->byte)`;
    `lv1 = read (bytes8(word_add conn (word 3584))) (M:int64->byte)`;
    `ocms = read (bytes32(word_add sp (word 920))) (M:int64->byte)`;
    `ncms = read (bytes32(word_add conn (word 3568))) (M:int64->byte)`;
    `ocmd = read (bytes64(word_add sp (word 912))) (M:int64->byte)`;
    `ncmd = read (bytes64(word_add conn (word 3560))) (M:int64->byte)`;
    `ocmb = read (bytelist(ocmd:int64,val(ocms:int32))) (M:int64->byte)`;
    `ncmb = read (bytelist(ncmd:int64,val(ncms:int32))) (M:int64->byte)`;
    `r0 = read (bytelist(word_add sp (word 128),32)) (M:int64->byte)`;
    `r1 = read (bytelist(word_add conn (word 2776),32)) (M:int64->byte)`;
    `osids = read (bytes32(word_add sp (word 896))) (M:int64->byte)`;
    `nsids = read (bytes32(word_add conn (word 3544))) (M:int64->byte)`;
    `osidd = read (bytes64(word_add sp (word 888))) (M:int64->byte)`;
    `nsidd = read (bytes64(word_add conn (word 3536))) (M:int64->byte)`;
    `osidb = read (bytelist(osidd:int64,val(osids:int32))) (M:int64->byte)`;
    `nsidb = read (bytelist(nsidd:int64,val(nsids:int32))) (M:int64->byte)`;
    `ocss = read (bytes32(word_add sp (word 872))) (M:int64->byte)`;
    `ncss = read (bytes32(word_add conn (word 3520))) (M:int64->byte)`;
    `ocsd = read (bytes64(word_add sp (word 864))) (M:int64->byte)`;
    `ncsd = read (bytes64(word_add conn (word 3512))) (M:int64->byte)`;
    `ocsb = read (bytelist(ocsd:int64,val(ocss:int32))) (M:int64->byte)`;
    `ncsb = read (bytelist(ncsd:int64,val(ncss:int32))) (M:int64->byte)`];;

let S2N_PCHK_CMP_COND w =
  rand(rator(rator(find_term (fun t -> is_cond t &&
    (match rand(rator t) with
       Comb(Const("MAYCHANGE",_),_) -> true | _ -> false)) w)));;

let S2N_PCHK_ALL0 =
  `!k. 0 <= k /\ k < 21
       ==> s2n_pch_entry_ok_gcc13_O2
            (s2n_pchk_entry_gcc13_O2 (word_add sp (word(160 + 32 * k))) M)
            (s2n_pchk_entry_gcc13_O2
              (word_add conn (word(2808 + 32 * k))) M)`;;

let S2N_PCHK_LOOP0 = prove
 (`!pc sp conn M tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     read (bytes64(word(pc + got_tls_get_addr))) M = tga /\
     read (bytes8(word(pc + data_s_s2n_stack_traces_enabled))) M = word 0 /\
     read (bytes(ea,el)) M = ev /\
     (!k. k < 21
          ==> s2n_pchk_blob_nn_gcc13_O2
               (word_add sp (word(32 * k + 160))) M) /\
     (!k. k < 21
          ==> s2n_pchk_blob_nn_gcc13_O2 (word_add conn (word(32 * k + 2808)))
               M)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x52520) /\
               read X19 s = word_add conn (word 3480) /\
               read X20 s = word_add conn (word 2808) /\
               read X23 s = word_add sp (word 160) /\
               read memory s = M)
          (\s. read PC s = word(pc + 0x5241c) /\
               (~(!k. 0 <= k /\ k < 21
                      ==> s2n_pch_entry_ok_gcc13_O2
                           (s2n_pchk_entry_gcc13_O2
                             (word_add sp (word(160 + 32 * k))) M)
                           (s2n_pchk_entry_gcc13_O2
                             (word_add conn (word(2808 + 32 * k))) M))
                ==> read X21 s = word 0xffffffff /\
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_BAD_MESSAGE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X20; X23; X30] ,,
           (if !k. 0 <= k /\ k < 21
                   ==> s2n_pch_entry_ok_gcc13_O2
                        (s2n_pchk_entry_gcc13_O2
                          (word_add sp (word(160 + 32 * k))) M)
                        (s2n_pchk_entry_gcc13_O2
                          (word_add conn (word(2808 + 32 * k))) M)
            then MAYCHANGE [X18]
            else MAYCHANGE [X18; X21] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[MULT_CLAUSES; ADD_CLAUSES]
   (SPECL [`20`; `0`; `pc:num`; `sp:int64`; `conn:int64`; `M:int64->byte`;
           `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
          S2N_PCHK_LOOP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN CONV_TAC S2N_PCHK_WORD_NORM_CONV THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[]]);;

let S2N_PCHK_ZX_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_8;
    DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 64 = val x /\ val x MOD 2 EXP 32 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_PCHK_ZX8_INJ = prove
 (`!a b:byte. (word_zx a:int32 = word_zx b) <=> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SUBGOAL_THEN `!x:byte. val(word_zx x:int32) = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_PCHK_CMP_PC_THS =
  [VAL_EQ_0; WORD_SUB_EQ_0; BIT_WORD_ZX; BIT_WORD; DIMINDEX_8; DIMINDEX_32;
   DIMINDEX_64; EXP; DIV_1; ARITH; S2N_PCHK_BIT_COND; VAL_WORD;
   WORD_ZX_ZX_32_64; S2N_PCHK_ZX_ZX8; S2N_PCHK_ZX8_INJ];;

let S2N_PCHK_CMP_NEQ0_TAC sz =
  SUBGOAL_THEN (mk_neg(mk_eq(sz,`word 0:int32`))) ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; bytelist_clauses]) THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                            ASSUME_TAC th)];;

let S2N_PCHK_CMP_DISJ_TAC sz d0 d1 =
  SUBGOAL_THEN (list_mk_disj[mk_eq(sz,`word 0:int32`);
                  mk_conj(mk_neg(mk_eq(d0,`word 0:int64`)),
                          mk_neg(mk_eq(d1,`word 0:int64`)))])
   ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC];;

let S2N_PCHK_STATE_FACTS_TAC sv =
  let m = `M:int64->byte` in
  W(fun (asl,w) ->
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),m')),t)
          when m' = m ->
          let mc = mk_icomb(mk_icomb(`(:>):(armstate,int64->byte)component->
                                        ((int64->byte),A)component->
                                        (armstate,A)component`,`memory`),c) in
          mk_eq(mk_icomb(mk_icomb(`read:(armstate,A)component->armstate->A`,
                                  mc),sv),t)
      | _ -> fail()) asl in
    MAP_EVERY (fun tm ->
      SUBGOAL_THEN tm ASSUME_TAC THENL
       [REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
        ALL_TAC]) facts);;

let S2N_PCHK_CTE_M_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let value asl c =
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                    lhand(concl th) = mk_comb(c,s)) asl))) in
  S2N_PCHK_W2_TAC k THEN
  W(fun (asl,w) ->
    let t0 = value asl `read X0:armstate->int64`
    and t1 = value asl `read X1:armstate->int64`
    and t2 = value asl `read W2:armstate->int32` in
    let vt2 = mk_comb(`val:int32->num`,t2) in
    let len = try rhs(concl(WORD_REDUCE_CONV vt2)) with Failure _ -> vt2 in
    let bl t l = vsubst [t,`a:int64`; l,`n:num`; s,`s:armstate`]
                  `read (memory :> bytelist(a,n)) s` in
    let lookup t =
      let l = bl t len in
      rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                              lhand(concl th) = l) asl))) in
    let la = lookup t0 and lb = lookup t1 in
    let fact t x = mk_eq(bl t vt2,x) in
    SUBGOAL_THEN (fact t0 la) ASSUME_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (fact t1 lb) ASSUME_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    S2N_PCHK_CTE_TAC [t0; t1; t2; la; lb; `pc:num`; `read X30 s`] k);;

let S2N_PCHK_CMP_RUN_TAC stops =
  S2N_PCHK_DRIVE_TAC
   (S2N_PCHK_RUN_GEN_TAC (S2N_PCHK_EXEC,
     [layout "s2n_calculate_stacktrace",
      (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_PCHK_EXEC
                 [`pc:num`; `read X30 s`] k);
      layout "s2n_constant_time_equals", S2N_PCHK_CTE_M_TAC;
      layout "s2n_in_test",
      (fun k -> S2N_PCHK_INTEST_TAC
                 [`u:byte`; `v:byte`; `pc:num`; `read X30 s`] k)],
     stops))
   stops S2N_PCHK_CMP_PC_THS;;

let S2N_PCHK_CMP_ERR_TAC =
  W(fun (asl,w) -> let c = S2N_PCHK_CMP_COND w in
    SUBGOAL_THEN (mk_neg c) (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCHK_STATE_FACTS_TAC `s0:armstate` THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_PCHK_CMP_RUN_TAC [0x5241c; 0x52520] THEN S2N_FINAL_TAC;;

let S2N_PCHK_CMP_LOOP_TAC =
  W(fun (asl,w) -> let c = S2N_PCHK_CMP_COND w in
    SUBGOAL_THEN (mk_eq(c,S2N_PCHK_ALL0)) (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  MP_TAC(SPECL [`pc:num`; `sp:int64`; `conn:int64`; `M:int64->byte`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
               S2N_PCHK_LOOP0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; DISCH_TAC] THEN
  ASM_CASES_TAC S2N_PCHK_ALL0 THEN
  FIRST_X_ASSUM(fun cth ->
    FIRST_X_ASSUM(ASSUME_TAC o
      REWRITE_RULE[cth; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] o
      check S2N_PCHK_IS_ENSURES) THEN
    ASSUME_TAC cth THEN REWRITE_TAC[cth]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCHK_STATE_FACTS_TAC `s0:armstate` THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_PCHK_CMP_RUN_TAC [0x5241c; 0x52520] THEN
  W(fun (asl,w) ->
    let n = int_of_string(String.sub (fst(dest_var(rand w))) 1
              (String.length(fst(dest_var(rand w))) - 1)) in
    FIRST_X_ASSUM(fun th ->
      if S2N_PCHK_IS_ENSURES th
      then S2N_PCHK_BIGSTEP_TAC th ("s"^string_of_int(n+1)) ALL_TAC
      else NO_TAC)) THEN
  S2N_FINAL_TAC;;

let S2N_PCHK_CMP_BLOB_TAC (sz0,sz1,b0,b1,d0,d1) cont =
  ASM_CASES_TAC (mk_eq(sz0,sz1)) THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_CASES_TAC (mk_eq(b0,b1)) THENL
     [S2N_PCHK_CMP_DISJ_TAC sz0 d0 d1 THEN cont;
      S2N_PCHK_CMP_NEQ0_TAC sz0 THEN S2N_PCHK_CMP_ERR_TAC];
    S2N_PCHK_CMP_ERR_TAC];;

let S2N_PCHK_COMPARE = prove
 (S2N_PCHK_COMPARE_GOAL,
  let cm = (`ocms:int32`,`ncms:int32`,`ocmb:byte list`,`ncmb:byte list`,
            `ocmd:int64`,`ncmd:int64`)
  and sid = (`osids:int32`,`nsids:int32`,`osidb:byte list`,
             `nsidb:byte list`,`osidd:int64`,`nsidd:int64`)
  and cs = (`ocss:int32`,`ncss:int32`,`ocsb:byte list`,`ncsb:byte list`,
            `ocsd:int64`,`ncsd:int64`) in
  MAP_EVERY X_GEN_TAC [`pc:num`; `sp:int64`; `conn:int64`;
     `M:int64->byte`; `u:byte`; `v:byte`; `tga:int64`; `tlsb:int64`;
     `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Comb(Comb(Const("tls_get_addr_contract",_),_),_),_),_),_)
        -> S2N_TLS_CONTRACTS_TAC th
    | _ -> NO_TAC) THEN
  REWRITE_TAC[S2N_PCHK_RETRY_SPLIT] THEN
  S2N_PCHK_NN_UNFOLD_TAC THEN
  MAP_EVERY (fun t -> ABBREV_TAC t) S2N_PCHK_CMP_ABBREVS THEN
  ASM_CASES_TAC `lv0:byte = lv1` THENL
   [S2N_PCHK_CMP_BLOB_TAC cm
     (ASM_CASES_TAC `bit 0 (u:byte) \/ bit 0 (v:byte)` THENL
       [ASM_CASES_TAC `r0:byte list = r1` THENL
         [S2N_PCHK_CMP_BLOB_TAC sid
           (S2N_PCHK_CMP_BLOB_TAC cs S2N_PCHK_CMP_LOOP_TAC);
          S2N_PCHK_CMP_ERR_TAC];
        S2N_PCHK_CMP_LOOP_TAC]);
    S2N_PCHK_CMP_ERR_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The calls of functions that take part in the allocator interface          *)
(* (as in s2n_collect_client_hello_proof.ml).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_PCHK_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PCHK_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_PCHK_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PCHK_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PCHK_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

let S2N_PCHK_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

let S2N_PCHK_ASSIGNS_IN_BLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks
     ==> !a k. EX (contained (a,k)) (live h) /\
               ALL (nonoverlapping (a,k)) blocks
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  ASM_MESON_TAC[EX_CONTAINED_NONOVERLAPPING; NONOVERLAPPING_SYM]);;

let S2N_PCHK_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_PCHK_ASSIGNS_IN_BLOCK
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let inst = term_match [] pat snap in
    let th1 = INSTANTIATE inst th0 and th1' = INSTANTIATE inst th0' in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_th' = MATCH_MP th1' (CONJ model_th blocks_th) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_side_tac' =
      CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[EX] THEN NO_TAC) ORELSE
       ALL_NONOVERLAPPING_TAC) in
    let mem_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      (MATCH_MP_TAC mem_th' THEN mem_side_tac') in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_PCHK_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_PCHK_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_PCHK_FINAL_STATE_TAC sv =
  S2N_PCHK_IDEMPOT_TAC THEN
  S2N_PCHK_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_PCHK_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

let S2N_PCHK_SIDE0_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

let S2N_PCHK_SUB0_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_PCHK_IDEMPOT_TAC THEN
    S2N_PCHK_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PCHK_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PCHK_SIDE0_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_PCHK_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_PCHK_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_PCHK_LIVE_APART = prove
 (`!regions align heap_repr live alloc free (h:H) s p n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> ALL (nonoverlapping (p,n)) (FILTER (\(q,m). ~(q = p)) (live h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(live:H->(int64#num)list) h`;
                 `(p:int64,n:num)`; `(q:int64,m:num)`]
                S2N_PCHK_PAIRWISE_MEM) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_PCHK_FILTER_REGIONS = prove
 (`!regions align heap_repr live alloc free (h:H) s d.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> ALL (\b. EX (contained b) regions)
             (FILTER (\(q,m). ~(q = d)) (live h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ALLOCATOR_MODEL_LIVE) THEN
  REWRITE_TAC[ALL_FILTER] THEN MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let S2N_PCHK_SUBRANGE = prove
 (`!(l:(int64#num)list) a k (cont:int64#num->num) s x.
     EX (contained (a,k)) l /\
     ALL (\b. read (memory :> bytes b) s = cont b) l /\
     read (memory :> bytes(a,k)) s = x
     ==> !s'. ALL (\b. read (memory :> bytes b) s' = cont b) l
              ==> read (memory :> bytes(a,k)) s' = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b0:int64` (X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(b0,n0)) s' = read (memory :> bytes(b0,n0)) s`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  UNDISCH_TAC `contained (a:int64,k) (b0,n0)` THEN
  REWRITE_TAC[CONTAINED] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let S2N_PCHK_EX_CONTAINED = prove
 (`!(r:int64#num) l regions.
     EX (contained r) l /\ ALL (\b. EX (contained b) regions) l
     ==> EX (contained r) regions`,
  REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM; FORALL_PAIR_THM; EXISTS_PAIR_THM]
  THEN MESON_TAC[CONTAINED_TRANS]);;

let S2N_PCHK_NONZERO = prove
 (`!(a:int64) k. nonoverlapping (a,k) (word 0,1) /\ ~(k = 0)
                 ==> ~(a = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `0`]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC);;

let S2N_PCHK_LIVE_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s p.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (p = word 0 \/ ?n. MEM (p,n) (live h))
     ==> live(free h p) = FILTER (\(q,n). ~(q = p)) (live h) /\
         ALL (\b. EX (contained b) regions) (live(free h p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(live:H->(int64#num)list) (free (h:H) (p:int64)) =
    FILTER (\(q,n). ~(q = p)) (live h)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2 o REWRITE_RULE[allocator_model]) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[ALL_FILTER] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match []
        `ALL (\b. EX (contained b) (regions:(int64#num)list))
             (l:(int64#num)list)`) (concl th))) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* s2n_free of the copy of the struct, with a frame without the TLS          *)
(* block (the specs of s2n_free and its callees have it in theirs):          *)
(* s2n_blob_zero, s2n_free_without_wipe (with s2n_blob_validate) and         *)
(* s2n_free from their code.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_BZ_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_blob_zero"; "plt_memset"];;

let S2N_PCHK_ZERO_BYTES = prove
 (`!(a:int64) n s.
      (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_PCHK_BLOB_ZERO = prove
 (`!b data size allocated pc returnaddress stackpointer msf ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     memset_contract msf ea el ev /\
     ~(b = word 0) /\
     (data = word 0 ==> MAX (val size) (val allocated) = 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_memset),8; ea,el] /\
     nonoverlapping (b,24) (word_sub stackpointer (word 16),16) /\
     (~(data = word 0)
      ==> ALL (nonoverlapping (data,MAX (val size) (val allocated)))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_blob_zero) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s = size /\
               read (memory :> bytes32(word_add b (word 12))) s = allocated /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(data,MAX (val size) (val allocated)))
                    s = 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(data,MAX (val size) (val allocated));
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  let ex = S2N_PCHK_BZ_EXEC in
  MAP_EVERY X_GEN_TAC [`b:int64`; `data:int64`; `size:int32`;
    `allocated:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `msf:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--6) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read X2 s6`)) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH; NOCARRY_WORD_SUB] THEN
  ABBREV_TAC `m = if val (allocated:int32) <= val (size:int32)
                  then size else allocated` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(m:int32) = MAX (val(size:int32)) (val(allocated:int32))`
   ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[MAX] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `MAX (val(size:int32)) (val(allocated:int32)) = 0` THEN
  ASM_REWRITE_TAC[] THEN ARM_STEPS_TAC ex [7] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read PC s7`)) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [(* Nothing to zero *)
    ARM_STEPS_TAC ex (8--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(data:int64 = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(data:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(data:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC ex (8--10) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read X2 s10`)) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word_zx (m:int32):int64) =
    MAX (val(size:int32)) (val(allocated:int32))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (11--12) THEN S2N_PLT_TAC ex 12 THEN
  S2N_CALL_TAC "memset" ex
   [`data:int64`; `word 0:int64`; `word_zx (m:int32):int64`;
    `read X30 s`] 17 THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_PCHK_ZERO_BYTES o
                REWRITE_RULE[WORD_ZX_0]) THEN
  ARM_STEPS_TAC ex (18--20) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let S2N_PCHK_FWW_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_free_without_wipe"; "s2n_blob_validate"];;

let S2N_PCHK_BYTES64 = prove
 (`!(b:int64) s. read (memory :> bytes64(word_add b (word 8))) s =
     word_join (read (memory :> bytes32(word_add b (word 12))) s)
               (read (memory :> bytes32(word_add b (word 8))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add b (word 8)) (word 4):int64 = word_add b (word 12)`]);;

let S2N_PCHK_JOIN_EQ_0 = prove
 (`!(a:int32) (s:int32).
     val(word_join a s:int64) = 0 <=> a = word 0 /\ s = word 0`,
  REWRITE_TAC[VAL_EQ_0] THEN CONV_TAC WORD_BLAST);;

let S2N_PCHK_FWW = prove
 (`!b data size allocated g h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     ~(b = word 0) /\
     (bit 0 g \/ data = word 0 /\ size = word 0 /\ allocated = word 0) /\
     h' = (if bit 0 g /\ ~(data = word 0) then free h data else h) /\
     (bit 0 g /\ ~(data = word 0) ==> ?n. MEM (data,n) (live h)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; word_sub stackpointer (word(sk + 48)),sk + 48]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el] /\
     ALL (nonoverlapping (b,24)) regions /\
     ALL (nonoverlapping (b,24))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; word_sub stackpointer (word(sk + 48)),sk + 48]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free_without_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s = size /\
               read (memory :> bytes32(word_add b (word 12))) s = allocated /\
               read (memory :> bytes8(word_add b (word 16))) s = g /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h'))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h') /\
               read X0 s = word 0 /\
               read (memory :> bytes(b,24)) s = 0 /\
               (bit 0 g /\ ~(data = word 0)
                ==> live h' = FILTER (\(q,n). ~(q = data)) (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  let ex = S2N_PCHK_FWW_EXEC in
  let fr = S2N_PCHK_SUB0_TAC
   (ex, S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let state ths =
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `h':H`) o REWRITE_RULE ths) in
  let prep =
    ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sk + 48 <= 2 EXP 64` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PCHK_STACK_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let head =
    ARM_STEPS_TAC ex (1--11) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (12--17) THEN
    S2N_PC_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] in
  let final n =
    S2N_PCHK_IDEMPOT_TAC THEN
    ALLOC_FINAL_STATE_TAC (mk_var("s"^string_of_int n,`:armstate`)) THEN
    ASM_REWRITE_TAC[S2N_READ_BYTES24; VAL_WORD_0] THEN
    CONV_TAC NUM_REDUCE_CONV in
  MAP_EVERY X_GEN_TAC
   [`b:int64`; `data:int64`; `size:int32`; `allocated:int32`; `g:byte`;
    `h:H`; `cont:int64#num->num`; `h':H`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (g:byte)` THEN
  ASM_CASES_TAC `data:int64 = word 0` THENL
   [(* A growable blob with a NULL data pointer *)
    state[ASSUME `data:int64 = word 0`] THEN
    SUBGOAL_THEN `val(data:int64) = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
    prep THEN ALLOC_INIT_TAC `s0:armstate` THEN
    head THEN ARM_STEPS_TAC ex (18--24) THEN final 24;
    (* A growable blob with memory: the call of the free callback *)
    state[ASSUME `bit 0 (g:byte)`; ASSUME `~(data:int64 = word 0)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && is_exists(rand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(val(data:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    prep THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s0:armstate`; `data:int64`]
                 S2N_PCHK_LIVE_FREE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)] THEN
    S2N_PCHK_SNAPSHOT_TAC `s0:armstate` THEN
    head THEN ARM_STEPS_TAC ex (18--19) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (20--24) THEN
    fr [`data:int64`; `h:H`; `cont:int64#num->num`; `pc:num`; `read X30 s`;
        `read SP s`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
        `ea:int64`; `el:num`; `ev:num`] 25 THEN
    ARM_STEPS_TAC ex (26--32) THEN final 32;
    (* A static blob with a NULL data pointer and sizes 0 *)
    SUBGOAL_THEN `size:int32 = word 0 /\ allocated:int32 = word 0`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    state[ASSUME `~bit 0 (g:byte)`] THEN
    SUBGOAL_THEN `val(data:int64) = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
    prep THEN ALLOC_INIT_TAC `s0:armstate` THEN
    MP_TAC(SPECL [`b:int64`; `s0:armstate`] S2N_PCHK_BYTES64) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    head THEN ARM_STEPS_TAC ex (18--20) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_PCHK_JOIN_EQ_0]) THEN
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (21--26) THEN final 26;
    (* A static blob with memory: excluded *)
    ASM_MESON_TAC[]]);;

let S2N_PCHK_FREE_STMT =
 `!b data size allocated g h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(b = word 0) /\
     h' = (if data = word 0 then h else free h data) /\
     (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
     (~(data = word 0)
      ==> bit 0 g /\ MEM (data,val allocated) (live h) /\
          val size <= val allocated) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el] /\
     ALL (nonoverlapping (b,24)) regions /\
     ALL (nonoverlapping (b,24))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s = size /\
               read (memory :> bytes32(word_add b (word 12))) s = allocated /\
               read (memory :> bytes8(word_add b (word 16))) s = g /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h'))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h') /\
               read X0 s = word 0 /\
               read (memory :> bytes(b,24)) s = 0 /\
               (~(data = word 0)
                ==> live h' = FILTER (\(q,n). ~(q = data)) (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PCHK_FREE_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_free"];;

let S2N_PCHK_ASSIGNS_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS; assign] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; WRITE_BYTES; LT; ETA_AX] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[EXTENSIONALLY_VALID_COMPONENT]
   (EXTENSIONALLY_VALID_COMPONENT_CONV
     `extensionally_valid_component
       (memory:(armstate,int64->byte)component)`)))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_PCHK_MAYCHANGE_BYTES_0 = prove
 (`!(a:int64) l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_PCHK_ASSIGNS_BYTES_0; SEQ_ID]);;

let S2N_PCHK_BLOB_ZERO_EMPTY =
  let th = SPECL [`b:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`]
                 S2N_PCHK_BLOB_ZERO in
  GEN `b:int64`
   (REWRITE_RULE[VAL_WORD_0; ARITH_RULE `MAX 0 0 = 0`;
                 READ_MEMORY_BYTES_TRIVIAL;
                 S2N_PCHK_MAYCHANGE_BYTES_0] th);;

let S2N_PCHK_FREE = prove
 (S2N_PCHK_FREE_STMT,
  let ex = S2N_PCHK_FREE_EXEC in
  let bz = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_PCHK_BLOB_ZERO)
  and bz0 = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_PCHK_BLOB_ZERO_EMPTY)
  and fw = S2N_PCHK_SUB0_TAC (ex, S2N_PCHK_FWW) in
  let state ths =
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `h':H`) o REWRITE_RULE ths) in
  let prep =
    ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 80):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sk + 80 <= 2 EXP 64` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PCHK_STACK_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let final =
    S2N_PCHK_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC `s15:armstate` THEN
    ASM_REWRITE_TAC[S2N_READ_BYTES24; VAL_WORD_0] THEN
    CONV_TAC NUM_REDUCE_CONV in
  MAP_EVERY X_GEN_TAC
   [`b:int64`; `data:int64`; `size:int32`; `allocated:int32`; `g:byte`;
    `h:H`; `cont:int64#num->num`; `h':H`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `data:int64 = word 0` THENL
   [(* A blob without memory *)
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `data:int64 = word 0`)) THEN
    REWRITE_TAC[ASSUME `data:int64 = word 0`] THEN STRIP_TAC THEN
    state[ASSUME `data:int64 = word 0`] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      mem (fst(dest_var(lhs(concl th)))) ["data"; "size"; "allocated"]))) THEN
    prep THEN ALLOC_INIT_TAC `s0:armstate` THEN
    ARM_STEPS_TAC ex (1--5) THEN
    bz0 [`b:int64`; `pc:num`; `read X30 s`; `read SP s`;
         `msf:int64`; `ea:int64`; `el:num`; `ev:num`] 6 THEN
    ARM_STEPS_TAC ex (7--9) THEN
    fw [`b:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`;
        `g:byte`; `h:H`; `cont:int64#num->num`; `h:H`; `pc:num`;
        `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
        `ea:int64`; `el:num`; `ev:num`] 10 THEN
    ARM_STEPS_TAC ex (11--15) THEN final;
    (* A blob with memory: the block is zeroed and freed *)
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `~(data:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(data:int64 = word 0)`] THEN STRIP_TAC THEN
    state[ASSUME `~(data:int64 = word 0)`] THEN
    SUBGOAL_THEN
     `MAX (val(size:int32)) (val(allocated:int32)) = val allocated`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    prep THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s0:armstate`; `data:int64`]
                 S2N_PCHK_LIVE_FREE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `ALL (nonoverlapping (data:int64,val(allocated:int32)))
          ((live:H->(int64#num)list) ((free:H->int64->H) h data))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(rhs(concl th)) &&
        rator(rhs(concl th)) = `live:H->(int64#num)list`)) THEN
      MATCH_MP_TAC S2N_PCHK_LIVE_APART THEN
      MAP_EVERY EXISTS_TAC
       [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
        `free:H->int64->H`; `s0:armstate`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `EX (contained (data:int64,val(allocated:int32))) regions`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                    `heap_repr:H->armstate->bool`;
                    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                    `free:H->int64->H`; `h:H`; `s0:armstate`]
                   ALLOCATOR_MODEL_LIVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `(data:int64,val(allocated:int32))` o
                 REWRITE_RULE[GSYM ALL_MEM] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ALLOC_BLOCK_NONOVERLAPPING_TAC
     `EX (contained (data:int64,val(allocated:int32))) regions` THEN
    S2N_PCHK_SNAPSHOT_TAC `s0:armstate` THEN
    ARM_STEPS_TAC ex (1--5) THEN
    bz [`b:int64`; `data:int64`; `size:int32`; `allocated:int32`;
        `pc:num`; `read X30 s`; `read SP s`; `msf:int64`;
        `ea:int64`; `el:num`; `ev:num`] 6 THEN
    ARM_STEPS_TAC ex (7--9) THEN
    fw [`b:int64`; `data:int64`; `size:int32`; `allocated:int32`;
        `g:byte`; `h:H`; `cont:int64#num->num`;
        `(free:H->int64->H) h data`;
        `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
        `align:num`; `heap_repr:H->armstate->bool`;
        `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
        `free:H->int64->H`; `ff:int64`; `sk:num`;
        `ea:int64`; `el:num`; `ev:num`] 10 THEN
    ARM_STEPS_TAC ex (11--15) THEN final]);;

(* ------------------------------------------------------------------------- *)
(* Views of the struct in two memories, the decoder, and the fields          *)
(* after s2n_client_hello_parse_raw.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_MBYTES_EQ = prove
 (`!(a:int64) n (m1:int64->byte) m2.
     read (bytes(a,n)) m1 = read (bytes(a,n)) m2 <=>
     !i. i < n ==> m1 (word_add a (word i)) = m2 (word_add a (word i))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`;
                 `write memory (m2:int64->byte) ARB:armstate`;
                 `write memory (m1:int64->byte) ARB:armstate`]
                READ_MEMORY_BYTES_EQ_BYTES8) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
  REWRITE_TAC[COMPONENT_READ_OVER_WRITE_CONV
   `read memory (write memory (m:int64->byte) s)`]);;

let S2N_PCHK_MSUB = prove
 (`!(a:int64) n k j (m:int64->byte).
     k + j <= n
     ==> read (bytes(word_add a (word k),j)) m =
         (read (bytes(a,n)) m DIV 2 EXP (8 * k)) MOD 2 EXP (8 * j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_PCHK_MSUB_EQ = prove
 (`!(a:int64) b n k j (m1:int64->byte) (m2:int64->byte).
     read (bytes(a,n)) m1 = read (bytes(b,n)) m2 /\ k + j <= n
     ==> read (bytes(word_add a (word k),j)) m1 =
         read (bytes(word_add b (word k),j)) m2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_PCHK_MSUB]);;

let S2N_PCHK_MCONTAINED_EQ = prove
 (`!(q:int64) j md n (m1:int64->byte) (m2:int64->byte).
     contained (q,j) (md,n) /\ read (bytes(md,n)) m1 = read (bytes(md,n)) m2
     ==> read (bytes(q,j)) m1 = read (bytes(q,j)) m2`,
  REWRITE_TAC[S2N_PCHK_MBYTES_EQ; CONTAINED] THEN MESON_TAC[]);;

let S2N_PCHK_READN = prove
 (`(!(a:int64) (m:int64->byte).
      read (bytes64 a) m = word(read (bytes(a,8)) m)) /\
   (!(a:int64) (m:int64->byte).
      read (bytes32 a) m = word(read (bytes(a,4)) m)) /\
   (!(a:int64) (m:int64->byte).
      read (bytes16 a) m = word(read (bytes(a,2)) m)) /\
   (!(a:int64) (m:int64->byte).
      read (bytes8 a) m = word(read (bytes(a,1)) m)) /\
   (!(a:int64) n (m:int64->byte).
      read (bytelist(a,n)) m = bytelist_of_num n (read (bytes(a,n)) m))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytelist; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  REWRITE_TAC[BYTES8_ELEMENT; READ_ELEMENT; READ_BYTES] THEN
  REWRITE_TAC[CONJUNCT1 LT; SING_GSPEC; NSUM_SING;
              ARITH_RULE `i < 1 <=> i = 0`; MULT_CLAUSES; EXP; WORD_ADD_0;
              WORD_VAL]);;

let S2N_PCHK_BLOB_EQ = prove
 (`!(b1:int64) b2 md n (m1:int64->byte) (m2:int64->byte).
     read (bytes(b1,12)) m1 = read (bytes(b2,12)) m2 /\
     read (bytes(md,n)) m1 = read (bytes(md,n)) m2 /\
     s2n_pch_blob_in_gcc13_O2 b1 md n m1
     ==> s2n_pch_blob_gcc13_O2 b1 m1 = s2n_pch_blob_gcc13_O2 b2 m2 /\
         s2n_pch_blob_in_gcc13_O2 b2 md n m2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `read (bytes64 b1) (m1:int64->byte) = read (bytes64 b2) m2 /\
    read (bytes32(word_add b1 (word 8))) (m1:int64->byte) =
    read (bytes32(word_add b2 (word 8))) m2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[S2N_PCHK_READN] THEN CONJ_TAC THEN AP_TERM_TAC THENL
     [ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
       `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
      MATCH_MP_TAC S2N_PCHK_MSUB_EQ THEN EXISTS_TAC `12` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC S2N_PCHK_MSUB_EQ THEN EXISTS_TAC `12` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`s2n_pch_blob_in_gcc13_O2 b1 md n (m1:int64->byte)`] THEN
  REWRITE_TAC[s2n_pch_blob_gcc13_O2; s2n_pch_blob_in_gcc13_O2] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  ASM_CASES_TAC
   `read (bytes32(word_add b2 (word 8))) (m2:int64->byte) = word 0`
  THEN ASM_REWRITE_TAC[VAL_WORD_0; S2N_PCHK_READN] THENL
   [REWRITE_TAC[READ_BYTES; LT; EMPTY_GSPEC; NSUM_CLAUSES];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC S2N_PCHK_MCONTAINED_EQ THEN
    MAP_EVERY EXISTS_TAC [`md:int64`; `n:num`] THEN ASM_REWRITE_TAC[]]);;

let S2N_PCHK_VIEW_EQ = prove
 (`!(ch1:int64) ch2 md n (m1:int64->byte) (m2:int64->byte).
     read (bytes(ch1,840)) m1 = read (bytes(ch2,840)) m2 /\
     read (bytes(md,n)) m1 = read (bytes(md,n)) m2 /\
     s2n_pch_in_gcc13_O2 ch1 md n m1
     ==> s2n_pch_view_gcc13_O2 ch1 m1 = s2n_pch_view_gcc13_O2 ch2 m2 /\
         s2n_pch_in_gcc13_O2 ch2 md n m2`,
  let blobk_tac k =
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> t = `s2n_pch_blob_gcc13_O2`)) (concl th)
      then MP_TAC(SPEC k th) THEN ASSUME_TAC th else NO_TAC) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]; SIMP_TAC[]]
  and field_tac =
    REWRITE_TAC[S2N_PCHK_READN] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        (let _,b = strip_forall(concl th) in is_imp b &&
         is_binary "<=" (lhand b))
      then MATCH_MP_TAC th else NO_TAC) THEN ASM_ARITH_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k j. k + j <= 840
          ==> read (bytes(word_add ch1 (word k),j)) (m1:int64->byte) =
              read (bytes(word_add ch2 (word k),j)) (m2:int64->byte)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PCHK_MSUB_EQ THEN
    EXISTS_TAC `840` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k + 12 <= 840 /\
        s2n_pch_blob_in_gcc13_O2 (word_add ch1 (word k)) md n m1
        ==> s2n_pch_blob_gcc13_O2 (word_add ch1 (word k)) m1 =
            s2n_pch_blob_gcc13_O2 (word_add ch2 (word k)) m2 /\
            s2n_pch_blob_in_gcc13_O2 (word_add ch2 (word k)) md n m2`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC S2N_PCHK_BLOB_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_pch_in_gcc13_O2] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_pch_in_gcc13_O2"
    with Failure _ -> false)) THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_pch_view_gcc13_O2; s2n_pch_in_gcc13_O2; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [field_tac; field_tac; blobk_tac `784`; blobk_tac `760`; blobk_tac `808`;
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN COND_CASES_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [blobk_tac `56 + 32 * k`; field_tac];
    blobk_tac `784`; blobk_tac `760`; blobk_tac `808`;
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN blobk_tac `56 + 32 * k`]);;

let S2N_PCHK_CONTAINED_NONZERO = prove
 (`!(q:int64) j md n.
     contained (q,j) (md,n) /\ 0 < j /\ ~(md = word 0) /\
     val md + n <= 2 EXP 64
     ==> ~(q = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  UNDISCH_TAC `~(md:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(val(md:int64) + k MOD 2 EXP 64) MOD 2 EXP 64 =
                val md + k` SUBST1_TAC THENL
   [SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_PCHK_IN_NN = prove
 (`!(ch:int64) md n (m:int64->byte).
     s2n_pch_in_gcc13_O2 ch md n m /\ ~(md = word 0) /\
     val md + n <= 2 EXP 64
     ==> s2n_pchk_nn_gcc13_O2 ch m`,
  let tac =
    DISCH_THEN(fun ath ->
      FIRST_X_ASSUM(fun th -> MP_TAC(MP th ath)) THEN ASSUME_TAC ath) THEN
    DISCH_TAC THEN MATCH_MP_TAC S2N_PCHK_CONTAINED_NONZERO THEN
    ASM_MESON_TAC[LT_NZ; VAL_EQ_0] in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_pch_in_gcc13_O2; s2n_pchk_nn_gcc13_O2;
              s2n_pch_blob_in_gcc13_O2; s2n_pchk_blob_nn_gcc13_O2] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [tac; tac; tac;
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN tac]);;

let S2N_PCHK_LENGTH_U16S = prove
 (`!c. LENGTH(tls_list tls_u16 c) = 2 * LENGTH c`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16]
  THEN ARITH_TAC);;

let S2N_PCHK_DECODE_LENGTH = prove
 (`!l v r s c m e rest.
     s2n_get_client_hello_gcc13_O2 l = SOME(ClientHello v r s c m e,rest)
     ==> 38 + LENGTH s + 2 * LENGTH c + LENGTH m <= LENGTH l /\
         (!es. e = SOME es
               ==> 40 + LENGTH s + 2 * LENGTH c + LENGTH m +
                   LENGTH(tls_list tls_extension es) <= LENGTH l)`,
  let dth th = REWRITE_RULE[tls_decodes] th in
  let is_listvar_eq th =
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:byte list` &&
    not(vfree_in (lhs(concl th)) (rhs(concl th))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_get_client_hello_gcc13_O2] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[dth TLS_DECODES_GET_U16;
              dth TLS_DECODES_GET_BYTES;
              dth(MATCH_MP TLS_DECODES_GET_VECTOR
                   (ARITH_RULE `32 < 256 EXP 1`));
              dth(MATCH_MP TLS_DECODES_GET_VECTOR
                   (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`));
              dth(MATCH_MP TLS_DECODES_GET_U16_LIST
                   (ARITH_RULE `2 EXP 16 - 2 < 256 EXP 2`)); I_THM]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)))
  THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check is_listvar_eq)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_cond(lhs(concl th)))) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "tls_client_hello"] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th))))) THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
                S2N_PCHK_LENGTH_U16S; option_DISTINCT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; s2n_get_extension_list_gcc13_O2] THEN
  ASM_REWRITE_TAC[TLS_BIND_EQ_SOME] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_cond(lhs(concl th)))) THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term (fun t -> t = `ClientHello`)) (concl th)
    && is_comb(lhs(concl th)))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "tls_client_hello"] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[dth(MATCH_MP TLS_DECODES_GET_EXTENSIONS
                   (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`))]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)))
  THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check is_listvar_eq)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    mem (fst(dest_var(rhs(concl th)))) ["v"; "r"; "s"; "c"; "m"; "e"]))) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
              S2N_PCHK_LENGTH_U16S; option_INJ; tls_extensions;
              option_DISTINCT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_PCHK_LENGTH_EXTENSION = prove
 (`!x:tls_ext. LENGTH(tls_extension x) = 4 + LENGTH(SND x)`,
  REWRITE_TAC[FORALL_PAIR_THM; tls_extension; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_PCHK_EXT_BOUND = prove
 (`!es:tls_exts j.
     j < LENGTH es
     ==> LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4 +
         LENGTH(SND(EL j es)) <= LENGTH(tls_list tls_extension es)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; TLS_LIST_CLAUSES; EL; HD; TL; LENGTH;
              LENGTH_APPEND; S2N_PCHK_LENGTH_EXTENSION; LT_SUC] THENL
   [ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let S2N_PCHK_INDEX_NOTMEM = prove
 (`!t:int16 l. ~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[MEM; s2n_extension_index_gcc13_O2; LENGTH; DE_MORGAN_THM]);;

let S2N_PCHK_ID_MEM = prove
 (`!t. s2n_extension_id_gcc13_O2 t < 21
       ==> MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  SIMP_TAC[S2N_PCHK_INDEX_NOTMEM] THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN ARITH_TAC);;

let S2N_PCHK_VAL32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_PCHK_CONTAINED_OFFSET = prove
 (`!(md:int64) k j n.
     k + j <= n /\ n < 2 EXP 64 ==> contained (word_add md (word k),j) (md,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let S2N_PCHK_ZERO_ENTRY = prove
 (`!(e:int64) (m:int64->byte).
     read (bytes(e,32)) m = 0
     ==> read (bytes32(word_add e (word 8))) m = word 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PCHK_READN] THEN
  MP_TAC(ISPECL [`e:int64`; `32`; `8`; `4`; `m:int64->byte`]
                S2N_PCHK_MSUB) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PCHK_FIELDS_IN = prove
 (`!(ch:int64) md l v r sid cs m e rest s.
     s2n_get_client_hello_gcc13_O2 l = SOME(ClientHello v r sid cs m e,rest) /\
     s2n_client_hello_fields_gcc13_O2 ch md (ClientHello v r sid cs m e) s /\
     LENGTH l < 2 EXP 32
     ==> s2n_pch_in_gcc13_O2 ch md (LENGTH l) (read memory s)`,
  let table_th asl = snd(find (fun (_,th) ->
    can (find_term (fun x -> x = `s2n_parsed_extensions_list_gcc13_O2`))
        (concl th)) asl) in
  let zero_tac =
    W(fun (asl,w) ->
      let th = REWRITE_RULE[s2n_parsed_extensions_list_gcc13_O2]
                (table_th asl) in
      MP_TAC(SPEC `k:num` (CONJUNCT1(CONJUNCT2 th)))) THEN
    ASM_REWRITE_TAC[S2N_PCHK_ADD_ASSOC; LENGTH; CONJUNCT1 LT] THEN
    W(fun (asl,w) -> if is_imp(lhand w)
                     then ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]
                     else ALL_TAC) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[S2N_PCHK_ADD_ASSOC] o
               MATCH_MP S2N_PCHK_ZERO_ENTRY o
               REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_PCHK_ADD_ASSOC] THEN SIMP_TAC[]
  and blob_tac =
    DISCH_TAC THEN MATCH_MP_TAC S2N_PCHK_CONTAINED_OFFSET THEN
    W(fun (asl,w) ->
      let v = find_term (fun t -> match t with
          Comb(Const("val",_),Comb(Const("word",_),_)) -> true
        | _ -> false) w in
      let n = rand(rand v) in
      SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,n),`2 EXP 32`))
        (fun th -> REWRITE_TAC[MATCH_MP S2N_PCHK_VAL32 th]) THENL
       [ASM_ARITH_TAC; ALL_TAC]) THEN
    ASM_ARITH_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_PCHK_DECODE_LENGTH) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) =
        "s2n_client_hello_fields_gcc13_O2" with Failure _ -> false)) THEN
  REWRITE_TAC[s2n_client_hello_fields_gcc13_O2;
              s2n_client_hello_blob_gcc13_O2] THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_pch_in_gcc13_O2; s2n_pch_blob_in_gcc13_O2] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL [blob_tac; blob_tac; blob_tac; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun x -> x = `s2n_parsed_extensions_list_gcc13_O2`))
        (concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term (fun x -> x = `tls_list tls_extension`)) (concl th))) THEN
  STRUCT_CASES_TAC(ISPEC `e:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; FORALL_UNWIND_THM2] THEN
  REPEAT DISCH_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN zero_tac;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `a:tls_exts` o check (fun th ->
     is_forall(concl th) && fst(dest_forall(concl th)) = `es:tls_exts`))) THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `?j. j < LENGTH (a:tls_exts) /\
                     s2n_extension_id_gcc13_O2 (FST(EL j a)) = k` THENL
   [ALL_TAC; zero_tac] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  W(fun (asl,w) ->
    let th = REWRITE_RULE[s2n_parsed_extensions_list_gcc13_O2]
              (table_th asl) in
    MP_TAC(SPEC `j:num` (CONJUNCT1 th))) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_PCHK_ID_MEM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBST1_TAC(ISPEC `EL j (a:tls_exts)` (GSYM PAIR)) THEN
  REWRITE_TAC[s2n_parsed_extension_gcc13_O2; FST; SND] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      can (find_term (fun t -> t = `s2n_extension_id_gcc13_O2`))
          (lhs(concl th))
    then REWRITE_TAC[th] else NO_TAC) THEN
  REWRITE_TAC[S2N_PCHK_ADD_ASSOC] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(CONV_RULE S2N_PCHK_WORD_NORM_CONV) THEN
  CONV_TAC S2N_PCHK_WORD_NORM_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:tls_exts`; `j:num`] S2N_PCHK_EXT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN blob_tac);;

let S2N_PCHK_SAME_AT = prove
 (`!(L:int64) n k j s s'.
     read (memory :> bytes(L,n)) s' = read (memory :> bytes(L,n)) s /\
     k + j <= n
     ==> read (memory :> bytes(word_add L (word k),j)) s' =
         read (memory :> bytes(word_add L (word k),j)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_PCHK_MSUB_EQ THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_PCHK_SREADN = prove
 (`(!(a:int64) s.
      read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)) /\
   (!(a:int64) n s.
      read (memory :> bytelist(a,n)) s =
      bytelist_of_num n (read (memory :> bytes(a,n)) s))`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_PCHK_READN]);;

let S2N_PCHK_MEM_ID = prove
 (`!t. MEM t s2n_supported_extensions_gcc13_O2 <=>
       s2n_extension_id_gcc13_O2 t < 21`,
  GEN_TAC THEN EQ_TAC THEN REWRITE_TAC[S2N_PCHK_ID_MEM] THEN
  REWRITE_TAC[s2n_extension_id_gcc13_O2;
              s2n_supported_extensions_gcc13_O2] THEN
  REWRITE_TAC[MEM; s2n_extension_index_gcc13_O2] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ARITH_TAC);;

let S2N_PCHK_PE_ALT = prove
 (`!(p:int64) data (x:tls_ext) w s.
     s2n_parsed_extension_gcc13_O2 p data x w s <=>
     read (memory :> bytes64 p) s = data /\
     read (memory :> bytes32(word_add p (word 8))) s = word(LENGTH(SND x)) /\
     read (memory :> bytes32(word_add p (word 12))) s = word 0 /\
     ~bit 0 (read (memory :> bytes8(word_add p (word 16))) s) /\
     read (memory :> bytes16(word_add p (word 24))) s = FST x /\
     read (memory :> bytes16(word_add p (word 26))) s = word w /\
     read (memory :> bytes8(word_add p (word 28))) s = word 0`,
  REPEAT GEN_TAC THEN SUBST1_TAC(ISPEC `x:tls_ext` (GSYM PAIR)) THEN
  REWRITE_TAC[s2n_parsed_extension_gcc13_O2; FST; SND]);;

let S2N_PCHK_TABLE_EQ = prove
 (`!(L:int64) base es s s'.
     read (memory :> bytes(L,704)) s' = read (memory :> bytes(L,704)) s /\
     s2n_parsed_extensions_list_gcc13_O2 L base es s
     ==> s2n_parsed_extensions_list_gcc13_O2 L base es s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k j. k + j <= 704
          ==> read (memory :> bytes(word_add L (word k),j)) s' =
              read (memory :> bytes(word_add L (word k),j)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PCHK_SAME_AT THEN
    EXISTS_TAC `704` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k. k < 21
         ==> read (memory :> bytes64(word_add L (word(32 * k)))) s' =
             read (memory :> bytes64(word_add L (word(32 * k)))) s /\
             read (memory :> bytes32(word_add L (word(32 * k + 8)))) s' =
             read (memory :> bytes32(word_add L (word(32 * k + 8)))) s /\
             read (memory :> bytes32(word_add L (word(32 * k + 12)))) s' =
             read (memory :> bytes32(word_add L (word(32 * k + 12)))) s /\
             read (memory :> bytes8(word_add L (word(32 * k + 16)))) s' =
             read (memory :> bytes8(word_add L (word(32 * k + 16)))) s /\
             read (memory :> bytes16(word_add L (word(32 * k + 24)))) s' =
             read (memory :> bytes16(word_add L (word(32 * k + 24)))) s /\
             read (memory :> bytes16(word_add L (word(32 * k + 26)))) s' =
             read (memory :> bytes16(word_add L (word(32 * k + 26)))) s /\
             read (memory :> bytes8(word_add L (word(32 * k + 28)))) s' =
             read (memory :> bytes8(word_add L (word(32 * k + 28)))) s /\
             read (memory :> bytes(word_add L (word(32 * k)),32)) s' =
             read (memory :> bytes(word_add L (word(32 * k)),32)) s) /\
    read (memory :> bytes64(word_add L (word 672))) s' =
    read (memory :> bytes64(word_add L (word 672))) s /\
    read (memory :> bytes32(word_add L (word 680))) s' =
    read (memory :> bytes32(word_add L (word 680))) s /\
    read (memory :> bytes32(word_add L (word 684))) s' =
    read (memory :> bytes32(word_add L (word 684))) s /\
    read (memory :> bytes8(word_add L (word 688))) s' =
    read (memory :> bytes8(word_add L (word 688))) s /\
    read (memory :> bytes16(word_add L (word 696))) s' =
    read (memory :> bytes16(word_add L (word 696))) s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[S2N_PCHK_SREADN] THEN REPEAT STRIP_TAC THEN
    ((FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC) ORELSE
     (AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC));
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) =
        "s2n_parsed_extensions_list_gcc13_O2" with Failure _ -> false)) THEN
  REWRITE_TAC[s2n_parsed_extensions_list_gcc13_O2; S2N_PCHK_PE_ALT;
              S2N_PCHK_MEM_ID; S2N_PCHK_ADD_ASSOC] THEN
  ASM_SIMP_TAC[]);;

let S2N_PCHK_FIELDS_EQ = prove
 (`!(ch:int64) md h s s'.
     read (memory :> bytes(ch,840)) s' = read (memory :> bytes(ch,840)) s /\
     s2n_client_hello_fields_gcc13_O2 ch md h s
     ==> s2n_client_hello_fields_gcc13_O2 ch md h s'`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_client_hello` (cases "tls_client_hello")) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!k j. k + j <= 840
          ==> read (memory :> bytes(word_add ch (word k),j)) s' =
              read (memory :> bytes(word_add ch (word k),j)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PCHK_SAME_AT THEN
    EXISTS_TAC `840` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!base es.
      s2n_parsed_extensions_list_gcc13_O2 (word_add ch (word 56)) base es s'
      <=>
      s2n_parsed_extensions_list_gcc13_O2 (word_add ch (word 56)) base es s`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EQ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ]
      S2N_PCHK_TABLE_EQ) THEN
    ASM_SIMP_TAC[ARITH] THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) =
        "s2n_client_hello_fields_gcc13_O2" with Failure _ -> false)) THEN
  REWRITE_TAC[s2n_client_hello_fields_gcc13_O2;
              s2n_client_hello_blob_gcc13_O2; S2N_PCHK_ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[S2N_PCHK_SREADN] THEN ASM_SIMP_TAC[ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the setup, the prefix and the calls.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
    `htype:int32`; `chflags:byte`; `cdata:int64`; `csize:int32`;
    `calloc:int32`; `cg:byte`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `l:byte list`; `u:byte`; `v:byte`; `lv0:byte`;
    `r0:byte list`; `sid0:int32#byte list`; `cs0:int32#byte list`;
    `cm0:int32#byte list`; `e0:num->(int32#byte list)#int16`; `h:H`;
    `cont:int64#num->num`; `p:int64`; `h1:H`; `h2:H`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1296 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `mcf:int64`; `msf:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC mc THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memcpy" (REWRITE_RULE[memcpy_contract] mcc) THEN
    ASSUME_TAC msc THEN LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc)
    THEN ASSUME_TAC mmc THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_PCHK_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1296):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 1296 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PCHK_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29`;;

let S2N_PCHK_MAIN_RUN subs stops =
  S2N_PCHK_RUN_GEN_TAC (S2N_PCHK_EXEC,
    [layout "s2n_calculate_stacktrace",
     (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_PCHK_EXEC
                [`pc:num`; `read X30 s`] k)] @ subs, stops);;

let S2N_PCHK_HRR_ALT = prove
 (`!actual mode cv sv htype.
     ~(mode = word 1)
     ==> (s2n_pch_hrr_gcc13_O2 actual mode cv sv htype <=>
          33 < val(if ~(actual = word 0) then actual else sv) /\
          bit 4 htype)`,
  SIMP_TAC[s2n_pch_hrr_gcc13_O2; s2n_connection_protocol_version_gcc13_O2]);;

let S2N_PCHK_IS_HRR = prove
 (`!conn actual mode cv sv htype pc returnaddress stackpointer.
     ~(mode = word 1) /\
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word 32),32)
                    (word pc,libs2n_size) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 32),32))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_hello_retry_handshake) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\
                   33 < val(if ~(actual = word 0) then actual else sv) /\
                   bit 4 htype
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                `sv:byte`; `htype:int32`; `pc:num`; `returnaddress:int64`;
                `stackpointer:int64`]
   S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[s2n_connection_protocol_version_gcc13_O2]);;

let S2N_PCHK_HRR_TAC =
  let tac = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PCHK_EXEC, S2N_PCHK_IS_HRR) in
  fun k ->
    tac [`conn:int64`; `actual:byte`; `mode:int32`;
         `read (memory :> bytes8(word_add conn (word 161))) s`; `sv:byte`;
         `htype:int32`; `pc:num`; `read X30 s`; `read SP s`] k;;

let S2N_PCHK_HRRC =
  `33 < val(if ~(actual = word 0) then actual else sv:byte) /\
   bit 4 (htype:int32)`;;

let S2N_PCHK_MAIN_DRIVE subs stops =
  S2N_PCHK_DRIVE_TAC (S2N_PCHK_MAIN_RUN subs stops) stops S2N_PCHK_CMP_PC_THS;;

let S2N_PCHK_PLT_CALL_TAC label args k =
  ARM_STEPS_TAC S2N_PCHK_EXEC [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_PCHK_EXEC ((k + 1)--(k + 3)) THEN
  S2N_CALL_TAC label S2N_PCHK_EXEC args (k + 4);;

let S2N_PCHK_NOHRR_SETUP_TAC =
  SUBGOAL_THEN `~bit 5 (chflags:byte) /\ cdata:int64 = word 0`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `csize:int32 = word 0 /\ calloc:int32 = word 0`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    mem (fst(dest_var(lhs(concl th)))) ["cdata"; "csize"; "calloc"]))) THEN
  ASM_REWRITE_TAC[];;

let S2N_PCHK_NZ_TAC tm =
  SUBGOAL_THEN (mk_neg(mk_eq(tm,`word 0:int64`))) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PCHK_NONZERO THEN EXISTS_TAC `1` THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; ARITH_TAC];
    ALL_TAC];;

let S2N_PCHK_DATA_SUB = prove
 (`!pc (x:int64#num) k n.
     nonoverlapping (word(pc + libs2n_data),libs2n_data_size) x /\
     libs2n_data <= k /\ k + n <= libs2n_data + libs2n_data_size
     ==> nonoverlapping (word(pc + k),n) x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC
   [`word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
    `p1:int64`; `p2:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_SUB; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `word(pc + k):int64 = word_add (word(pc + libs2n_data))
                                               (word(k - libs2n_data))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  W(fun (asl,w) -> MP_TAC(SPECL [`k - libs2n_data`; `2 EXP 64`] MOD_LE)) THEN
  ASM_ARITH_TAC);;

let S2N_PCHK_SLOTS =
  map (fun (s,n) -> layout s,n)
   ["got_tls_get_addr",8; "got_memmove",8; "got_memset",8; "got_memcpy",8;
    "got_malloc",8; "got_free",8; "data_s_s2n_stack_traces_enabled",1;
    "data_s2n_mem_malloc_cb",8; "data_s2n_mem_free_cb",8;
    "data_initialized",1; "data_s2n_extension_ianas_to_ids",60;
    "data_s2n_in_unit_test_value",1; "data_s2n_in_integ_test_value",1];;

let S2N_PCHK_SLOT_RULE =
  let lemma = REWRITE_RULE[] S2N_PCHK_DATA_SUB in
  fun (k,n) ->
    let kt = mk_small_numeral k and nt = mk_small_numeral n in
    let x = `x:int64#num` in
    let th = SPECL [`pc:num`; x; kt; nt] lemma in
    let ant = lhand(concl th) in
    let a1,rest = dest_conj ant in
    let side = EQT_ELIM(NUM_REDUCE_CONV rest) in
    GEN x (DISCH a1 (MP th (CONJ (ASSUME a1) side)));;

let S2N_PCHK_SLOTS_TAC =
  let d = `(word(pc + 1016080):int64,205832)` in
  let rules = map S2N_PCHK_SLOT_RULE S2N_PCHK_SLOTS in
  W(fun (asl,w) ->
    let one rule th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) when a = d ->
          [MATCH_MP rule th]
      | Comb(Comb(Const("nonoverlapping",_),a),b) when b = d ->
          [ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
            (MATCH_MP rule (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th))]
      | _ -> [] in
    let facts = List.concat (map (fun (_,th) ->
      List.concat (map (fun r -> try one r th with Failure _ -> [])
                       rules)) asl) in
    MAP_EVERY ASSUME_TAC facts);;

let S2N_PCHK_SLOTS_ALL_TAC =
  let d = `(word(pc + 1016080):int64,205832)` in
  let rules = map S2N_PCHK_SLOT_RULE S2N_PCHK_SLOTS in
  W(fun (asl,w) ->
    let one rule th =
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),a)),_)
          when a = d -> [MATCH_MP (MATCH_MP MONO_ALL rule) th]
      | _ -> [] in
    let facts = List.concat (map (fun (_,th) ->
      List.concat (map (fun r -> try one r th with Failure _ -> [])
                       rules)) asl) in
    MAP_EVERY ASSUME_TAC facts);;

let S2N_PCHK_SIM_TAC (lenth,execth,subth) extra =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC([C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] @ extra) THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
    (fun (asl,w as gl) ->
       if is_imp w && is_imp(lhand w) then
        (ANTS_TAC THENL
          [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
           ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
           TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
           (FIRST_ASSUM ACCEPT_TAC ORELSE
            (ASM_REWRITE_TAC extra THEN NO_TAC) ORELSE
            NONOVERLAPPING_TAC ORELSE
            DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
            DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
            (ASM_REWRITE_TAC extra THEN S2N_VAL_ARITH_TAC) ORELSE
            (PRINT_GOAL_TAC THEN FAIL_TAC "S2N_PCHK_SIM_TAC: side condition"));
           ALL_TAC]) gl
       else ALL_TAC gl) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC extra THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      if (try fst(dest_const(fst(strip_comb w))) = "eventually"
          with Failure _ -> false)
      then RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      else
       (REWRITE_TAC[ADD_CLAUSES] THEN
        (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
         (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
        (PRINT_GOAL_TAC THEN FAIL_TAC
          "S2N_PCHK_SIM_TAC: precondition")));;

let S2N_PCHK_MEMMOVE_SIM = S2N_PCHK_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PCHK_EXEC,
    S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) [];;

let S2N_PCHK_FILTER0 = prove
 (`!regions align heap_repr live alloc free (h:H) s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> FILTER (\(q,m). ~(q = word 0)) (live h) = live h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FILTER_ALL THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_SIMP_TAC[]);;

let S2N_PCHK_MEMMOVE1_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`]
    `read (memory :> bytes(word_add conn (word 2776),
                           val(word 32:int64))) s = R_old`) ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_PCHK_MEMMOVE_SIM [`word_add stackpointer (word 424):int64`;
     `word_add conn (word 2776):int64`; `word 32:int64`; `R_old:num`;
     `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
     `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_PCHK_PREFIX_SUBS =
  [layout "s2n_is_hello_retry_handshake", S2N_PCHK_HRR_TAC;
   layout "plt_memcpy",
   S2N_PCHK_PLT_CALL_TAC "memcpy"
    [`read X0 s`; `read X1 s`; `read X2 s`; `X_old:num`; `read X30 s`];
   layout "s2n_ensure_memmove_trace", S2N_PCHK_MEMMOVE1_TAC];;

let S2N_PCHK_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

let S2N_PCHK_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_PCHK_IDEMPOT_TAC THEN
    S2N_PCHK_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PCHK_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PCHK_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN
      REWRITE_TAC[S2N_PCHK_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV)
      THEN ASM_REWRITE_TAC[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_PCHK_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_PCHK_COLLECT_TAC = S2N_PCHK_SUB_TAC
   (S2N_PCHK_EXEC,
    S2N_COLLECT_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_PCHK_COLLECT_ARGS cdata csize calloc cg v x wc =
  [`word_add conn (word 2752):int64`; `word_add conn (word 1872):int64`;
   cdata; csize; calloc; cg; v; `bdata:int64`; `bsize:int32`; `rc:int32`;
   wc; x; `h:H`; `cont:int64#num->num`; `p:int64`; `h1:H`;
   `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
   `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let S2N_PCHK_CONTAINED_BOUND = prove
 (`!(q:int64) k a n.
     contained (q,k) (a,n) /\ val a + n < 2 EXP 64 /\ 0 < k
     ==> val q + k <= val a + n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `val(q:int64) = val(a:int64) + val(word_sub q a)`
   (fun th -> REWRITE_TAC[th] THEN ASM_ARITH_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [WORD_RULE `q:int64 = word_add a (word_sub q a)`] THEN
  REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  ASM_ARITH_TAC);;

let S2N_PCHK_REGION_BOUND = prove
 (`!(q:int64) k regions.
     EX (contained (q,k)) regions /\
     ALL (\(a,n). val a + n < 2 EXP 64) regions /\ 0 < k
     ==> val q + k < 2 EXP 64`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`q:int64`; `k:num`; `a:int64`; `n:num`]
     S2N_PCHK_CONTAINED_BOUND) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_PCHK_COPY_AT = prove
 (`!(a:int64) b n k j s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(b,n)) s' /\
     k + j <= n
     ==> read (memory :> bytes(word_add a (word k),j)) s =
         read (memory :> bytes(word_add b (word k),j)) s'`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_PCHK_MSUB_EQ THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_PCHK_COPY_BLOB = prove
 (`!(a:int64) b n s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(b,n)) s' /\
     24 <= n
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s' /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s' /\
         read (memory :> bytes32(word_add a (word 12))) s =
         read (memory :> bytes32(word_add b (word 12))) s' /\
         read (memory :> bytes8(word_add a (word 16))) s =
         read (memory :> bytes8(word_add b (word 16))) s'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PCHK_SREADN] THEN AP_TERM_TAC THENL
   [ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
     `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
    MATCH_MP_TAC S2N_PCHK_COPY_AT THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_PCHK_COPY_AT THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_PCHK_COPY_AT THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_PCHK_COPY_AT THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_PCHK_S0_TAC =
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`]
   S2N_PCHK_FILTER0) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ALLOC_INIT_TAC `s0:armstate` THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`;
    `val(word_sub (wc:int32) rc)`; `p:int64`; `h1:H`]
   ALLOCATOR_MODEL_ALLOC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
     if is_eq(concl th) &&
        can (find_term (fun t -> match t with
               Const("bytelist",_) -> true | _ -> false)) (lhand(concl th)) &&
        rand(concl th) = `l:byte list`
     then STRIP_ASSUME_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th)
     else NO_TAC) THEN
  SUBGOAL_THEN
    `~(wc:int32 = rc)
     ==> !s'. ALL (\b. read (memory :> bytes b) s' = cont b)
                  ((live:H->(int64#num)list) h)
              ==> read (memory :> bytes(word_add bdata (word(val(rc:int32))),
                                        val(word_sub wc rc))) s' =
                  num_of_bytelist l`
   ASSUME_TAC THENL
    [DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
       lhand(concl th) = `~(wc:int32 = rc)`)) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     MATCH_MP_TAC S2N_PCHK_SUBRANGE THEN
     EXISTS_TAC `s0:armstate` THEN ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `EX (contained (bdata:int64,val(bsize:int32)))
                     ((live:H->(int64#num)list) h)` THEN
     MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
     REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
     MATCH_MP_TAC CONTAINED_TRANS THEN
     MAP_EVERY EXISTS_TAC [`bdata:int64`; `val(bsize:int32)`] THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
     REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
     ASM_REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
     MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
     DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE
      `r < 2 EXP 32 ==> r < 2 EXP 64`] THEN
     ASM_ARITH_TAC;
     ALL_TAC] THEN
  ABBREV_TAC `X_old = read (memory :> bytes(word_add conn (word 2752),840)) s0`
  THEN
  ABBREV_TAC `R_old = read (memory :> bytes(word_add conn (word 2776),32)) s0`
  THEN
  SUBGOAL_THEN
   `!s. read (memory :> bytes(word_add stackpointer (word 456),840)) s = X_old
        ==> read (memory :> bytes64(word_add stackpointer (word 456))) s =
            read (memory :> bytes64(word_add conn (word 2752))) s0 /\
            read (memory :> bytes32(word_add stackpointer (word 464))) s =
            read (memory :> bytes32(word_add conn (word 2760))) s0 /\
            read (memory :> bytes32(word_add stackpointer (word 468))) s =
            read (memory :> bytes32(word_add conn (word 2764))) s0 /\
            read (memory :> bytes8(word_add stackpointer (word 472))) s =
            read (memory :> bytes8(word_add conn (word 2768))) s0`
  MP_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`word_add stackpointer (word 456):int64`;
                  `word_add conn (word 2752):int64`; `840`;
                  `s:armstate`; `s0:armstate`] S2N_PCHK_COPY_BLOB) THEN
    ASM_REWRITE_TAC[ARITH; S2N_PCHK_ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SIMP_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  S2N_PCHK_NZ_TAC `word_add stackpointer (word 424):int64` THEN
  S2N_PCHK_NZ_TAC `word_add stackpointer (word 456):int64` THEN
  S2N_PCHK_NZ_TAC `word_add conn (word 2776):int64` THEN
  S2N_PCHK_NZ_TAC `word_add conn (word 2752):int64` THEN
  S2N_PCHK_NZ_TAC `word_add conn (word 1872):int64`;;

let S2N_PCHK_FREE_TAC = S2N_PCHK_SUB_TAC (S2N_PCHK_EXEC, S2N_PCHK_FREE);;

let S2N_PCHK_FREE_ARGS data size allocated g h h' cont =
  [`word_add stackpointer (word 456):int64`; data; size; allocated; g; h;
   cont; h'; `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
   `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
   `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_PCHK_COPYFACTS_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let g = `word_add stackpointer (word 472):int64` in
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Const("!",_),Abs(v,Comb(Comb(Const("==>",_),a),c)))
        when can (find_term ((=) `X_old:num`)) a &&
             can (find_term ((=) g)) c ->
        FIRST_ASSUM(fun th2 ->
          let c = vsubst [s,v] a in
          if concl th2 = c then STRIP_ASSUME_TAC(MP (SPEC s th) th2)
          else NO_TAC)
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bytes of a block as a list are determined by the number that its      *)
(* bytes make, so a state that has the same number in the block has the      *)
(* same list.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_BYTELIST_SAME = prove
 (`!(a:int64) n s' s (l:byte list).
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     read (memory :> bytelist(a,n)) s = l
     ==> read (memory :> bytelist(a,n)) s' = l`,
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A byte of the struct (the flags byte, at offset 834 of the 840 bytes at   *)
(* conn + 2752) is determined by the 840 bytes.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_BYTE3586 = prove
 (`!(conn:int64) s' s.
     read (memory :> bytes(word_add conn (word 2752),840)) s' =
     read (memory :> bytes(word_add conn (word 2752),840)) s
     ==> read (memory :> bytes8(word_add conn (word 3586))) s' =
         read (memory :> bytes8(word_add conn (word 3586))) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PCHK_SREADN] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`word_add conn (word 2752):int64`;
                 `word_add conn (word 2752):int64`; `840`; `834`; `1`;
                 `s':armstate`; `s:armstate`] S2N_PCHK_COPY_AT) THEN
  ASM_REWRITE_TAC[ARITH; S2N_PCHK_ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frame of the callee (the 32 bytes of the random for a message of at   *)
(* least 34 bytes, else the whole message) is subsumed by the frame of the   *)
(* committed theorem (the whole message, in the last place of the callee's   *)
(* memory regions), which the simulation of the paths uses.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PCHK_PARSE_FRAME_TAC =
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
          [TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL); ALL_TAC]) THEN
  TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPEC `msz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ABBREV_TAC `k = val(msz:int32)` THEN DISCH_TAC THEN
    SUBSUMED_MAYCHANGE_TAC;
    MATCH_ACCEPT_TAC SUBSUMED_REFL];;

let S2N_PCHK_PARSE_OK = prove
 (`!ch md msz l v r sid cs m e rest pc returnaddress stackpointer
    tga mmf msf tlsb ea el ev.
     ~(ch = word 0) /\
     s2n_get_client_hello_gcc13_O2 l = SOME(ClientHello v r sid cs m e,rest) /\
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 352 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 352),352))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60; ea,el] /\
     ~(md = word 0) /\ val md + val msz < 2 EXP 64 /\
     val ch + 840 <= 2 EXP 64 /\
     ALL (nonoverlapping (ch,840))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_extension_ianas_to_ids),60;
       word_sub stackpointer (word 352),352; tlsb,libs2n_tls_size;
       ea,el; md,val msz] /\
     ALL (nonoverlapping (md,val msz))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_extension_ianas_to_ids),60;
       word_sub stackpointer (word 352),352; tlsb,libs2n_tls_size;
       ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_parse_raw) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ch /\
               read (memory :> bytes64 ch) s = md /\
               read (memory :> bytes32(word_add ch (word 8))) s = msz /\
               read (memory :> bytelist(md,val msz)) s = l /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(word_add md (word 2),32)) s = 0 /\
               read (memory :> bytelist(md,val msz)) s = S2N_CHV2_ERASED l /\
               s2n_client_hello_fields_gcc13_O2 ch md
                (ClientHello v r sid cs m e) s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add ch (word 24),809);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE [memory :> bytes(md,val msz)] ,,
           MAYCHANGE
            [memory :> bytes(word_sub stackpointer (word 352),352)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ch:int64`; `md:int64`; `msz:int32`; `l:byte list`; `pc:num`;
                `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
                `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
                `el:num`; `ev:num`]
   S2N_CLIENT_HELLO_PARSE_RAW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL
     [S2N_PCHK_PARSE_FRAME_TAC;
      MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
      EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]]) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ; option_DISTINCT] THEN
  MESON_TAC[]);;

let S2N_PCHK_PARSE_ERR = prove
 (`!ch md msz l pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     ~(ch = word 0) /\
     s2n_get_client_hello_gcc13_O2 l = NONE /\
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 352 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 352),352))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60; ea,el] /\
     ~(md = word 0) /\ val md + val msz < 2 EXP 64 /\
     val ch + 840 <= 2 EXP 64 /\
     ALL (nonoverlapping (ch,840))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_extension_ianas_to_ids),60;
       word_sub stackpointer (word 352),352; tlsb,libs2n_tls_size;
       ea,el; md,val msz] /\
     ALL (nonoverlapping (md,val msz))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_extension_ianas_to_ids),60;
       word_sub stackpointer (word 352),352; tlsb,libs2n_tls_size;
       ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_parse_raw) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ch /\
               read (memory :> bytes64 ch) s = md /\
               read (memory :> bytes32(word_add ch (word 8))) s = msz /\
               read (memory :> bytelist(md,val msz)) s = l /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0xffffffff /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
               word(s2n_client_hello_error_gcc13_O2 l))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add ch (word 24),809);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE [memory :> bytes(md,val msz)] ,,
           MAYCHANGE
            [memory :> bytes(word_sub stackpointer (word 352),352)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ch:int64`; `md:int64`; `msz:int32`; `l:byte list`; `pc:num`;
                `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
                `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
                `el:num`; `ev:num`]
   S2N_CLIENT_HELLO_PARSE_RAW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL
     [S2N_PCHK_PARSE_FRAME_TAC;
      MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
      EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]]) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ; option_DISTINCT] THEN
  MESON_TAC[]);;

let S2N_PCHK_IDS_BYTE = prove
 (`!pc d i s.
     i < 60
     ==> read (memory :> bytes8(word(pc + d + i))) s =
         word((read (memory :> bytes(word(pc + d),60)) s DIV 2 EXP (8 * i))
              MOD 2 EXP 8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PCHK_SREADN] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ADD_ASSOC] THEN
  SUBST1_TAC(ISPECL [`pc + d:num`; `i:num`] (INST_TYPE [`:64`,`:N`] WORD_ADD))
  THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`word(pc + d):int64`; `60`; `i:num`; `1`;
                 `read memory (s:armstate)`] S2N_PCHK_MSUB) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 60 ==> i + 1 <= 60`; MULT_CLAUSES]);;

let S2N_PCHK_BYTE_OF32 = prove
 (`!(a:int64) n s.
     read (memory :> bytes32 a) s = word n /\ n < 256
     ==> read (memory :> bytes8 a) s = word n`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int32->num`) THEN
  REWRITE_TAC[S2N_PCHK_SREADN; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `read (memory :> bytes(a:int64,4)) s < 2 EXP 32 /\
                n < 2 EXP 32` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    MP_TAC(ISPECL [`a:int64`; `4`; `read memory (s:armstate)`]
      READ_BYTES_BOUND) THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]] THEN
  DISCH_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(a:int64,1)) s =
                read (memory :> bytes(a,4)) s MOD 2 EXP (8 * 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
    CONV_TAC(DEPTH_CONV NUM_MIN_CONV) THEN REFL_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let S2N_PCHK_SP_LOW = prove
 (`!(sp:int64) sk k j.
     nonoverlapping (word_sub sp (word sk),sk + k) (word 0,1) /\
     sk + k <= 2 EXP 64 /\ j < k
     ==> j <= val(word_add sp (word j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
  REWRITE_TAC[WORD_SUB_0; ARITH_RULE `0 < 1`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `word_add sp (word j):int64 =
                word_add (word_sub sp (word sk)) (word(sk + j))`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + j) MOD 2 EXP 64 = sk + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(word_sub sp (word sk):int64) + sk + j) MOD 2 EXP 64 =
                val(word_sub sp (word sk):int64) + sk + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_PCHK_SID_BOUND = prove
 (`!l v r s c m e rest.
     s2n_get_client_hello_gcc13_O2 l = SOME(ClientHello v r s c m e,rest)
     ==> LENGTH s <= 32`,
  let dth th = REWRITE_RULE[tls_decodes] th in
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_get_client_hello_gcc13_O2] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[
    dth(MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `32 < 256 EXP 1`))]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_cond(lhs(concl th)))) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "tls_client_hello"] THEN
    ASM_MESON_TAC[tls_bounded];
    ALL_TAC] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term (fun t -> t = `ClientHello`)) (concl th)
    && is_comb(lhs(concl th)))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "tls_client_hello"] THEN
  ASM_MESON_TAC[tls_bounded]);;

let S2N_PCHK_ALL_CONT2 = prove
 (`!(l:(int64#num)list) p n y (cont:int64#num->num) s.
     ALL (\(q,m). ~(q = p)) l
     ==> (ALL (\b. read (memory :> bytes b) s =
                   (if b = (p,n) then y else cont b)) l <=>
          ALL (\b. read (memory :> bytes b) s = cont b) l)`,
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_PCHK_IDS_TAC =
  ABBREV_TAC
   `IDS = read (memory :> bytes(word(pc + data_s2n_extension_ianas_to_ids),
                                60)) s0` THEN
  SUBGOAL_THEN
   `!i. i < 60
        ==> word((IDS DIV 2 EXP (8 * i)) MOD 2 EXP 8):byte =
            word(s2n_extension_id_gcc13_O2(word i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "IDS" THEN
    ASM_SIMP_TAC[GSYM S2N_PCHK_IDS_BYTE];
    ALL_TAC];;

let S2N_PCHK_IDS_AT_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
   `!i. i < 60
        ==> read (memory :> bytes8
                   (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
            word(s2n_extension_id_gcc13_O2(word i))`)
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[S2N_PCHK_IDS_BYTE];
    ALL_TAC];;

let S2N_PCHK_SOME_CASES = prove
 (`!x:(tls_client_hello#byte list)option.
     ~(x = NONE)
     ==> ?v r sid cs m e rest. x = SOME(ClientHello v r sid cs m e,rest)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:(tls_client_hello#byte list)option`
    (cases "option")) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  STRUCT_CASES_TAC(ISPEC `a:tls_client_hello#byte list` PAIR_SURJECTIVE) THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_client_hello` (cases "tls_client_hello")) THEN
  REWRITE_TAC[PAIR_EQ; injectivity "tls_client_hello"] THEN MESON_TAC[]);;

let S2N_PCHK_PARSE_PREP_TAC =
  SUBGOAL_THEN `352 <= val(word_add stackpointer (word 352):int64)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PCHK_SP_LOW THEN
    MAP_EVERY EXISTS_TAC [`sk:num`; `1296`] THEN
    REPEAT CONJ_TAC THENL
     [NONOVERLAPPING_TAC; ASM_REWRITE_TAC[]; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(p:int64) + val(word_sub (wc:int32) rc) < 2 EXP 64`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PCHK_REGION_BOUND THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(val(word_sub (wc:int32) rc) <= val(word 0:int32))` THEN
    REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add conn (word 2752):int64) + 840 <= 2 EXP 64`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word_add conn (word 2752):int64) = val conn + 2752`
    SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      SIMP_TAC[MOD_LT; ARITH_RULE `2752 < 2 EXP 64`] THEN
      MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (p,val(word_sub (wc:int32) rc)))
                   ((live:H->(int64#num)list) h1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EX; CONTAINED_REFL]; ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (p:int64,val(word_sub (wc:int32) rc))) regions` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_PCHK_ADD_ASSOC]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

let S2N_PCHK_CONT2_TAC sv abbrev =
  S2N_PCHK_SNAPSHOT_UPDATE_TAC sv THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_alloc_snapshot(concl th) && rand(concl th) = sv)) THEN
  (if abbrev then
     ABBREV_TAC (vsubst [sv,`s:armstate`]
      `Y1 = read (memory :> bytes(p,val(word_sub (wc:int32) rc))) s`)
   else ALL_TAC) THEN
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
   `ALL (\b. read (memory :> bytes b) s =
             (if b = (p,val(word_sub (wc:int32) rc)) then Y1 else cont b))
        ((live:H->(int64#num)list) h)`) ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_PCHK_ALL_CONT2]; ALL_TAC];;

let S2N_PCHK_CONT2 =
  `\b. if b = (p,val(word_sub (wc:int32) rc)) then Y1:num
       else (cont:int64#num->num) b`;;

let S2N_PCHK_WORD_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_PCHK_ZX_CONV =
  SIMP_CONV[S2N_PCHK_WORD_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_PCHK_ZX8_EQ0 = prove
 (`!n. n < 256 ==> (word_zx (word n:byte):int32 = word 0 <=> n = 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 8 = 256`]);;

let S2N_PCHK_AND255 = prove
 (`!n. n < 256
       ==> word_and (word_zx (word_zx (word n:byte):int32):int64) (word 255) =
           word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `255 = 2 EXP 8 - 1`; WORD_AND_MASK_WORD] THEN
  AP_TERM_TAC THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 8 = 256`]);;

let S2N_PCHK_EX_CONTAINED_SUB = prove
 (`!(p:int64) n k j regions.
     EX (contained (p,n)) regions /\ k + j <= n
     ==> EX (contained (word_add p (word k),j)) regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `EX (contained (p:int64,n)) regions` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN
  MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_PCHK_SUBBLOCK_TAC k j =
  let tm = subst [k,`k:num`; j,`j:num`]
   `EX (contained (word_add p (word k):int64,j)) regions` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PCHK_EX_CONTAINED_SUB THEN
    EXISTS_TAC `val(word_sub (wc:int32) rc)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `38 + LENGTH(hsid:byte list) <= val(word_sub (wc:int32) rc)`))
    THEN ARITH_TAC;
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC tm;;

let S2N_PCHK_VAL_SL = prove
 (`!n. n < 256 ==> val(word n:int64) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_PCHK_MIN33 = prove
 (`!b:byte.
     word_zx(if ~((&(val(word_zx b:int32)):int) - &33 =
                  &(val(word_sub (word_zx b:int32) (word 33))) /\
                  ~(val(word_sub (word_zx b:int32) (word 33)) = 0))
             then word_zx b:int32 else word 33):byte =
     (if val b <= 33 then b else word 33)`,
  GEN_TAC THEN
  SIMP_TAC[S2N_PCHK_NOCARRY_IMM; ARITH; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `word_zx (b:byte):int32 = word 33 <=> val b = 33`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH] THEN
  SUBGOAL_THEN `~(33 <= val(b:byte) /\ ~(val b = 33)) <=> val b <= 33`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_PCHK_ZX_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_PCHK_CONNBYTES_TAC sv =
  let r160 = vsubst [sv,`s:armstate`]
    `read (memory :> bytes8 (word_add conn (word 160))) s`
  and r161 = vsubst [sv,`s:armstate`]
    `read (memory :> bytes8 (word_add conn (word 161))) s` in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && (lhs(concl th) = r160 || lhs(concl th) = r161) &&
       can (find_term (fun t -> match t with
              Comb(Const("word_zx",_),Comb(Const("word_zx",_),_)) -> true
            | _ -> false)) (rhs(concl th))
    then ASSUME_TAC(REWRITE_RULE[S2N_PCHK_MIN33]
                     (CONV_RULE(RAND_CONV S2N_PCHK_ZX_CONV) th))
    else NO_TAC));;

let S2N_PCHK_ZERO_SUB = prove
 (`!(a:int64) n k j s.
     read (memory :> bytes(a,n)) s = 0 /\ k + j <= n
     ==> read (memory :> bytes(word_add a (word k),j)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S2N_PCHK_MSUB; DIV_0; MOD_0]);;

let S2N_PCHK_ZERO_BLOB = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,840)) s = 0
     ==> read (memory :> bytes64 a) s = word 0 /\
         read (memory :> bytes32(word_add a (word 8))) s = word 0 /\
         read (memory :> bytes32(word_add a (word 12))) s = word 0 /\
         read (memory :> bytes8(word_add a (word 16))) s = word 0 /\
         read (memory :> bytes8(word_add a (word 834))) s = word 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PCHK_SREADN] THEN AP_TERM_TAC THENL
   [ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
     `bytes(p:int64,8) = bytes(word_add p (word 0),8)`];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC S2N_PCHK_ZERO_SUB THEN EXISTS_TAC `840` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_PCHK_ZERO_BYTES_OFF = prove
 (`!(a:int64) k n s.
      (!i. i < n
           ==> read (memory :> bytes8 (word_add a (word(k + i)))) s = word 0)
      ==> read (memory :> bytes(word_add a (word k),n)) s = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PCHK_ZERO_BYTES THEN
  ASM_SIMP_TAC[S2N_PCHK_ADD_ASSOC]);;

let S2N_PCHK_MEMSET_TAC k =
  let sv = mk_var("s"^string_of_int(k+4),`:armstate`) in
  S2N_PCHK_PLT_CALL_TAC "memset"
   [`read X0 s`; `read X1 s`; `read X2 s`; `read X30 s`] k THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && vfree_in sv (concl th)
    then ASSUME_TAC(MATCH_MP S2N_PCHK_ZERO_BYTES_OFF
          (REWRITE_RULE[WORD_ZX_0] th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `0` &&
       vfree_in sv (concl th)
    then STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
          (REWRITE_RULE[S2N_PCHK_ADD_ASSOC] (MATCH_MP S2N_PCHK_ZERO_BLOB th)))
    else NO_TAC);;

let S2N_PCHK_HRR_PREFIX_SUBS =
  S2N_PCHK_PREFIX_SUBS @ [layout "plt_memset", S2N_PCHK_MEMSET_TAC];;

let S2N_PCHK_HRR_S0_TAC =
  ABBREV_TAC `CD = read (memory :> bytes(cdata,val(csize:int32))) s0` THEN
  SUBGOAL_THEN
   `!s'. ALL (\b. read (memory :> bytes b) s' = cont b)
             ((live:H->(int64#num)list) h)
         ==> read (memory :> bytes(cdata,val(csize:int32))) s' = CD`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `cdata:int64 = word 0` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `cdata:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `CD = 0` SUBST1_TAC THENL
       [EXPAND_TAC "CD"; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `cdata:int64 = word 0`;
                  ASSUME `csize:int32 = word 0`;
                  VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(cdata:int64 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC S2N_PCHK_SUBRANGE THEN EXISTS_TAC `s0:armstate` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      EXISTS_TAC `(cdata:int64,val(calloc:int32))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. read (bytes(word_add stackpointer (word 456),840)) m = X_old /\
        read (bytes(cdata,val(csize:int32))) m = CD
        ==> s2n_pch_view_gcc13_O2 (word_add stackpointer (word 456)) m =
            (lv0,r0,sid0,cs0,cm0,e0) /\
            s2n_pch_in_gcc13_O2 (word_add stackpointer (word 456)) cdata
             (val csize) m`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`word_add conn (word 2752):int64`;
                  `word_add stackpointer (word 456):int64`; `cdata:int64`;
                  `val(csize:int32)`; `read memory s0`; `m:int64->byte`]
                 S2N_PCHK_VIEW_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]; ALL_TAC]
    THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[GSYM th]) ASSUME_TAC)
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s'. read (memory :> bytes(word_add stackpointer (word 456),840)) s' =
         X_old
         ==> read (memory :> bytes(word_add stackpointer (word 480),32)) s' =
             R_old`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`word_add stackpointer (word 456):int64`;
                  `word_add conn (word 2752):int64`; `840`; `24`; `32`;
                  `s':armstate`; `s0:armstate`] S2N_PCHK_COPY_AT) THEN
    ASM_REWRITE_TAC[S2N_PCHK_ADD_ASSOC; ARITH] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_PCHK_STATE_NUM w =
  let s = fst(dest_var(rand w)) in
  int_of_string(String.sub s 1 (String.length s - 1));;

let S2N_PCHK_AT f = W(fun (_,w) -> f (S2N_PCHK_STATE_NUM w));;

let S2N_PCHK_SV n = mk_var("s"^string_of_int n,`:armstate`);;

let S2N_PCHK_COLLECT_PREP_TAC =
  S2N_PCHK_AT (fun n ->
    let sv = S2N_PCHK_SV n in
    S2N_PCHK_SNAPSHOT_UPDATE_TAC sv THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(wc:int32 = rc)`) o
      check (fun th -> can (find_term ((=) `num_of_bytelist l`)) (concl th)))
    THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_alloc_snapshot(concl th) && rand(concl th) = sv)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(wc:int32 = rc)`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(val(word_sub (wc:int32) rc) <= val(word 0:int32))`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_0; LE; VAL_EQ_0; WORD_SUB_EQ_0] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]);;

let S2N_PCHK_PARSE_ENTRY_TAC =
  S2N_PCHK_AT (fun n ->
    let sv = S2N_PCHK_SV n in
    S2N_PCHK_PARSE_PREP_TAC THEN
    SUBGOAL_THEN (vsubst [sv,`s:armstate`]
     `read (memory :> bytelist(p,val(word_sub (wc:int32) rc))) s = l`)
    ASSUME_TAC THENL [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
    S2N_PCHK_IDS_AT_TAC sv THEN
    ABBREV_TAC (vsubst [sv,`s:armstate`]
     `g1 = read (memory :> bytes8 (word_add conn (word 2768))) s`));;

let S2N_PCHK_POST_PARSE_TAC hrr =
  let flg = if hrr then `word 0:byte` else `chflags:byte` in
  S2N_PCHK_AT (fun n ->
    let sv = S2N_PCHK_SV n in
    let inst = vsubst [sv,`s:armstate`] in
    FIRST_ASSUM(fun th ->
      let th' = MATCH_MP S2N_PCHK_DECODE_LENGTH th in
      ASSUME_TAC(CONJUNCT1 th') THEN
      ASSUME_TAC(MATCH_MP S2N_PCHK_SID_BOUND th)) THEN
    SUBGOAL_THEN `38 + LENGTH(hsid:byte list) <= val(word_sub (wc:int32) rc)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `LENGTH(l:byte list) = val(word_sub (wc:int32) rc)`)) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term ((=) `2 * LENGTH(hcs:int16 list)`)) (concl th))) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC (inst
     `Y = read (memory :> bytes(word_add conn (word 2752),840)) s`) THEN
    ABBREV_TAC (inst
     `Y1 = read (memory :> bytes(p,val(word_sub (wc:int32) rc))) s`) THEN
    ABBREV_TAC (inst
     `SIDB = read (memory :> bytes(word_add p (word 35),
                                   LENGTH(hsid:byte list))) s`) THEN
    SUBGOAL_THEN
     (vsubst [flg,`FLG:byte`]
     `!s'. read (memory :> bytes(word_add conn (word 2752),840)) s' = Y
           ==> s2n_client_hello_fields_gcc13_O2 (word_add conn (word 2752)) p
                (ClientHello hv hr hsid hcs hcm hext) s' /\
               read (memory :> bytes8(word_add conn (word 3586))) s' = FLG`)
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC S2N_PCHK_FIELDS_EQ THEN
        EXISTS_TAC sv THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`conn:int64`; `s':armstate`; sv] S2N_PCHK_BYTE3586) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s'. read (memory :> bytes(p,val(word_sub (wc:int32) rc))) s' = Y1
           ==> read (memory :> bytes(word_add p (word 2),32)) s' = 0 /\
               read (memory :> bytes(word_add p (word 35),
                                     LENGTH(hsid:byte list))) s' = SIDB /\
               read (memory :> bytelist(p,val(word_sub (wc:int32) rc))) s' =
               S2N_CHV2_ERASED l`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `2 + 32 <= val(word_sub (wc:int32) rc) /\
                    35 + LENGTH(hsid:byte list) <= val(word_sub wc rc)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `38 + LENGTH(hsid:byte list) <= val(word_sub (wc:int32) rc)` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN (inst
       `read (memory :> bytes(p,val(word_sub (wc:int32) rc))) s' =
        read (memory :> bytes(p,val(word_sub wc rc))) s`)
      ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_PCHK_COPY_AT
          (CONJ th (ASSUME `2 + 32 <= val(word_sub (wc:int32) rc)`))));
        FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_PCHK_COPY_AT
          (CONJ th (ASSUME `35 + LENGTH(hsid:byte list) <=
                            val(word_sub (wc:int32) rc)`))));
        FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_PCHK_BYTELIST_SAME
          (CONJ th (ASSUME (inst
            `read (memory :> bytelist(p,val(word_sub (wc:int32) rc))) s =
             S2N_CHV2_ERASED l`)))))] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_comb(concl th) &&
         (match strip_comb(concl th) with
            Const("s2n_client_hello_fields_gcc13_O2",_),[_;_;_;s] -> s = sv
          | _ -> false)
      then STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
             (REWRITE_RULE[s2n_client_hello_fields_gcc13_O2;
                           s2n_client_hello_blob_gcc13_O2;
                           S2N_PCHK_ADD_ASSOC] th))
      else NO_TAC) THEN
    SUBGOAL_THEN (inst
     `read (memory :> bytes8(word_add conn (word 3544))) s =
      word(LENGTH(hsid:byte list))`) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PCHK_BYTE_OF32 THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `LENGTH(hsid:byte list) <= 32` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(hsid:byte list) < 256` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(hsid:byte list) <= 32` THEN ARITH_TAC;
      ALL_TAC]);;

let S2N_PCHK_SID_MEMMOVE_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_PCHK_AND255
     (ASSUME `LENGTH(hsid:byte list) < 256`)]) THEN
  S2N_PCHK_SUBBLOCK_TAC `35` `LENGTH(hsid:byte list)` THEN
  S2N_PCHK_NZ_TAC `word_add conn (word 128):int64` THEN
  SUBGOAL_THEN `~(word_add p (word 35):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PCHK_NONZERO THEN EXISTS_TAC `LENGTH(hsid:byte list)` THEN
    ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  S2N_PCHK_AT (fun n ->
    W(fun (asl,w) ->
      let lth = snd(find (fun (_,th) ->
        concl th = `LENGTH(hsid:byte list) < 256`) asl) in
      S2N_PCHK_SIM_TAC
       (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PCHK_EXEC,
        S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       [MATCH_MP S2N_PCHK_VAL_SL lth]
       [`word_add conn (word 128):int64`; `word_add p (word 35):int64`;
        `word(LENGTH(hsid:byte list)):int64`; `SIDB:num`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] (n + 1)));;

let S2N_PCHK_SID_THS = S2N_PCHK_CMP_PC_THS @ [S2N_PCHK_ZX8_EQ0];;

let S2N_PCHK_PARSE_OK_TAC = S2N_PCHK_AT (fun n -> S2N_PCHK_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PCHK_EXEC, S2N_PCHK_PARSE_OK) []
   [`word_add conn (word 2752):int64`; `p:int64`; `word_sub (wc:int32) rc`;
    `l:byte list`; `hv:int16`; `hr:byte list`; `hsid:byte list`;
    `hcs:int16 list`; `hcm:byte list`; `hext:tls_exts option`;
    `hrest:byte list`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] (n + 1));;

let S2N_PCHK_PARSE_ERR_TAC = S2N_PCHK_AT (fun n -> S2N_PCHK_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PCHK_EXEC, S2N_PCHK_PARSE_ERR) []
   [`word_add conn (word 2752):int64`; `p:int64`; `word_sub (wc:int32) rc`;
    `l:byte list`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] (n + 1));;

let S2N_PCHK_CHOOSE_CH_TAC =
  FIRST_X_ASSUM(X_CHOOSE_THEN `hv:int16` (X_CHOOSE_THEN `hr:byte list`
     (X_CHOOSE_THEN `hsid:byte list` (X_CHOOSE_THEN `hcs:int16 list`
     (X_CHOOSE_THEN `hcm:byte list` (X_CHOOSE_THEN `hext:tls_exts option`
     (X_CHOOSE_THEN `hrest:byte list` ASSUME_TAC)))))) o
     MATCH_MP S2N_PCHK_SOME_CASES);;

let S2N_PCHK_IN_NN0 = prove
 (`!(ch:int64) (m:int64->byte).
     s2n_pch_in_gcc13_O2 ch (word 0) 0 m ==> s2n_pchk_nn_gcc13_O2 ch m`,
  let tac =
    DISCH_THEN(fun ath ->
      FIRST_X_ASSUM(fun th -> MP_TAC(MP th ath)) THEN ASSUME_TAC ath) THEN
    REWRITE_TAC[CONTAINED; LT] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_MESON_TAC[LT_NZ; VAL_EQ_0] in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_pch_in_gcc13_O2; s2n_pchk_nn_gcc13_O2;
              s2n_pch_blob_in_gcc13_O2; s2n_pchk_blob_nn_gcc13_O2] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [tac; tac; tac;
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN tac]);;

let S2N_PCHK_MP_ATOM_TAC v sv =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) ->
      match concl th with
        Comb(Const("!",_),Abs(Var(_,ty),_)) ->
          ty = `:armstate` && can (find_term ((=) v)) (concl th)
      | _ -> false) asl) in
    let th' = SPEC sv th in
    let ant = lhand(concl th') in
    let ath = snd(find (fun (_,th) -> concl th = ant) asl) in
    STRIP_ASSUME_TAC(MP th' ath));;

let S2N_PCHK_BLOCK_BOUND = prove
 (`!regions (l:(int64#num)list) q k.
     MEM (q,k) l /\ ALL (\b. EX (contained b) regions) l /\
     ALL (\(a,n). val a + n < 2 EXP 64) regions
     ==> val q + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    MP_TAC(ISPEC `q:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ARITH_TAC;
    MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC S2N_PCHK_REGION_BOUND THEN
    EXISTS_TAC `regions:(int64#num)list` THEN
    ASM_REWRITE_TAC[LT_NZ] THEN
    UNDISCH_TAC `ALL (\b. EX (contained b) regions) (l:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `(q:int64,k:num)`)
    THEN ASM_REWRITE_TAC[]]);;

let S2N_PCHK_CMP_PREP_TAC =
  S2N_PCHK_AT (fun n ->
    let sv = S2N_PCHK_SV n in
    let inst = vsubst [sv,`s:armstate`] in
    let mt = inst `read memory s` in
    let mtm = vsubst [mt,`M:int64->byte`] in
    S2N_PCHK_SNAPSHOT_UPDATE_TAC sv THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_alloc_snapshot(concl th) && rand(concl th) = sv)) THEN
    S2N_PCHK_MP_ATOM_TAC `CD:num` sv THEN
    S2N_PCHK_MP_ATOM_TAC `R_old:num` sv THEN
    S2N_PCHK_MP_ATOM_TAC `Y:num` sv THEN
    W(fun (asl,w) ->
      let vth = snd(find (fun (_,th) -> match concl th with
          Comb(Const("!",_),Abs(Var(_,ty),_)) ->
            ty = `:int64->byte` && can (find_term ((=) `X_old:num`)) (concl th)
        | _ -> false) asl) in
      MP_TAC(SPEC mt vth) THEN ANTS_TAC THENL
       [REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
        STRIP_TAC]) THEN
    MP_TAC(SPECL [`word_add conn (word 2752):int64`; `p:int64`; `l:byte list`;
                  `hv:int16`; `hr:byte list`; `hsid:byte list`;
                  `hcs:int16 list`; `hcm:byte list`; `hext:tls_exts option`;
                  `hrest:byte list`; sv] S2N_PCHK_FIELDS_IN) THEN
    MP_TAC(ISPEC `word_sub (wc:int32) rc` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if concl th =
        `LENGTH(l:byte list) = val(word_sub (wc:int32) rc)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    DISCH_TAC THEN
    ABBREV_TAC (mtm
     `VIEW1 = s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) M`) THEN
    SUBGOAL_THEN
     `!m. read (bytes(word_add conn (word 2752),840)) m = Y /\
          read (bytes(p,val(word_sub (wc:int32) rc))) m = Y1
          ==> s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) m = VIEW1 /\
              s2n_pch_in_gcc13_O2 (word_add conn (word 2752)) p
               (val(word_sub wc rc)) m`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`word_add conn (word 2752):int64`;
                    `word_add conn (word 2752):int64`; `p:int64`;
                    `val(word_sub (wc:int32) rc)`; mt; `m:int64->byte`]
                   S2N_PCHK_VIEW_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]; ALL_TAC]
      THEN
      DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[GSYM th])
                                 ASSUME_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mtm
     `s2n_pchk_nn_gcc13_O2 (word_add conn (word 2752)) M`) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PCHK_IN_NN THEN
      MAP_EVERY EXISTS_TAC [`p:int64`; `val(word_sub (wc:int32) rc)`] THEN
      ASM_SIMP_TAC[LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN (mtm
     `s2n_pchk_nn_gcc13_O2 (word_add stackpointer (word 456)) M`)
    ASSUME_TAC THENL
     [ASM_CASES_TAC `cdata:int64 = word 0` THENL
      [MATCH_MP_TAC S2N_PCHK_IN_NN0 THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `cdata:int64 = word 0`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th ->
         try fst(dest_const(fst(strip_comb(concl th)))) =
             "s2n_pch_in_gcc13_O2" &&
             rand(rator(rator(concl th))) = `cdata:int64`
         with Failure _ -> false)) THEN
       ASM_REWRITE_TAC[VAL_WORD_0];
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `~(cdata:int64 = word 0)`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       MATCH_MP_TAC S2N_PCHK_IN_NN THEN
       MAP_EVERY EXISTS_TAC [`cdata:int64`; `val(csize:int32)`] THEN
       ASM_REWRITE_TAC[] THEN
       MP_TAC(SPECL [`regions:(int64#num)list`;
                     `(live:H->(int64#num)list) h`; `cdata:int64`;
                     `val(calloc:int32)`] S2N_PCHK_BLOCK_BOUND) THEN
       ASM_REWRITE_TAC[] THEN
       UNDISCH_TAC `val(csize:int32) <= val(calloc:int32)` THEN ARITH_TAC];
      ALL_TAC]);;

let S2N_PCHK_CMP_HYPS_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ALIGNED_WORD_TAC THEN NO_TAC;
         REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
         REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
         NO_TAC;
         REWRITE_TAC[S2N_PCHK_READN] THEN
         REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
         NO_TAC;
         PRINT_GOAL_TAC THEN FAIL_TAC "S2N_PCHK_CMP_HYPS_TAC"];;

let S2N_PCHK_OKT =
  `s2n_pch_retry_ok_gcc13_O2 (bit 0 (u:byte) \/ bit 0 (v:byte))
    ((lv0:byte),(r0:byte list),(sid0:int32#byte list),
     (cs0:int32#byte list),(cm0:int32#byte list),
     (e0:num->(int32#byte list)#int16))
    (VIEW1:byte#byte list#(int32#byte list)#(int32#byte list)#
           (int32#byte list)#(num->(int32#byte list)#int16))`;;

let S2N_PCHK_CMP_CALL_TAC =
  S2N_PCHK_AT (fun n ->
    let sv = S2N_PCHK_SV n in
    let mt = vsubst [sv,`s:armstate`] `read memory s` in
    let okt = S2N_PCHK_OKT in
    MP_TAC(SPECL [`pc:num`; `word_add stackpointer (word 352):int64`;
                  `conn:int64`; mt; `u:byte`; `v:byte`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
                 S2N_PCHK_COMPARE) THEN
    REWRITE_TAC[S2N_PCHK_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ANTS_TAC THENL [S2N_PCHK_CMP_HYPS_TAC; ALL_TAC] THEN
    W(fun (asl,w) ->
      let isview a th =
        is_eq(concl th) &&
        (match lhs(concl th) with
           Comb(Comb(Const("s2n_pch_view_gcc13_O2",_),a'),m) ->
             a' = a && m = mt
         | _ -> false) in
      let v0 = snd(find (fun (_,th) ->
                 isview `word_add stackpointer (word 456):int64` th) asl)
      and v1 = snd(find (fun (_,th) ->
                 isview `word_add conn (word 2752):int64` th) asl) in
      REWRITE_TAC[v0; v1]) THEN
    ASM_CASES_TAC okt THEN
    FIRST_ASSUM(fun cth ->
      REWRITE_TAC[cth; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]) THEN
    DISCH_THEN(fun th ->
      S2N_PCHK_BIGSTEP_TAC th ("s"^string_of_int(n+1)) ALL_TAC));;

let S2N_PCHK_ALL_FILTER = prove
 (`!P Q (l:A list). ALL P l ==> ALL P (FILTER Q l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_FILTER] THEN MATCH_MP_TAC MONO_ALL THEN
  SIMP_TAC[]);;

let S2N_PCHK_LIVE_FREE2 = prove
 (`!regions align heap_repr live alloc free (h:H) h1 s p n cdata calloc.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h1 s /\ live h1 = CONS (p,n) (live h) /\
     MEM (cdata,calloc) (live h) /\ ALL (\(q,m). ~(q = p)) (live h)
     ==> live (free h1 cdata) =
         CONS (p,n) (FILTER (\(q,m). ~(q = cdata)) (live h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h1:H`;
                `s:armstate`; `cdata:int64`] S2N_PCHK_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MEM] THEN DISJ2_TAC THEN EXISTS_TAC `calloc:num` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[FILTER] THEN
  SUBGOAL_THEN `~(p:int64 = cdata)` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `ALL (\(q,m). ~(q = p:int64)) ((live:H->(int64#num)list) h)` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(cdata:int64,calloc:num)`) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_PCHK_AFTER_FREE_TAC sv =
  W(fun (asl,w) ->
    let pat = `ALL (\(q,m). ~(q = p:int64))
                   ((live:H->(int64#num)list) h)` in
    let nth = snd(find (fun (_,th) -> aconv (concl th) pat) asl) in
    FIRST_X_ASSUM(fun th -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,bod)),l)
          when vfree_in sv bod && vfree_in `Y1:num` bod ->
          let nth' =
            if l = rand pat then nth
            else MP (ISPECL [lhand(concl nth); rand(rator l); rand pat]
                       S2N_PCHK_ALL_FILTER) nth in
          let ith = MATCH_MP S2N_PCHK_ALL_CONT2 nth' in
          ASSUME_TAC(EQ_MP (PART_MATCH lhs ith (concl th)) th)
      | _ -> NO_TAC)) THEN
  S2N_PCHK_SNAPSHOT_TAC sv;;

let S2N_PCHK_FREE2_PREP_TAC =
  S2N_PCHK_AT (fun n ->
    let sv = S2N_PCHK_SV n in
    let inst = vsubst [sv,`s:armstate`] in
    S2N_PCHK_SNAPSHOT_UPDATE_TAC sv THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_alloc_snapshot(concl th) && rand(concl th) = sv)) THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `h1:H`;
                  sv; `p:int64`; `val(word_sub (wc:int32) rc)`;
                  `cdata:int64`; `val(calloc:int32)`] S2N_PCHK_LIVE_FREE2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`\b:int64#num. EX (contained b) (regions:(int64#num)list)`;
                   `\(q:int64,m:num). ~(q = cdata)`;
                   `(live:H->(int64#num)list) h`] S2N_PCHK_ALL_FILTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `MEM (cdata,val(calloc:int32)) ((live:H->(int64#num)list) h1)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
    SUBGOAL_THEN (inst
     `ALL (\b. read (memory :> bytes b) s =
               (if b = (p,val(word_sub (wc:int32) rc)) then Y1 else cont b))
          (FILTER (\(q,m). ~(q = cdata)) ((live:H->(int64#num)list) h))`)
    ASSUME_TAC THENL
      [MP_TAC(ISPECL [`\(q:int64,m:num). ~(q = p)`;
                      `\(q:int64,m:num). ~(q = cdata)`;
                     `(live:H->(int64#num)list) h`] S2N_PCHK_ALL_FILTER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[S2N_PCHK_ALL_CONT2] THEN
      MATCH_MP_TAC S2N_PCHK_ALL_FILTER THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

let S2N_PCHK_VIEW1_AT_TAC sv =
  let mt = vsubst [sv,`s:armstate`] `read memory s` in
  W(fun (asl,w) ->
    let vth = snd(find (fun (_,th) -> match concl th with
        Comb(Const("!",_),Abs(Var(_,ty),_)) ->
          ty = `:int64->byte` &&
          can (find_term (fun t -> match t with
                 Var("VIEW1",_) -> true | _ -> false)) (concl th)
      | _ -> false) asl) in
    MP_TAC(SPEC mt vth) THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
      STRIP_TAC]);;

let S2N_PCHK_OK_FINAL_TAC sv =
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  S2N_PCHK_CONNBYTES_TAC sv THEN
  S2N_PCHK_MP_ATOM_TAC `SIDB:num` sv THEN
  S2N_PCHK_MP_ATOM_TAC `Y:num` sv THEN
  MP_TAC(SPECL [`word_add conn (word 2752):int64`; `p:int64`; `l:byte list`;
                `hv:int16`; `hr:byte list`; `hsid:byte list`;
                `hcs:int16 list`; `hcm:byte list`; `hext:tls_exts option`;
                `hrest:byte list`; sv] S2N_PCHK_FIELDS_IN) THEN
  MP_TAC(ISPEC `word_sub (wc:int32) rc` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRY(S2N_PCHK_VIEW1_AT_TAC sv) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[s2n_pch_conn_gcc13_O2; s2n_pch_version_gcc13_O2;
                  READ_MEMORY_BYTES_TRIVIAL];;

let S2N_PCHK_END_OK_TAC =
  S2N_PCHK_AT (fun n ->
    let sv = S2N_PCHK_SV n in
    S2N_PCHK_FINAL_STATE_TAC sv THEN ASM_REWRITE_TAC[] THEN
    S2N_PCHK_OK_FINAL_TAC sv);;

let S2N_PCHK_ERR_FREE_TAC hrr hh =
  let free_args d s a hh' =
    S2N_PCHK_FREE_ARGS d s a `cg:byte` hh hh' `cont:int64#num->num` in
  if not hrr then
    S2N_PCHK_AT (fun n ->
      S2N_PCHK_COPYFACTS_TAC (n + 1) THEN
      S2N_PCHK_FREE_TAC (free_args `word 0:int64` `word 0:int32`
                          `word 0:int32` hh) (n + 1))
  else
    ASM_CASES_TAC `cdata:int64 = word 0` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `cdata:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      S2N_PCHK_AT (fun n ->
        S2N_PCHK_COPYFACTS_TAC (n + 1) THEN
        S2N_PCHK_FREE_TAC (free_args `cdata:int64` `csize:int32`
                            `calloc:int32` hh) (n + 1));
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(cdata:int64 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      S2N_PCHK_AT (fun n ->
        let sv = S2N_PCHK_SV n in
        let inst = vsubst [sv,`s:armstate`] in
        S2N_PCHK_SNAPSHOT_UPDATE_TAC sv THEN
        FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
          is_alloc_snapshot(concl th) && rand(concl th) = sv)) THEN
        SUBGOAL_THEN (vsubst [hh,`hh:H`]
          `MEM (cdata,val(calloc:int32)) ((live:H->(int64#num)list) hh)`)
        ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                      `heap_repr:H->armstate->bool`;
                      `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                      `free:H->int64->H`; hh; sv; `cdata:int64`]
                     S2N_PCHK_LIVE_FREE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN TRY DISJ2_TAC THEN
          EXISTS_TAC `val(calloc:int32)` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL
         [`\b:int64#num. EX (contained b) (regions:(int64#num)list)`;
          `\(q:int64,n:num). ~(q = cdata)`;
          `(live:H->(int64#num)list) h`] S2N_PCHK_ALL_FILTER) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        MP_TAC(ISPECL
         [inst `\b:int64#num. read (memory :> bytes b) s =
                              (cont:int64#num->num) b`;
          `\(q:int64,n:num). ~(q = cdata)`;
          `(live:H->(int64#num)list) h`] S2N_PCHK_ALL_FILTER) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        S2N_PCHK_COPYFACTS_TAC (n + 1) THEN
        S2N_PCHK_FREE_TAC (free_args `cdata:int64` `csize:int32`
          `calloc:int32` (vsubst [hh,`hh:H`] `(free:H->int64->H) hh cdata`))
          (n + 1))];;

let S2N_PCHK_OK_FREE_TAC hrr abbrev =
  let abbrev_tac =
    if abbrev then
      S2N_PCHK_AT (fun n -> ABBREV_TAC (vsubst [S2N_PCHK_SV n,`s:armstate`]
        `Y1 = read (memory :> bytes(p,val(word_sub (wc:int32) rc))) s`))
    else ALL_TAC in
  (if not hrr then
     S2N_PCHK_AT (fun n ->
       S2N_PCHK_CONT2_TAC (S2N_PCHK_SV n) abbrev THEN
       S2N_PCHK_COPYFACTS_TAC (n + 1) THEN
       S2N_PCHK_FREE_TAC (S2N_PCHK_FREE_ARGS `word 0:int64` `word 0:int32`
         `word 0:int32` `cg:byte` `h1:H` `h1:H` S2N_PCHK_CONT2) (n + 1))
   else
     ASM_CASES_TAC `cdata:int64 = word 0` THENL
      [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `cdata:int64 = word 0`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       S2N_PCHK_AT (fun n ->
         S2N_PCHK_CONT2_TAC (S2N_PCHK_SV n) abbrev THEN
         S2N_PCHK_COPYFACTS_TAC (n + 1) THEN
         S2N_PCHK_FREE_TAC (S2N_PCHK_FREE_ARGS `cdata:int64` `csize:int32`
           `calloc:int32` `cg:byte` `h1:H` `h1:H` S2N_PCHK_CONT2) (n + 1));
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `~(cdata:int64 = word 0)`)) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       abbrev_tac THEN S2N_PCHK_FREE2_PREP_TAC THEN
       S2N_PCHK_AT (fun n ->
         S2N_PCHK_COPYFACTS_TAC (n + 1) THEN
         S2N_PCHK_FREE_TAC (S2N_PCHK_FREE_ARGS `cdata:int64` `csize:int32`
           `calloc:int32` `cg:byte` `h1:H` `(free:H->int64->H) h1 cdata`
           S2N_PCHK_CONT2) (n + 1))]) THEN
  S2N_PCHK_AT (fun n -> S2N_PCHK_AFTER_FREE_TAC (S2N_PCHK_SV n));;

let S2N_PCHK_END_TAC =
  S2N_PCHK_MAIN_DRIVE [] [] THEN
  S2N_PCHK_AT (fun n -> S2N_PCHK_FINAL_STATE_TAC (S2N_PCHK_SV n)) THEN
  ASM_REWRITE_TAC[];;

let S2N_PCHK_OK_END_TAC =
  S2N_PCHK_MAIN_DRIVE [] [] THEN S2N_PCHK_END_OK_TAC;;

let S2N_PCHK_HRR_SUBS =
  [layout "s2n_is_hello_retry_handshake", S2N_PCHK_HRR_TAC];;

let S2N_PCHK_AFTER_PREFIX_TAC hrr =
  let cgarg = if hrr then `word 0:byte` else `cg:byte` in
  let collect x w =
    S2N_PCHK_AT (fun n -> S2N_PCHK_COLLECT_TAC
      (S2N_PCHK_COLLECT_ARGS `word 0:int64` `word 0:int32` `word 0:int32`
                            cgarg `0` x w) (n + 1)) in
  let sid_tac =
    ASM_CASES_TAC `LENGTH(hsid:byte list) = 0` THENL
     [SUBGOAL_THEN `SIDB = 0` ASSUME_TAC THENL
       [EXPAND_TAC "SIDB" THEN
        REWRITE_TAC[ASSUME `LENGTH(hsid:byte list) = 0`;
                    READ_MEMORY_BYTES_TRIVIAL];
        ALL_TAC] THEN
      S2N_PCHK_MAIN_DRIVE [] [layout "s2n_is_hello_retry_handshake"] THEN
      TRY(S2N_PCHK_PC_TAC S2N_PCHK_SID_THS) THEN
      S2N_PCHK_MAIN_DRIVE [] [layout "s2n_is_hello_retry_handshake"];
      S2N_PCHK_MAIN_DRIVE [] [layout "s2n_ensure_memmove_trace"] THEN
      TRY(S2N_PCHK_PC_TAC S2N_PCHK_SID_THS) THEN
      S2N_PCHK_MAIN_DRIVE [] [layout "s2n_ensure_memmove_trace"] THEN
      S2N_PCHK_SID_MEMMOVE_TAC] in
  let tail_tac =
    if not hrr then
      S2N_PCHK_MAIN_DRIVE S2N_PCHK_HRR_SUBS [layout "s2n_free"] THEN
      S2N_PCHK_OK_FREE_TAC false false THEN S2N_PCHK_OK_END_TAC
    else
      S2N_PCHK_MAIN_DRIVE S2N_PCHK_HRR_SUBS [0x52490] THEN
      S2N_PCHK_CMP_PREP_TAC THEN S2N_PCHK_CMP_CALL_TAC THEN
      S2N_PCHK_MAIN_DRIVE [] [layout "s2n_free"] THEN
      S2N_PCHK_OK_FREE_TAC true false THEN S2N_PCHK_OK_END_TAC in
  ASM_CASES_TAC `wc:int32 = rc` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `wc:int32 = rc`)) THEN
    S2N_PCHK_AT (fun n ->
      SUBGOAL_THEN (vsubst [S2N_PCHK_SV n,`s:armstate`]
        `read (memory :> bytes(word_add bdata (word(val(rc:int32))),
                               val(word_sub (rc:int32) rc))) s = 0`)
      ASSUME_TAC THENL
       [REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL];
        ALL_TAC]) THEN
    collect `0` `rc:int32` THEN
    S2N_PCHK_MAIN_DRIVE [] [layout "s2n_free"] THEN
    S2N_PCHK_ERR_FREE_TAC hrr `h:H` THEN S2N_PCHK_END_TAC;
    S2N_PCHK_COLLECT_PREP_TAC THEN
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [collect `num_of_bytelist l` `wc:int32` THEN
      S2N_PCHK_MAIN_DRIVE [] [layout "s2n_free"] THEN
      S2N_PCHK_ERR_FREE_TAC hrr `h1:H` THEN S2N_PCHK_END_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(p:int64 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      collect `num_of_bytelist l` `wc:int32` THEN
      S2N_PCHK_MAIN_DRIVE [] [layout "s2n_client_hello_parse_raw"] THEN
      S2N_PCHK_PARSE_ENTRY_TAC THEN
      ASM_CASES_TAC `s2n_get_client_hello_gcc13_O2 l = NONE` THENL
       [S2N_PCHK_PARSE_ERR_TAC THEN
        S2N_PCHK_MAIN_DRIVE [] [layout "s2n_free"] THEN
        S2N_PCHK_OK_FREE_TAC hrr true THEN S2N_PCHK_END_TAC;
        S2N_PCHK_CHOOSE_CH_TAC THEN S2N_PCHK_PARSE_OK_TAC THEN
        S2N_PCHK_POST_PARSE_TAC hrr THEN sid_tac THEN tail_tac]]];;

let S2N_PCHK_NULL_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
  S2N_PCHK_PREP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ALLOC_INIT_TAC `s0:armstate` THEN
  S2N_PCHK_MAIN_RUN [] [] THEN
  S2N_PCHK_AT (fun n -> S2N_PCHK_FINAL_STATE_TAC (S2N_PCHK_SV n)) THEN
  ASM_REWRITE_TAC[];;

let S2N_PCHK_CONN_TAC =
  REWRITE_TAC[ASSUME `~(conn:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP S2N_PCHK_HRR_ALT th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_PCHK_HRR_ALT
    (ASSUME `~(mode:int32 = word 1)`)]);;

let S2N_PCHK_SSLV2_TAC =
  ASM_REWRITE_TAC[] THEN
  S2N_PCHK_PREP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ALLOC_INIT_TAC `s0:armstate` THEN
  S2N_PCHK_MAIN_RUN S2N_PCHK_HRR_SUBS [] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_PCHK_PC_TAC[] THEN
  S2N_PCHK_MAIN_RUN S2N_PCHK_HRR_SUBS [] THEN
  S2N_PCHK_PC_TAC S2N_PCHK_CMP_PC_THS THEN
  S2N_PCHK_MAIN_DRIVE S2N_PCHK_HRR_SUBS [] THEN
  S2N_PCHK_AT (fun n -> S2N_PCHK_FINAL_STATE_TAC (S2N_PCHK_SV n)) THEN
  ASM_REWRITE_TAC[];;

let S2N_PCHK_NOHRR_PREFIX_TAC =
  S2N_PCHK_NOHRR_SETUP_TAC THEN
  S2N_PCHK_SLOTS_TAC THEN S2N_PCHK_SLOTS_ALL_TAC THEN
  S2N_PCHK_PREP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PCHK_S0_TAC THEN S2N_PCHK_IDS_TAC THEN
  S2N_PCHK_MAIN_DRIVE S2N_PCHK_PREFIX_SUBS
   [layout "s2n_collect_client_hello"];;

let S2N_PCHK_NOHRR_MAIN_TAC =
  S2N_PCHK_NOHRR_PREFIX_TAC THEN S2N_PCHK_AFTER_PREFIX_TAC false;;

let S2N_PCHK_HRR_PREFIX_TAC =
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[ASSUME S2N_PCHK_HRRC] o
    check (fun th -> is_imp(concl th) &&
                     lhand(concl th) = `~(cdata:int64 = word 0)`)) THEN
  S2N_PCHK_SLOTS_TAC THEN S2N_PCHK_SLOTS_ALL_TAC THEN
  S2N_PCHK_PREP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PCHK_S0_TAC THEN S2N_PCHK_IDS_TAC THEN S2N_PCHK_HRR_S0_TAC THEN
  S2N_PCHK_MAIN_DRIVE S2N_PCHK_HRR_PREFIX_SUBS
   [layout "s2n_collect_client_hello"];;

let S2N_PCHK_HRR_MAIN_TAC =
  S2N_PCHK_HRR_PREFIX_TAC THEN S2N_PCHK_AFTER_PREFIX_TAC true;;

let S2N_PCHK_MAIN_TAC =
  S2N_PCHK_INTRO_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [S2N_PCHK_NULL_TAC;
    S2N_PCHK_CONN_TAC THEN
    ASM_CASES_TAC S2N_PCHK_HRRC THENL
     [ASM_CASES_TAC `bit 5 (chflags:byte)` THENL
       [S2N_PCHK_SSLV2_TAC; S2N_PCHK_HRR_MAIN_TAC];
      S2N_PCHK_NOHRR_MAIN_TAC]];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_PCHK_MAIN_TAC);;
