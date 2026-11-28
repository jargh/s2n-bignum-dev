(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_get_key_exchange_group_spec.ml:    *)
(* the bytes of the string "NONE" from the loaded image                      *)
(* (S2N_KEG_NONE_STRING, through the chunk of read-only data that holds it), *)
(* two corollaries of the contract of strcmp for a comparison with that      *)
(* string, and the paths, split before the calls on the pointers that the    *)
(* callees read and on their results, with S2N_RUN_TAC (which also does the  *)
(* call of strcmp through its PLT stub).                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_key_exchange_group_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_get_key_exchange_group"; "plt_tls_get_addr";
    "plt_strcmp"];;

(* ------------------------------------------------------------------------- *)
(* The 5 bytes of "NONE" in the image: the chunk gap_98e60 of the read-only  *)
(* data that holds them is loaded, and its bytes from the offset of the      *)
(* string are computed by S2N_KEG_SUB_LIST_CONV, which drops 64 bytes of the *)
(* explicit list at a time (S2N_KEG_DROP_BLOCK).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_KEG_SUB_LIST_APPEND = prove
 (`!(l:A list) t m n.
     SUB_LIST(m + LENGTH l,n) (APPEND l t) = SUB_LIST(m,n) t`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_KEG_DROP_BLOCK =
  let xs = map (fun i -> mk_var("x"^string_of_int i,`:byte`)) (0--63) in
  let th = ISPECL [mk_list(xs,`:byte`); `t:byte list`; `m:num`; `n:num`]
             S2N_KEG_SUB_LIST_APPEND in
  CONV_RULE(DEPTH_CONV NUM_SUC_CONV) (REWRITE_RULE[LENGTH; APPEND] th);;

let S2N_KEG_SUB_LIST_CONV =
  let c1,c3,c4 = match CONJUNCTS SUB_LIST_CLAUSES with
      [a;_;c;d] -> a,c,d | _ -> failwith "S2N_KEG_SUB_LIST_CONV" in
  let plus = `(+):num->num->num` and n64 = `64` in
  let block_conv tm =
    let k = dest_small_numeral(lhand(rand(rator tm))) in
    let eq = SYM(NUM_ADD_CONV(mk_binop plus (mk_small_numeral(k - 64)) n64)) in
    (LAND_CONV(LAND_CONV(K eq)) THENC REWR_CONV S2N_KEG_DROP_BLOCK) tm in
  let drop_conv = LAND_CONV(LAND_CONV num_CONV) THENC REWR_CONV c3 in
  let rec take_conv tm =
    let n = rand(rand(rator tm)) in
    if n = `0` then REWR_CONV c1 tm
    else (LAND_CONV(RAND_CONV num_CONV) THENC REWR_CONV c4 THENC
          RAND_CONV take_conv) tm in
  fun tm ->
    let th = ref (REFL tm) in
    let k () = dest_small_numeral(lhand(rand(rator(rhs(concl !th))))) in
    while k() >= 64 do th := TRANS !th (block_conv (rhs(concl !th))) done;
    while k() > 0 do th := TRANS !th (drop_conv (rhs(concl !th))) done;
    TRANS !th (take_conv (rhs(concl !th)));;

let S2N_KEG_NONE_STRING =
  let chunk = "gap_98e60" in
  let def = s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk in
  let img = s2n_image_get S2N_TLS_GCC13_O2_IMAGE in
  let base = img.s2n_chunks.(Hashtbl.find img.s2n_index chunk).c_lo in
  let off = layout "rodata_string_NONE" - base in
  let subth =
    (RAND_CONV(REWR_CONV def) THENC S2N_KEG_SUB_LIST_CONV)
    (mk_comb(mk_comb(`SUB_LIST:num#num->byte list->byte list`,
                     mk_pair(mk_small_numeral off,`5`)),
             lhs(concl def))) in
  prove
   (`!s pc. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc
            ==> read (memory :> bytelist(word(pc + rodata_string_NONE),5)) s =
                [word 78; word 79; word 78; word 69; word 0]`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (S2N_TLS_GCC13_O2_DATA_RULE chunk)) THEN
    DISCH_THEN(MP_TAC o SPECL [mk_small_numeral off; `5`] o
               MATCH_MP BYTES_LOADED_SUB_LIST) THEN
    REWRITE_TAC[subth; bytes_loaded; LENGTH] THEN
    CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The contract of strcmp for a string x compared with "NONE" at q, and for  *)
(* "NONE" compared with itself, with the result as a ghost r of X0 (whose    *)
(* low half is the int result).                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_KEG_STRCMP = prove
 (`!f ea el ev.
     s2n_connection_get_key_exchange_group_strcmp_contract f ea el ev
     ==> !p q x returnaddress.
           ~MEM (word 0) x
           ==> ensures arm
                (\s. read PC s = f /\
                     read X30 s = returnaddress /\
                     C_ARGUMENTS [p; q] s /\
                     read (memory :> bytes(ea,el)) s = ev /\
                     read (memory :> bytelist(p,LENGTH x + 1)) s =
                     APPEND x [word 0] /\
                     read (memory :> bytelist(q,5)) s =
                     [word 78; word 79; word 78; word 69; word 0])
                (\s. read PC s = returnaddress /\
                     ?r. read X0 s = r /\
                         (val(word_zx r:int32) = 0 <=>
                          x = s2n_keg_none_gcc13_O2))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X30])`,
  REWRITE_TAC[s2n_connection_get_key_exchange_group_strcmp_contract] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`p:int64`; `q:int64`; `x:byte list`; `s2n_keg_none_gcc13_O2`;
    `returnaddress:int64`]) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [s2n_keg_none_gcc13_O2] THEN
  REWRITE_TAC[MEM; LENGTH; APPEND] THEN
  CONV_TAC(DEPTH_CONV(NUM_SUC_CONV ORELSEC NUM_ADD_CONV ORELSEC
                      WORD_NUM_RED_CONV)) THEN
  REWRITE_TAC[GSYM s2n_keg_none_gcc13_O2] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:armstate` THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  MESON_TAC[VAL_EQ_0]);;

let S2N_KEG_STRCMP_SELF = prove
 (`!f ea el ev.
     s2n_connection_get_key_exchange_group_strcmp_contract f ea el ev
     ==> !q returnaddress.
           ensures arm
            (\s. read PC s = f /\
                 read X30 s = returnaddress /\
                 C_ARGUMENTS [q; q] s /\
                 read (memory :> bytes(ea,el)) s = ev /\
                 read (memory :> bytelist(q,5)) s =
                 [word 78; word 79; word 78; word 69; word 0])
            (\s. read PC s = returnaddress /\
                 ?r. read X0 s = r /\ val(word_zx r:int32) = 0)
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X30])`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_KEG_STRCMP) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:int64`; `q:int64`; `s2n_keg_none_gcc13_O2`;
    `returnaddress:int64`]) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [s2n_keg_none_gcc13_O2] THEN
  REWRITE_TAC[MEM; LENGTH; APPEND] THEN
  CONV_TAC(DEPTH_CONV(NUM_SUC_CONV ORELSEC NUM_ADD_CONV ORELSEC
                      WORD_NUM_RED_CONV)) THEN
  REWRITE_TAC[GSYM s2n_keg_none_gcc13_O2; CONJ_ACI] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The facts ~(val p = 0) for the pointers that are not NULL, and the case   *)
(* split on the condition s2n_gc_named_gcc13_O2 of the curve as it occurs in *)
(* the goal (after the substitutions of earlier splits).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KEG_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_KEG_NONE_NZ = prove
 (`!pc. pc + libs2n_size <= 2 EXP 64
        ==> ~(val(word(pc + rodata_string_NONE):int64) = 0)`,
  GEN_TAC THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
   `(pc + rodata_string_NONE) MOD 18446744073709551616 =
    pc + rodata_string_NONE`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_KEG_NAMED_SPLIT_TAC =
  W(fun (asl,w) ->
    let t = find_term (fun t ->
      match strip_comb t with
        Const("s2n_gc_named_gcc13_O2",_),[_;_;_;_;_;_;_] -> true
      | _ -> false) w in
    ASM_CASES_TAC t THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and pq = sim S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and kgn =
    sim S2N_CONNECTION_GET_KEM_GROUP_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gc = sim S2N_CONNECTION_GET_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  (* The call of strcmp through its PLT stub, with the string x of the name  *)
  (* (Some x) or with the name "NONE" (None)                                 *)
  let strcmp_call xo k =
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
    (match xo with
       Some x -> S2N_CALL_TAC "strcmp" ex
                  [`read X0 s`; `read X1 s`; x; `read X30 s`] (k + 4)
     | None -> S2N_CALL_TAC "strcmp_self" ex
                  [`read X1 s`; `read X30 s`] (k + 4)) in
  let run xo = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_tls13_pq_hybrid_supported",
    (fun k -> pq [`conn:int64`; `kg:int64`; `pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_kem_group_name",
    (fun k -> kgn [`conn:int64`; `v:byte`; `kg:int64`; `kgname:int64`;
                   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_connection_get_curve",
    (fun k -> gc [`conn:int64`; `sec:int64`; `cs:int64`; `kex:int64`;
                  `h0:int64`; `h1:int64`; `curve:int64`; `cname:int64`;
                  `v:byte`; `htype:int32`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
    layout "plt_strcmp", strcmp_call xo]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let path xo =
    STRIP_TAC THEN S2N_KEG_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`s0:armstate`; `pc:num`] S2N_KEG_NONE_STRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    S2N_PCREL_MEMORY_TAC THEN run xo THEN
    TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN run xo) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  (* The impossible case of a NULL curve with s2n_gc_named_gcc13_O2         *)
  let nonamed =
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      match strip_comb(concl th) with
        Const("s2n_gc_named_gcc13_O2",_),_ -> true
      | _ -> false)) THEN
    REWRITE_TAC[s2n_gc_named_gcc13_O2] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `group_name:int64`; `kg:int64`;
    `kgname:int64`; `kgs:byte list`; `v:byte`; `sec:int64`; `cs:int64`;
    `kex:int64`; `h0:int64`; `h1:int64`; `curve:int64`; `cname:int64`;
    `cns:byte list`; `htype:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `stf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_keg_name_gcc13_O2; s2n_keg_ok_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let scc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC(MATCH_MP S2N_KEG_NONE_NZ size) THEN
    LABEL_TAC "strcmp" (MATCH_MP S2N_KEG_STRCMP scc) THEN
    LABEL_TAC "strcmp_self" (MATCH_MP S2N_KEG_STRCMP_SELF scc) THEN
    MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path None; ALL_TAC] THEN
  split `group_name:int64 = word 0` THENL [path None; ALL_TAC] THEN
  split `kg:int64 = word 0` THENL
   [(* No KEM group: the name of the curve *)
    split `sec:int64 = word 0` THENL
     [split `curve:int64 = word 0` THEN path None; ALL_TAC] THEN
    split `cs:int64 = word 0` THENL
     [split `curve:int64 = word 0` THEN path None; ALL_TAC] THEN
    split `kex:int64 = word 0` THEN
    (split `curve:int64 = word 0` THENL
      [S2N_KEG_NAMED_SPLIT_TAC THENL [nonamed; path None];
       S2N_KEG_NAMED_SPLIT_TAC THENL
        [split `cname:int64 = word 0` THENL
          [path None;
           split `cns = s2n_keg_none_gcc13_O2` THEN
           path (Some `cns:byte list`)];
         path None]]);
    (* A KEM group: its name for a version above TLS 1.2 *)
    split `33 < val(v:byte)` THENL
     [split `kgname:int64 = word 0` THENL
       [path None;
        split `kgs = s2n_keg_none_gcc13_O2` THEN
        path (Some `kgs:byte list`)];
      path None]]);;
