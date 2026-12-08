(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_key_update_send_clear_spec.ml: the path from  *)
(* the entry to the return of s2n_key_update_send when the flag is clear     *)
(* and the sequence number is below the limit: the frame of 128 bytes is     *)
(* stored, the three tests of the connection (not NULL, the secure pointer   *)
(* not NULL, a version above 33) fall through, and the calls of              *)
(* s2n_connection_get_sequence_number, s2n_check_record_limit and            *)
(* s2n_atomic_flag_test are simulated with the theorems of their spec files  *)
(* (the first two with the arguments of their instances simplified: the      *)
(* mode is 0 and the blob has 8 bytes), before the registers are restored    *)
(* and the function returns the result of the first call. The facts about    *)
(* the fields of the cipher suite and of the record algorithm, which lie in  *)
(* the data of the image, come from their containment in it.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_update_send_clear_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_key_update_send"];;

let S2N_KUSG_EXEC = S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: an address with a nonempty region apart from the address 0 is not *)
(* 0, a field of an object is contained in it, and the value of 8 as a       *)
(* 32-bit number.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KUSG_NONZERO = prove
 (`!(x:int64) n. 0 < n /\ nonoverlapping (x,n) (word 0,1) ==> ~(x = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[nonoverlapping_modulo; NOT_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[CONG_REFL] THEN
  ARITH_TAC);;

let S2N_KUSG_CONTAINED_FIELD = prove
 (`!(a:int64) j m n.
     j + m <= n /\ n < 2 EXP 64 ==> contained (word_add a (word j),m) (a,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a:int64 = x`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `j MOD 2 EXP 64 = j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_KUSG_VAL8 = prove
 (`val(word 8:int32) = 8`, CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The start of the proof: the variables and the hypotheses as assumptions,  *)
(* the fact that the limit is not reached in the form that rewrites the      *)
(* result of s2n_check_record_limit, and that the blob in the frame (at 80   *)
(* bytes above the stack pointer of the function) is not at the address 0.   *)
(* ------------------------------------------------------------------------- *)

let S2N_KUSG_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
    `lim:int64`; `l:byte list`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(val(lim:int64) <= tls_num(l:byte list))` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_num(l:byte list) < val(lim:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 128)) (word 80):int64 = word 0)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KUSG_NONZERO THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[ARITH] THEN NONOVERLAPPING_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The fields of the cipher suite cs and of the record algorithm ra that the *)
(* code reads (the objects are in the data of the image) are apart from what *)
(* the data is apart from: the facts about them that the calls need.         *)
(* ------------------------------------------------------------------------- *)

let S2N_KUSG_STATIC_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let fields = [`cs:int64`,48,8,104; `ra:int64`,16,8,24] in
    let facts = flat(map (fun (x,j,m,n) ->
      let cth = find (fun th ->
        match concl th with
          Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),x'),_)),_)
            -> x' = x
        | _ -> false) ths in
      let d = rand(concl cth) in
      let fth = SPECL [x; mk_small_numeral j; mk_small_numeral m;
                       mk_small_numeral n] S2N_KUSG_CONTAINED_FIELD in
      let fth' = MP fth (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl fth)))) in
      let th2 = MATCH_MP CONTAINED_TRANS (CONJ fth' cth) in
      mapfilter (fun th ->
        match concl th with
          Comb(Comb(Const("nonoverlapping",_),r),d') when d' = d ->
            MATCH_MP CONTAINED_NONOVERLAPPING (CONJ th2 th)
        | _ -> fail()) ths) fields) in
    MAP_EVERY ASSUME_TAC facts);;

(* ------------------------------------------------------------------------- *)
(* The preserved registers, and for each assumption ~(p = word 0) about a    *)
(* pointer the fact ~(val p = 0), with which the simulation resolves CBZ.    *)
(* ------------------------------------------------------------------------- *)

let S2N_KUSG_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_KUSG_START_TAC =
  S2N_KUSG_VALS_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC for a callee theorem simplified by simps (the      *)
(* values of closed terms such as val (word 0) in the instance).             *)
(* ------------------------------------------------------------------------- *)

let S2N_KUSG_SIMS simps (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try REWRITE_RULE simps (SPECL ilist subth) with Failure _ ->
        failwith "S2N_KUSG_SIMS: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
       (DISJ2_TAC THEN NONOVERLAPPING_TAC));
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_KUSG_SIMS: could not discharge the precondition"));;

let S2N_KUSG_SIMPS =
  [VAL_WORD_0; ARITH_EQ; ADD_CLAUSES; LE_0; LE_REFL; WORD_ADD_0; SUB_0;
   S2N_KUSG_VAL8];;

(* ------------------------------------------------------------------------- *)
(* The calls. The 32-bit register W1 of the state before the call of         *)
(* s2n_connection_get_sequence_number is the mode 0, from the load of the    *)
(* 32-bit field; the blob is at 80 bytes above the stack pointer of the      *)
(* function (128 below that of the caller).                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_kusg_w n v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN
     (mk_eq(mk_comb(parse_term
        (Printf.sprintf "read W%d:armstate->int32" n),s),v))
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
      TRY(CONV_TAC WORD_REDUCE_CONV);
      ALL_TAC]);;

let S2N_KUSG_GS k =
  s2n_kusg_w 1 `word 0:int32` THEN
  S2N_KUSG_SIMS S2N_KUSG_SIMPS
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_KUSG_EXEC,
    S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `word 0:int32`;
    `word_add (word_sub stackpointer (word 128)) (word 80):int64`;
    `cpar:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_KUSG_CRL k =
  S2N_KUSG_SIMS S2N_KUSG_SIMPS
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_KUSG_EXEC,
    S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`;
    `word_add (word_sub stackpointer (word 128)) (word 80):int64`;
    `cpar:int64`; `cs:int64`; `ra:int64`; `lim:int64`;
    `word_add cpar (word 944):int64`; `word 8:int32`; `l:byte list`;
    `word 0:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_KUSG_FT k =
  S2N_KUSG_SIMS S2N_KUSG_SIMPS
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_KUSG_EXEC,
    S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add conn (word 4208):int64`; `word 0:int32`; `pc:num`;
    `read X30 s`] k;;

let S2N_KUSG_RUN =
  S2N_RUN_TAC (S2N_KUSG_EXEC,
   [layout "s2n_connection_get_sequence_number", S2N_KUSG_GS;
    layout "s2n_check_record_limit", S2N_KUSG_CRL;
    layout "s2n_atomic_flag_test", S2N_KUSG_FT]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KUSG_INTRO_TAC THEN S2N_KUSG_STATIC_TAC THEN S2N_KUSG_START_TAC THEN
  S2N_KUSG_RUN THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE));;
