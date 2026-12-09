(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_negw_populate_spec.ml: the proof of           *)
(* s2n_event_handshake_populate_proof.ml (a copy of its helpers, with the    *)
(* prefix S2N_NEGW_POP_) for the one path of the statement: the callees      *)
(* s2n_connection_get_cipher and s2n_connection_get_key_exchange_group are   *)
(* used through corollaries of their theorems for a connection that is not   *)
(* NULL, the KEM group is NULL, the crypto parameters, the suite, the key    *)
(* exchange, the curve and its name are not NULL and the connection has a    *)
(* configuration with a security policy. The event is the one embedded in    *)
(* the connection, whose address is not NULL because the connection is not   *)
(* and lies in the 4280 bytes of the struct. The table of the named          *)
(* policies is carried through the calls as one fact about its 5208 bytes,   *)
(* from which the facts about its entries that                               *)
(* s2n_find_version_from_security_policy needs are recovered at its call.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_populate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_NEGW_POP_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_event_handshake_populate"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Weakening an ensures: a stronger precondition, a weaker postcondition and *)
(* a larger frame.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_POP_WEAKEN = prove
 (`!P Q C P' Q' C'.
     ensures arm P Q C
     ==> (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s) /\ C subsumed C'
         ==> ensures arm P' Q' C'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC `P:armstate->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM_GEN THEN
  MAP_EVERY EXISTS_TAC [`C:armstate->armstate->bool`;
                        `Q:armstate->bool`] THEN
  ASM_REWRITE_TAC[GSYM subsumed]);;

(* The corollary of a callee's theorem th (with the antecedent extra) whose  *)
(* postcondition and frame are the terms q' and c'                           *)

let S2N_NEGW_POP_COROLLARY extra q' c' th =
  let vs = fst(strip_forall(concl th)) in
  let th0 = SPEC_ALL th in
  let ant,ens = dest_imp(concl th0) in
  let e,args = strip_comb ens in
  let p = el 1 args in
  let goal = mk_imp(mk_conj(ant,extra),
                    list_mk_comb(e,[hd args; p; q'; c'])) in
  GENL vs (prove(goal,
    STRIP_TAC THEN MP_TAC th0 THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC(GEN_ALL(MATCH_MP S2N_NEGW_POP_WEAKEN th))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(REPEAT COND_CASES_TAC THEN
        REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        SUBSUMED_MAYCHANGE_TAC THEN NO_TAC) THEN
    GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]));;

let S2N_NEGW_POP_GET_CIPHER = S2N_NEGW_POP_COROLLARY
  `~(conn:int64 = word 0)`
  `\s. read PC s = returnaddress /\
       read X0 s = (if sec:int64 = word 0 \/ cs:int64 = word 0 then word 0
                    else name:int64)`
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
              memory :> bytes(word_sub stackpointer (word 16),16)]`
  S2N_CONNECTION_GET_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_NEGW_POP_KEG = S2N_NEGW_POP_COROLLARY
  `~(conn:int64 = word 0) /\ ~(group_name:int64 = word 0)`
  `\s. read PC s = returnaddress /\
       read (memory :> bytes64 group_name) s =
       s2n_keg_name_gcc13_O2 pc kg kgname v sec cs
        (s2n_gc_named_gcc13_O2 pc curve kex h0 h1 htype v) cname`
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [memory :> bytes(group_name,8);
              memory :> bytes(tlsb,libs2n_tls_size);
              memory :> bytes(word_sub stackpointer (word 64),64)]`
  S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* The simulation of a call of a function in the image, as                   *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, but discharging also          *)
(* implications in the callee's nonoverlapping preconditions (from the       *)
(* caller's unconditional facts).                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_POP_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname' = "s"^string_of_int n in
    let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_NEGW_POP_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT(CONJ_TAC ORELSE DISCH_TAC) THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC);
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
            "S2N_NEGW_POP_SIM_TAC: could not discharge the precondition"));;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the group of the event and the local policy pointer are not NULL, *)
(* an entry of the table of policies from its bytes, and the zero extension  *)
(* of the version through X0.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_POP_GROUP_NZ = prove
 (`!event:int64.
     ~(event = word 0) /\ val event + s2n_event_handshake_size <= 2 EXP 64
     ==> ~(word_add event (word s2n_event_handshake__group) = word 0)`,
  GEN_TAC THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
   `(val(event:int64) + 16) MOD 18446744073709551616 = val event + 16`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_NEGW_POP_SLOT_NZ = prove
 (`!sp:int64.
     aligned 16 sp ==> ~(word_add (word_sub sp (word 48)) (word 40) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_sub sp (word 48)) (word 40) = word 0 <=>
    sp = word 8:int64`] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN
  REWRITE_TAC[]);;

let S2N_NEGW_POP_BYTES64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word((d DIV 2 EXP (8 * k)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 8 <= n ==> MIN (n - k) 8 = 8`]);;

let S2N_NEGW_POP_ZX = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

(* An address in the table of policies, and its entries at the state s from *)
(* its bytes tbl and the facts that give ver and pol from tbl                *)

let S2N_NEGW_POP_ADDR = prove
 (`!pc k. word(pc + data_security_policy_selection + k):int64 =
          word_add (word(pc + data_security_policy_selection)) (word k)`,
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_NEGW_POP_TABLE_TAC s =
  let tm = subst [s,`s:armstate`]
   `(!i. i <= n
         ==> read (memory :> bytes64
               (word(pc + data_security_policy_selection + 24 * i))) s =
             ver i) /\
    (!i. i < n
         ==> read (memory :> bytes64
               (word(pc + data_security_policy_selection + 24 * i + 8))) s =
             pol i)` in
  SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[S2N_NEGW_POP_ADDR] THEN
    MATCH_MP_TAC S2N_NEGW_POP_BYTES64 THEN
    EXISTS_TAC `data_security_policy_selection_size:num` THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC];;

(* At s0: the bytes tbl of the table, and ver and pol from them             *)

let S2N_NEGW_POP_TABLE0_TAC =
  let s0fact name th =
    is_forall(concl th) && can (find_term ((=) `s0:armstate`)) (concl th) &&
    can (find_term ((=) (mk_var(name,`:num->int64`)))) (concl th) in
  ABBREV_TAC
   `tbl = read (memory :> bytes(word(pc + data_security_policy_selection),
                                data_security_policy_selection_size)) s0` THEN
  SUBGOAL_THEN
   `(!i. i <= n
         ==> (ver:num->int64) i =
             word((tbl DIV 2 EXP (8 * (24 * i))) MOD 2 EXP 64)) /\
    (!i. i < n
         ==> (pol:num->int64) i =
             word((tbl DIV 2 EXP (8 * (24 * i + 8))) MOD 2 EXP 64))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (s0fact "ver"));
      FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (s0fact "pol"))] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    REWRITE_TAC[S2N_NEGW_POP_ADDR] THEN
    MATCH_MP_TAC S2N_NEGW_POP_BYTES64 THEN
    EXISTS_TAC `data_security_policy_selection_size:num` THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* An address inside the connection is not NULL (and no part of it wraps).   *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_POP_EV_NZ = prove
 (`!conn:int64 k.
     ~(conn = word 0) /\ val conn + 4280 <= 2 EXP 64 /\ 0 < k /\ k < 4280
     ==> ~(word_add conn (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(val(conn:int64) + k MOD 2 EXP 64) MOD 2 EXP 64 =
                val conn + k` SUBST1_TAC THENL
   [SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_NEGW_POP_EV_NZ_TAC =
  MATCH_MP_TAC S2N_NEGW_POP_EV_NZ THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_NEGW_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_NEGW_POP_EXEC in
  let sim th = S2N_NEGW_POP_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
  in
  let gav = sim
   S2N_CONNECTION_GET_ACTUAL_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gc1 = sim S2N_NEGW_POP_GET_CIPHER
  and keg1 = sim S2N_NEGW_POP_KEG
  and gsp = sim
   S2N_CONNECTION_GET_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and fv = sim
   S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_connection_get_actual_protocol_version",
    (fun k -> gav [`conn:int64`; `v:byte`; `pc:num`; `read X30 s`;
                   `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                   `el:num`; `ev:num`] k);
    layout "s2n_connection_get_cipher",
    (fun k -> gc1 [`conn:int64`; `sec:int64`; `cs:int64`; `csname:int64`;
                   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_connection_get_key_exchange_group",
    (fun k -> keg1 [`conn:int64`; `read X1 s`;
                    `word 0:int64`; `word 0:int64`; `[]:byte list`;
                    `v:byte`; `sec:int64`; `cs:int64`; `kex:int64`;
                    `h0:int64`; `h1:int64`; `curve:int64`; `cname:int64`;
                    `cns:byte list`; `htype:int32`; `pc:num`; `read X30 s`;
                    `read SP s`; `tga:int64`; `stf:int64`; `tlsb:int64`;
                    `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_connection_get_security_policy",
    (fun k -> gsp [`conn:int64`;
                   `word_add (word_sub stackpointer (word 48))
                             (word 40):int64`;
                   `config:int64`; `override:int64`; `cpolicy:int64`;
                   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_find_version_from_security_policy",
    (fun k -> S2N_NEGW_POP_TABLE_TAC
                (mk_var("s"^string_of_int(k-1),`:armstate`)) THEN
              fv [`if override = word 0 then cpolicy else override:int64`;
                  `n:num`; `ver:num->int64`; `pol:num->int64`;
                  `pc:num`; `read X30 s`] k)]) in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `v:byte`; `sec:int64`;
    `cs:int64`; `csname:int64`; `kex:int64`; `h0:int64`; `h1:int64`;
    `curve:int64`; `cname:int64`; `cns:byte list`; `htype:int32`;
    `config:int64`; `override:int64`; `cpolicy:int64`; `n:num`;
    `ver:num->int64`; `pol:num->int64`; `grp0:int64`; `lab0:int64`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `stf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN vals THEN
  SUBGOAL_THEN
   `~(word_add conn (word 4216):int64 = word 0) /\
    ~(word_add conn (word 4232):int64 = word 0) /\
    ~(word_add (word_add conn (word 4216)) (word 16):int64 = word 0) /\
    ~(word_add (word_sub stackpointer (word 48)) (word 40):int64 = word 0)`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [S2N_NEGW_POP_EV_NZ_TAC; S2N_NEGW_POP_EV_NZ_TAC;
      REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN S2N_NEGW_POP_EV_NZ_TAC;
      FIRST_ASSUM(fun th ->
        if concl th = `aligned 16 (stackpointer:int64)`
        then ACCEPT_TAC(MATCH_MP S2N_NEGW_POP_SLOT_NZ th)
        else failwith "no")];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_NEGW_POP_TABLE0_TAC THEN
  S2N_PCREL_MEMORY_TAC THEN run THEN S2N_PC_TAC[VAL_EQ_0] THEN run THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[S2N_NEGW_POP_ZX] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE));;
