(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_process_alert_fragment_spec.ml. The paths     *)
(* that end before s2n_stuffer_copy succeeds are split before the            *)
(* simulation (a NULL conn, a fragment of other than 2 bytes, an alert       *)
(* present, QUIC, alert_in not empty, a NULL data pointer of in); after the  *)
(* copy, each branch on the alert, the version, the configuration and the    *)
(* cache is split when the simulation reaches it (S2N_PAF_BRANCH_TAC), and   *)
(* the callback is simulated through its contract when the code calls it.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_alert_fragment_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_process_alert_fragment"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: fields of the connection are not NULL; the two bytes of the alert *)
(* as a number and as bytes; the conditions of the branches (equality with 2 *)
(* of a 32-bit value, zero extensions of bytes compared with constants, the  *)
(* version masked to a byte, HI after a CMP with 33); the high water mark of *)
(* alert_in after the copy.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PAF_NONZERO = prove
 (`!(x:int64) k n. val x + n <= 2 EXP 64 /\ 0 < k /\ k < n
                   ==> ~(word_add x (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(x:int64) + k) MOD 2 EXP 64 = val x + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_PAF_BYTES2 = prove
 (`!(a:int64) lv d s.
     read (memory :> bytelist(a,2)) s = [lv; d] <=>
     read (memory :> bytes(a,2)) s = val lv + 256 * val d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH; num_of_bytelist] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]);;

let S2N_PAF_BYTES2_SPLIT = prove
 (`!(a:int64) lv d s.
     read (memory :> bytes(a,2)) s = val lv + 256 * val d
     ==> read (memory :> bytes8 a) s = lv /\
         read (memory :> bytes8 (word_add a (word 1))) s = d`,
  REWRITE_TAC[GSYM S2N_PAF_BYTES2] THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`;
              READ_COMPONENT_COMPOSE; bytelist_clauses; CONS_11;
              BYTES8_ELEMENT; READ_ELEMENT] THEN
  MESON_TAC[]);;

let S2N_PAF_EQ2 = prove
 (`!x:int32. x = word 2 <=> val x = 2`,
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[WORD_VAL]);;

let S2N_PAF_ZX_EQ = prove
 (`(!x:byte. word_zx x:int32 = word 0 <=> x = word 0) /\
   (!x:byte. word_zx x:int32 = word 1 <=> x = word 1) /\
   (!x:byte. word_zx x:int32 = word 90 <=> x = word 90)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_PAF_ZX_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  CONV_TAC WORD_BLAST);;

let S2N_PAF_AND255 = prove
 (`!x:byte. word_and (word_zx x:int32) (word 255) = word_zx x`,
  CONV_TAC WORD_BLAST);;

let S2N_PAF_VAL_ZX8 = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]);;

let S2N_PAF_HI33 = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_PAF_HWM = prove
 (`!h:int32. val h <= 2 ==> (if 2 <= val h then h else word 2) = word 2`,
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_PAF_EQ2] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The callees with their constant arguments: s2n_stuffer_copy from in to    *)
(* alert_in, 2 bytes, alert_in being on its 2-byte data (_GEN for any write  *)
(* cursor, the other for an empty alert_in), and s2n_stuffer_wipe of         *)
(* alert_in with its high water mark 2.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PAF_COPY_GEN =
  let th = SPECL
   [`word_add conn (word s2n_connection__in):int64`;
    `word_add conn (word s2n_connection__alert_in):int64`; `word 2:int32`;
    `fdata:int64`; `frc:int32`; `fwc:int32`; `x:num`;
    `word_add conn (word s2n_connection__alert_in_data):int64`;
    `word 2:int32`] S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove
   (`val(word 2:int32) = 2 /\ (word 2:int32 = word 0 <=> F)`,
    CONV_TAC(DEPTH_CONV WORD_RED_CONV)) in
  GENL [`fdata:int64`; `frc:int32`; `fwc:int32`; `x:num`]
   (REWRITE_RULE[nth] th);;

let S2N_PAF_COPY =
  let th = SPECL [`fdata:int64`; `frc:int32`; `fwc:int32`; `x:num`;
                  `word 0:int32`] S2N_PAF_COPY_GEN in
  let nth = prove
   (`val(word 0:int32) = 0 /\ (2 < 0 + 2 <=> F) /\ 0 + 2 <= 2 /\ 0 <= 2 /\
     word_add (word 0:int32) (word 2) = word 2 /\
     val(word 2:int32) = 2 /\
     !a:int64. word_add a (word 0) = a`,
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  GENL [`fdata:int64`; `frc:int32`; `fwc:int32`; `x:num`]
   (REWRITE_RULE[nth] th);;

let S2N_PAF_WIPE =
  let th = SPECL
   [`word_add conn (word s2n_connection__alert_in):int64`;
    `word_add conn (word s2n_connection__alert_in_data):int64`;
    `word 2:int32`] S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove
   (`val(word 2:int32) = 2 /\ (word 2:int32 = word 0 <=> F) /\
     REPLICATE 2 (word 0x77:byte) = [word 0x77; word 0x77]`,
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[num_CONV `2`; num_CONV `1`; REPLICATE]) in
  REWRITE_RULE[nth] th;;

(* ------------------------------------------------------------------------- *)
(* S2N_PAF_SIM_TAC: S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml with more in  *)
(* the discharge of the callee's precondition: conditional facts (proved     *)
(* after DISCH_TAC) and arithmetic (S2N_VAL_ARITH_TAC).                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PAF_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let discharge =
    TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
    FIRST [NONOVERLAPPING_TAC;
           DISCH_TAC THEN REPEAT CONJ_TAC THEN
           FIRST [NONOVERLAPPING_TAC; S2N_VAL_ARITH_TAC];
           S2N_VAL_ARITH_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC] in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_PAF_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN discharge;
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
            "S2N_PAF_SIM_TAC: could not discharge the precondition"));;

(* ------------------------------------------------------------------------- *)
(* The branches: S2N_PAF_BRANCH_TAC splits on the fields that the condition  *)
(* of the PC of the current state mentions (unless a case assumption exists  *)
(* already) and resolves it with S2N_PC_TAC, evaluating numerals if needed. *)
(* ------------------------------------------------------------------------- *)

let S2N_PAF_PC_VALUE (asl,w) =
  let st = rand w in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
     lhand(concl th) = mk_comb(`read PC:armstate->int64`,st)) asl)));;

let S2N_PAF_CASES_TAC tm =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = tm || concl th = mk_neg tm) asl
    then ALL_TAC else ASM_CASES_TAC tm);;

let S2N_PAF_PC_CONV_TAC conv =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(CONV_RULE(RAND_CONV conv) th)
      else failwith "S2N_PAF_PC_CONV_TAC"));;

let S2N_PAF_BRANCH_TAC =
  let rws = [WORD_ZX_ZX_32_64; S2N_PAF_ZX_ZX8; VAL_EQ_0; WORD_SUB_EQ_0;
             S2N_PAF_EQ2; S2N_PAF_ZX_EQ; S2N_PAF_AND255; S2N_PAF_VAL_ZX8;
             S2N_PAF_HI33; NOT_LT; BIT_WORD_ZX; BIT_WORD_0; BIT_WORD_1;
             BIT_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH;
             WORD_ZX_0; VAL_WORD_0] in
  let mentions v tm = can (find_term ((=) v)) tm in
  W(fun (asl,w as gl) ->
    let p,_ = dest_cond(S2N_PAF_PC_VALUE gl) in
    let split v tm = if mentions v p then S2N_PAF_CASES_TAC tm
                     else ALL_TAC in
    let awc_free =
      exists (fun (_,th) -> mentions `awc:int32` (concl th)) asl in
    split `iwc:int32` `val(iwc:int32) - val(irc:int32) = 2` THEN
    (if awc_free
     then split `arc:int32` `val(awc:int32) - val(arc:int32) = 2`
     else ALL_TAC) THEN
    split `cflags:byte` `bit 2 (cflags:byte) \/ bit 1 (fflags:byte)` THEN
    (if mentions `d:byte` p then
       if mentions `90` p then S2N_PAF_CASES_TAC `d:byte = word 90`
       else S2N_PAF_CASES_TAC `d:byte = word 0`
     else ALL_TAC) THEN
    split `lv:byte` `lv:byte = word 1` THEN
    split `beh:int32` `beh:int32 = word 1` THEN
    split `actual:byte`
     `val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
      <= 33` THEN
    split `est:byte` `est:byte = word 0` THEN
    split `sidlen:byte` `sidlen:byte = word 0` THEN
    S2N_PC_TAC rws THEN
    W(fun gl' -> if is_cond(S2N_PAF_PC_VALUE gl')
                 then S2N_PAF_PC_CONV_TAC
                       (DEPTH_CONV WORD_RED_CONV THENC
                        NUM_REDUCE_CONV THENC REWRITE_CONV[])
                 else ALL_TAC) THEN
    W(fun gl' -> if is_cond(S2N_PAF_PC_VALUE gl')
                 then FAIL_TAC "S2N_PAF_BRANCH_TAC: unresolved"
                 else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The call of the callback through its contract (labelled assumption       *)
(* !args. A ==> ensures ...), as in s2n_extension_send_proof.ml.             *)
(* ------------------------------------------------------------------------- *)

let S2N_PAF_CALLBACK_TAC name ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`)
  and ex = S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_EXEC in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  REMOVE_THEN name (fun th ->
    MP_TAC(SPECL ilist th) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC ex ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The simulation, with the calls keyed by their entry addresses. For the    *)
(* copy: its 32-bit length in W2 first, then (full: alert_in not empty) the  *)
(* general or the empty instance, with fdata the data pointer of in as a     *)
(* term (word 0 on the path where it is NULL), and after it the high water   *)
(* mark 2 and the two bytes of the alert in alert_in_data. After             *)
(* s2n_allowed_to_cache_connection, its result is split. At the callback     *)
(* (the PC is cdel), the contract is instantiated from its hypothesis.       *)
(* ------------------------------------------------------------------------- *)

let S2N_PAF_RUN_TAC full fdata =
  let ex = S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_EXEC in
  let sim th = S2N_PAF_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and qe = sim
   S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and cp = sim S2N_PAF_COPY
  and cg = sim S2N_PAF_COPY_GEN
  and gp = sim
   S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wp = sim S2N_PAF_WIPE
  and al = sim
   S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sc = sim S2N_CONNECTION_SET_CLOSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and fs = sim S2N_ATOMIC_FLAG_SET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let w2fact k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,s),`word 2:int32`))
     ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; WORD_ZX_ZX_32_64; S2N_PAF_EQ2];
      ALL_TAC] in
  let copy_args =
   [fdata; `irc:int32`; `iwc:int32`; `val(lv:byte) + 256 * val(d:byte)`] in
  let rest_args =
   [`ahwm:int32`; `afl:byte`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] in
  let copy_post =
    RULE_ASSUM_TAC(REWRITE_RULE
     [MATCH_MP S2N_PAF_HWM (ASSUME `val(ahwm:int32) <= 2`)]) THEN
    W(fun (asl,w) ->
      let l = `read (memory :> bytes(word_add conn (word 1808),2))` in
      let thl = filter (fun (_,th) -> is_eq(concl th) &&
                  (match lhand(concl th) with
                     Comb(c,Var(_,_)) -> c = l | _ -> false)) asl in
      if thl = [] then ALL_TAC else
      let th = snd(hd thl) in
      STRIP_ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV
        NORMALIZE_RELATIVE_ADDRESS_CONV)
        (MATCH_MP S2N_PAF_BYTES2_SPLIT th))) in
  let copycall k =
    w2fact k THEN
    (if full then cg (copy_args @ [`awc:int32`] @ rest_args) k
     else cp (copy_args @ rest_args) k) THEN copy_post in
  let alcall k =
    al [`conn:int64`; `cfg:int64`; `cov:byte`; `ctype:int32`; `mode:int32`;
        `fov:byte`; `ftype:int32`; `fflags:byte`; `pc:num`; `read X30 s`;
        `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k THEN
    let tm = `s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode =
              word 0 /\ bit 3 (fflags:byte)` in
    ASM_CASES_TAC tm THEN
    W(fun (asl,w) ->
      let cth = snd(hd asl) in
      let x0 = mk_comb(`read X0:armstate->int64`,
                       mk_var("s"^string_of_int k,`:armstate`)) in
      RULE_ASSUM_TAC(fun th ->
        if is_eq(concl th) && lhand(concl th) = x0
        then REWRITE_RULE[cth] th else th)) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> qe [`conn:int64`; `cflags:byte`; `cfg:int64`; `fflags:byte`;
                  `pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_copy", copycall;
    layout "s2n_connection_get_protocol_version",
    (fun k -> gp [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                  `sv:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_wipe",
    (fun k -> wp [`afl:byte`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
    layout "s2n_allowed_to_cache_connection", alcall;
    layout "s2n_connection_set_closed",
    (fun k -> sc [`conn:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k);
    layout "s2n_atomic_flag_set",
    (fun k -> fs [`read X0 s`; `pc:num`; `read X30 s`] k)]);;

let S2N_PAF_GO_TAC full fdata =
  let run = S2N_PAF_RUN_TAC full fdata in
  let rec go gl =
    (run THEN
     W(fun gl' ->
       let v = S2N_PAF_PC_VALUE gl' in
       if v = `returnaddress:int64` then ALL_TAC
       else if is_cond v then S2N_PAF_BRANCH_TAC THEN go
       else if v = `cdel:int64` then
         SUBGOAL_THEN `bit 3 (fflags:byte) /\ ~(sidlen:byte = word 0)`
          (fun anth -> REMOVE_THEN "cbc" (fun th -> LABEL_TAC "cbk"
            (REWRITE_RULE
              [s2n_process_alert_fragment_cache_delete_contract_gcc13_O2]
              (MP th anth)))) THENL
          [ASM_REWRITE_TAC[]; ALL_TAC] THEN
         W(fun (asl,w) ->
           let k = int_of_string(let sn = fst(dest_var(rand w)) in
                     String.sub sn 1 (String.length sn - 1)) + 1 in
           S2N_PAF_CALLBACK_TAC "cbk"
            [`read X0 s`; `read X1 s`; `read X2 s`; `read X3 s`;
             `read X30 s`; `read SP s`] k) THEN go
       else FAIL_TAC "S2N_PAF_GO_TAC: stuck")) gl in
  go;;

(* The start and the end of a path.                                          *)

let S2N_PAF_INIT_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_PAF_FINISH_TAC =
  S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_process_alert_fragment_ignored_gcc13_O2;
              s2n_process_alert_fragment_tls13_gcc13_O2; GSYM NOT_LE] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE;
         CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
         REWRITE_TAC[S2N_PAF_BYTES2] THEN ASM_REWRITE_TAC[] THEN
         CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let path full fdata =
    S2N_PAF_INIT_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[S2N_PAF_BYTES2] o
      check (fun th -> is_eq(concl th) &&
                       rhs(concl th) = `[lv:byte; d]`)) THEN
    S2N_PAF_GO_TAC full fdata THEN S2N_PAF_FINISH_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cflags:byte`; `cfg:int64`;
    `mode:int32`; `cv:byte`; `sv:byte`; `actual:byte`; `est:byte`;
    `sidlen:byte`; `cov:byte`; `ctype:int32`; `ibdata:int64`;
    `ibsize:int32`; `irc:int32`; `iwc:int32`; `lv:byte`; `d:byte`;
    `arc:int32`; `awc:int32`; `ahwm:int32`; `afl:byte`; `fflags:byte`;
    `cdel:int64`; `cdata:int64`; `fov:byte`; `ftype:int32`; `beh:int32`;
    `cb:int64`; `cbl:num`; `cbv:num`; `cw:int64`; `cwl:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let cbc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN LABEL_TAC "cbc" cbc THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    S2N_PAF_INIT_TAC THEN S2N_PAF_GO_TAC false `ibdata:int64` THEN
    S2N_PAF_FINISH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(word_add conn (word 1712):int64 = word 0) /\
    ~(word_add conn (word 1808):int64 = word 0) /\
    ~(word_add conn (word 1816):int64 = word 0) /\
    val(word_sub iwc irc:int32) = val iwc - val irc /\
    val(word_sub awc arc:int32) = val awc - val arc`
   STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_PAF_NONZERO THEN
    EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add conn (word 1808):int64) + 2 <= 2 EXP 64`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `1808 MOD 2 EXP 64 = 1808 /\
                  (val(conn:int64) + 1808) MOD 2 EXP 64 = val conn + 1808`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* The fragment is not 2 bytes, an alert is present, QUIC *)
  ASM_CASES_TAC `val(iwc:int32) - val(irc:int32) = 2` THEN
  ASM_REWRITE_TAC[] THENL [ALL_TAC; path false `ibdata:int64`] THEN
  ASM_CASES_TAC `val(awc:int32) - val(arc:int32) = 2` THEN
  ASM_REWRITE_TAC[] THENL [path false `ibdata:int64`; ALL_TAC] THEN
  ASM_CASES_TAC `bit 2 (cflags:byte) \/ bit 1 (fflags:byte)` THEN
  ASM_REWRITE_TAC[] THENL [path false `ibdata:int64`; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iwc:int32) < val(irc:int32) + 2)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  (* alert_in not empty: the copy fails *)
  ASM_CASES_TAC `awc:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `2 < val(awc:int32) + 2 /\ val awc <= 2` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC `~(awc:int32 = word 0)` THEN
      REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC;
      path true `ibdata:int64`]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0]) THEN
  (* A NULL data pointer of in: the copy fails; otherwise the alert *)
  ASM_CASES_TAC `ibdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0]) THEN
    ASSUME_TAC(INST_TYPE [`:64`,`:N`] VAL_WORD_0) THEN
    path false `word 0:int64`;
    path false `ibdata:int64`]);;
