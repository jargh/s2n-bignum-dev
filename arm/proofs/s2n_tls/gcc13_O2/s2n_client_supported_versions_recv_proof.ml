(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_supported_versions_recv_spec.ml: the   *)
(* paths are split before the simulation on the cases of the statement (and  *)
(* on the flag HELLO_RETRY_REQUEST, the message number and the versions for  *)
(* the second ClientHello), and the simulation resolves each branch after    *)
(* normalizing its condition to arithmetic on the bytes (the tactic go      *)
(* below). The postcondition of                                              *)
(* s2n_extensions_client_supported_versions_process is reduced after the     *)
(* call with the decoded versions.                                           *)
(*                                                                           *)
(* The helpers have the prefix S2N_SV_RECV_; some are copies of those of     *)
(* s2n_extensions_client_supported_versions_process_proof.ml.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_versions_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_supported_versions_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: bounds on the versions chosen, zero extensions and masks of small *)
(* values, the conditions of the comparisons (HI with an immediate, and LE   *)
(* of the message number with 0), and options.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_RECV_NUMBER_LE = prove
 (`!v. s2n_version_number_gcc13_O2 v <= 34`,
  GEN_TAC THEN REWRITE_TAC[s2n_version_number_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_SV_RECV_CLIENT_LE = prove
 (`!vs. s2n_client_version_gcc13_O2 vs <= 34`,
  REWRITE_TAC[s2n_client_version_gcc13_O2] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; ARITH] THEN
  MP_TAC(SPEC `h:int16` S2N_SV_RECV_NUMBER_LE) THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

let S2N_SV_RECV_SELECTED_LE = prove
 (`!lo hi vs. s2n_selected_version_gcc13_O2 lo hi vs <= 34`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[s2n_selected_version_gcc13_O2] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ARITH] THEN
  MP_TAC(SPEC `h:int16` S2N_SV_RECV_NUMBER_LE) THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ARITH_TAC);;

let S2N_SV_RECV_VERSION_ZX = prove
 (`(!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
             word_zx x) /\
   (!x:byte. val(word_zx x:int32) = val x)`,
  CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]]);;

let S2N_SV_RECV_HI = prove
 (`!a:int32 n.
     n < 2 EXP 32
     ==> ((&(val a) - &n:int = &(val(word_sub a (word n))) /\
           ~(val(word_sub a (word n)) = 0)) <=> n < val a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word n:int32`] S2N_WORD_HI_LEMMA) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_SV_RECV_HI33 = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_SV_RECV_WORD_ZX = prove
 (`!n. n < 2 EXP dimindex(:M) ==> word_zx(word n:M word):N word = word n`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [word_zx] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[VAL_WORD; MOD_LT]);;

let S2N_SV_RECV_AND255 = prove
 (`!n. n < 256 ==> word_and (word n:int32) (word 255) = word n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word n:int32 = word_zx(word n:byte)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_SV_RECV_WORD_ZX THEN
    ASM_REWRITE_TAC[DIMINDEX_8] THEN ASM_ARITH_TAC;
    CONV_TAC WORD_BLAST]);;

let S2N_SV_RECV_VAL_WORD = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_SV_RECV_WORD_EQ = prove
 (`!m n. m < 2 EXP 32 /\ n < 2 EXP 32
         ==> (word m:int32 = word n <=> m = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_SV_RECV_POSITIVE = prove
 (`!x:int32. ~(~(x = word 0) /\ ~(ival x < &0)) <=> ~(&0 < ival x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM IVAL_EQ_0] THEN INT_ARITH_TAC);;

let S2N_SV_RECV_SOME = prove
 (`!x:(A)option. ~(x = NONE) <=> ?y. x = SOME y`,
  MESON_TAC[cases "option"; option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The simulation: S2N_SV_RECV_RUN_TAC is S2N_RUN_TAC of common.ml, but it   *)
(* stops instead of failing where the PC of the current state is unknown.    *)
(* S2N_SV_RECV_PC_NORM_TAC normalizes the condition of an unresolved branch  *)
(* and decides it with the assumptions; S2N_SV_RECV_GO_TAC runs to the       *)
(* return, resolving the branches.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_RECV_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_SV_RECV_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_SV_RECV_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_SV_RECV_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match (try pc_offset (value asl pcread s) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                    failwith "S2N_SV_RECV_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_SV_RECV_RUN_TAC: unknown TLS variable"
            in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let s2n_sv_recv_pc (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl)));;

let S2N_SV_RECV_SMALL =
  [ARITH_RULE `x < 256 ==> x < 2 EXP 8`;
   ARITH_RULE `x < 256 ==> x < 2 EXP 16`;
   ARITH_RULE `x < 256 ==> x < 2 EXP 32`;
   ARITH_RULE `x < 256 ==> x < 2 EXP 64`;
   ARITH_RULE `0 < 2 EXP 32`; ARITH_RULE `33 < 2 EXP 32`;
   ARITH_RULE `34 < 2 EXP 32`];;

let S2N_SV_RECV_PC_NORM_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC[NOCARRY_WORD_SUB; S2N_WORD_HI_LEMMA] THEN
    SIMP_TAC[S2N_SV_RECV_HI; ARITH_RULE `33 < 2 EXP 32`;
             ARITH_RULE `34 < 2 EXP 32`] THEN
    ASM_SIMP_TAC([WORD_ZX_ZX_32_64; S2N_SV_RECV_WORD_ZX; DIMINDEX_8;
                  DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; GSYM WORD_ADD;
                  S2N_SV_RECV_AND255; S2N_SV_RECV_VAL_WORD; WORD_SUB_0;
                  VAL_EQ_0; WORD_SUB_EQ_0; S2N_SV_RECV_WORD_EQ; IVAL_WORD_0;
                  INT_SUB_RZERO; ARITH_RULE `0 = x <=> x = 0`] @
                 S2N_SV_RECV_SMALL) THEN
    REWRITE_TAC[S2N_SV_RECV_POSITIVE] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    DISCH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gpv = sim
    S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and hrr = sim S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and pro = sim
    S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and alr = sim
    S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  (* The postcondition of the processing of the extension, with the cases    *)
  (* of the decoding resolved.                                               *)
  let pro_post =
    TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
          can (find_term (fun t -> t = `s2n_client_version_gcc13_O2`))
              (concl th))) THEN
        ASM_REWRITE_TAC[option_DISTINCT; option_INJ; FORALL_UNWIND_THM1] THEN
        STRIP_TAC) in
  let subs =
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_protocol_version",
    (fun k -> gpv [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                   `sv:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_is_hello_retry_handshake",
    (fun k -> hrr [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                   `sv:byte`; `htype:int32`; `pc:num`; `read X30 s`;
                   `read SP s`] k);
    layout "s2n_extensions_client_supported_versions_process",
    (fun k -> pro [`conn:int64`; `extension:int64`; `read X2 s`;
                   `read X3 s`; `sv:byte`; `config:int64`; `override:int64`;
                   `cpolicy:int64`; `pmin:byte`; `cflags:byte`;
                   `fflags:byte`; `bdata:int64`; `bsize:int32`; `rc:int32`;
                   `wc:int32`; `l:byte list`; `pc:num`; `read X30 s`;
                   `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
                   `ea:int64`; `el:num`; `ev:num`] k THEN pro_post);
    layout "s2n_queue_reader_unsupported_protocol_version_alert",
    (fun k -> alr [`conn:int64`; `alert:byte`; `pc:num`; `read X30 s`;
                   `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                   `el:num`; `ev:num`] k)] in
  let run = S2N_SV_RECV_RUN_TAC (ex,subs) in
  let rec go gl =
    (run THEN
     (fun g -> match (try Some(s2n_sv_recv_pc g) with Failure _ -> None) with
        Some v when is_cond v ->
          (S2N_SV_RECV_PC_NORM_TAC THEN
           (fun g' -> if is_cond(s2n_sv_recv_pc g')
                      then FAIL_TAC "S2N_SV_RECV: unresolved branch" g'
                      else go g')) g
      | _ -> ALL_TAC g)) gl in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let pv_t = `val(s2n_connection_protocol_version_gcc13_O2
                   actual mode cv sv)` in
  let pv_facts =
    TRY(FIRST_ASSUM(fun th ->
      let c = concl th in
      if c = mk_binop `(<=):num->num->bool` pv_t `33`
      then ASSUME_TAC(REWRITE_RULE[GSYM NOT_LT] th)
      else if c = mk_neg(mk_binop `(<=):num->num->bool` pv_t `33`)
      then ASSUME_TAC(REWRITE_RULE[NOT_LE] th)
      else NO_TAC)) in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let path =
    STRIP_TAC THEN pv_facts THEN vals THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SV_RECV_VERSION_ZX; S2N_SV_RECV_HI33]
    THEN go THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `extension:int64`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `htype:int32`; `mnum:int32`; `alert:byte`;
    `config:int64`; `override:int64`; `cpolicy:int64`; `pmin:byte`;
    `cflags:byte`; `fflags:byte`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `l:byte list`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_client_supported_versions_failed_gcc13_O2] THEN
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  (* A NULL conn, a version below TLS 1.3, a NULL extension *)
  (split `conn:int64 = word 0` THENL [path; ALL_TAC]) THEN
  (split `val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
          <= 33` THENL [path; ALL_TAC]) THEN
  (split `extension:int64 = word 0` THENL [path; ALL_TAC]) THEN
  (* The failures of the processing *)
  (split `config:int64 = word 0` THENL [path; ALL_TAC]) THEN
  (split `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
    [path; ALL_TAC]) THEN
  (split `l:byte list = []` THENL [path; ALL_TAC]) THEN
  (split `tls_decode s2n_get_supported_versions_gcc13_O2 l = NONE` THENL
    [path; ALL_TAC]) THEN
  (* The versions chosen *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `~(tls_decode s2n_get_supported_versions_gcc13_O2 l = NONE)`)) THEN
  REWRITE_TAC[S2N_SV_RECV_SOME] THEN
  DISCH_THEN(X_CHOOSE_TAC `vs:int16 list`) THEN
  ASM_REWRITE_TAC[option_INJ; FORALL_UNWIND_THM1; option_DISTINCT] THEN
  ABBREV_TAC `cver = s2n_client_version_gcc13_O2 vs` THEN
  ABBREV_TAC `aver = s2n_selected_version_gcc13_O2
                      (if bit 2 (cflags:byte) \/ bit 1 (fflags:byte)
                       then MAX (val(pmin:byte)) 34 else val pmin)
                      (val(sv:byte)) vs` THEN
  SUBGOAL_THEN `cver < 256 /\ aver < 256` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cver"; "aver"] THEN
    MP_TAC(SPEC `vs:int16 list` S2N_SV_RECV_CLIENT_LE) THEN
    MP_TAC(SPECL [`if bit 2 (cflags:byte) \/ bit 1 (fflags:byte)
                   then MAX (val(pmin:byte)) 34 else val pmin`;
                  `val(sv:byte)`; `vs:int16 list`]
      S2N_SV_RECV_SELECTED_LE) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (split `cver = 0` THENL [path; ALL_TAC]) THEN
  (split `aver = 0` THENL [path; ALL_TAC]) THEN
  (* The second ClientHello after a HelloRetryRequest *)
  split `bit 4 (htype:int32)` THENL
   [split `&0 < ival(mnum:int32)` THENL
     [split `cver = 34` THENL
       [split `aver = 34` THENL [path; path];
        path];
      path];
    path]);;
