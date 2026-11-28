(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_early_data_validate_spec.ml. The NULL tests   *)
(* (conn, secure, the chosen PSK) are split first; then the length n of the  *)
(* protocol of the connection is abbreviated (S2N_EDV_STRING gives n < 256   *)
(* and the bytes as the contract of strlen needs them), the condition of the *)
(* ALPN protocols is put in three cases (S2N_EDV_ALPN_CASES), and the tests  *)
(* of the code are split at the level of the ensures, in their order, so     *)
(* that each path has its frame and result: the index of the PSK, the        *)
(* maximum size, the version, the cipher suite, and then n = 0 (substituted  *)
(* everywhere, so that the callees are instantiated with 0) with the size of *)
(* the PSK's protocol 0, 1 or another, or n > 0 with that size n + 1 or not  *)
(* and the bytes equal or not. Each path is simulated from the start by      *)
(* S2N_RUN_TAC (S2N_EDV_RUN_TAC, with s2n_connection_get_protocol_version,   *)
(* strlen through the PLT and its contract, and s2n_constant_time_equals by  *)
(* the corollary S2N_EDV_CTE with the length as a number), resolving the     *)
(* branches it stops at with the zero extensions of the loads removed        *)
(* (S2N_EDV_ZX_CONV) and the comparisons in their val or word forms.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EARLY_DATA_VALIDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_early_data_validate"; "plt_tls_get_addr"; "plt_strlen"];;

(* ------------------------------------------------------------------------- *)
(* The protocol of the connection: its length below 256 and its bytes as     *)
(* strlen needs them (as in s2n_alpn_send_proof.ml), and prefixes of the 256 *)
(* bytes as bytes and as a byte list.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_EDV_BYTE_MOD = prove
 (`!N k i. i < k
           ==> ((N MOD 2 EXP (8 * k)) DIV 2 EXP (8 * i)) MOD 256 =
               (N DIV 2 EXP (8 * i)) MOD 256`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP (8 * k) = 2 EXP (8 * i) * 2 EXP (8 * (k - i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD] THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_EDV_STRING = prove
 (`!ap. (?i. i < 256 /\ (ap DIV 2 EXP (8 * i)) MOD 256 = 0)
        ==> s2n_early_data_alpn_length_gcc13_O2 ap < 256 /\
            (!i. i < s2n_early_data_alpn_length_gcc13_O2 ap
                 ==> ~(((ap MOD 2 EXP
                          (8 * (s2n_early_data_alpn_length_gcc13_O2 ap + 1)))
                        DIV 2 EXP (8 * i)) MOD 256 = 0)) /\
            ((ap MOD 2 EXP (8 * (s2n_early_data_alpn_length_gcc13_O2 ap + 1)))
             DIV 2 EXP (8 * s2n_early_data_alpn_length_gcc13_O2 ap)) MOD 256 =
            0`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   `(?i:num. P i /\ Q i) ==> (?i. Q i)`)) THEN
  REWRITE_TAC[MINIMAL; GSYM s2n_early_data_alpn_length_gcc13_O2] THEN
  ABBREV_TAC `n = s2n_early_data_alpn_length_gcc13_O2 ap` THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ARITH_RULE `~(256 <= n) ==> n < 256`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[S2N_EDV_BYTE_MOD; ARITH_RULE `i < n ==> i < n + 1`];
    ASM_SIMP_TAC[S2N_EDV_BYTE_MOD; ARITH_RULE `n < n + 1`]]);;

let S2N_EDV_READ_PREFIX = prove
 (`!(a:int64) n N m s.
     read (memory :> bytes(a,n)) s = N /\ m <= n
     ==> read (memory :> bytes(a,m)) s = N MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN n m = m`]);;

let S2N_EDV_READ_PREFIX_BYTELIST = prove
 (`!(a:int64) n N m s.
     read (memory :> bytes(a,n)) s = N /\ m <= n
     ==> read (memory :> bytelist(a,m)) s = bytelist_of_num m N`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_BYTELIST_OF_NUM;
              NUM_OF_BYTELIST_OF_NUM] THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `m:num`; `s:armstate`]
    S2N_EDV_READ_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The zero extensions of the loads and comparisons: of the 16-bit index,    *)
(* of chains of zero extensions (as in                                       *)
(* s2n_server_hello_write_message_proof.ml), of bytes, the size of the       *)
(* PSK's protocol against n + 1, the three cases of the ALPN protocols, and  *)
(* s2n_constant_time_equals with the length n as a number below 256.         *)
(* ------------------------------------------------------------------------- *)

let S2N_EDV_ZX16 = prove
 (`!x:int16. val(word_zx(word_zx x:int64):int32) = val x`,
  GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:int16) MOD 2 EXP 32 = val x /\
                val(x:int16) MOD 2 EXP 64 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `val(x:int16) < 2 EXP 16` THEN ARITH_TAC);;

let S2N_EDV_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_EDV_ZX_CONV =
  SIMP_CONV[S2N_EDV_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_16;
            DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_EDV_ZX8_EQ = prove
 (`!x y:byte. (word_zx x:int32 = word_zx y) <=> x = y`,
  REWRITE_TAC[GSYM VAL_EQ] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!z:byte. val(word_zx z:int32) = val z`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_EDV_ZX16_EQ0 = prove
 (`!x:int16. word_zx x:int32 = word 0 <=> x = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  SUBGOAL_THEN `val(word_zx x:int32) = val(x:int16)` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN
    ARITH_TAC;
    REFL_TAC]);;

let S2N_EDV_WZX = prove
 (`!n. word_zx(word n:int64):int32 = word n`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_EDV_WORD_ZX_EQ = prove
 (`!x (psz:int32).
     x < 2 EXP 32 ==> (word x:int64 = word_zx psz <=> val psz = x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_ZX_GEN; DIMINDEX_64;
              DIMINDEX_32] THEN
  MP_TAC(ISPEC `psz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `x MOD 2 EXP 64 = x /\ val(psz:int32) MOD 2 EXP 32 = val psz /\
    val(psz:int32) MOD 2 EXP 64 = val psz`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    REPEAT(POP_ASSUM MP_TAC) THEN ARITH_TAC;
    ARITH_TAC]);;

let S2N_EDV_ALPN_CASES = prove
 (`!ap psz pdata pal n.
     s2n_early_data_alpn_length_gcc13_O2 ap = n
     ==> (s2n_early_data_alpn_ok_gcc13_O2 ap psz pdata pal <=>
          n = 0 /\ psz = word 0 \/ n = 0 /\ val psz = 1 \/
          ~(n = 0) /\ val psz = n + 1 /\ ~(pdata = word 0) /\
          pal = bytelist_of_num n ap)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_early_data_alpn_ok_gcc13_O2] THEN
  ASM_CASES_TAC `s2n_early_data_alpn_length_gcc13_O2 ap = 0` THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC TAUT);;

let S2N_EDV_CTE = prove
 (`!a b n la lb pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     n < 256
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_constant_time_equals) /\
               read X30 s = returnaddress /\
               read X0 s = a /\ read X1 s = b /\ read W2 s = word n /\
               read (memory :> bytelist(a,n)) s = la /\
               read (memory :> bytelist(b,n)) s = lb)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if n = 0 \/ ~(a = word 0) /\ ~(b = word 0) /\ la = lb
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `word n:int32`; `la:byte list`;
                `lb:byte list`; `pc:num`; `returnaddress:int64`]
         S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  SUBGOAL_THEN `val(word n:int32) = n /\ (word n:int32 = word 0 <=> n = 0)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `val(word n:int32) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ASM_REWRITE_TAC[GSYM VAL_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The tactics: the branches with their lemmas (S2N_EDV_PC_CONV_TAC removes  *)
(* the zero extensions first, S2N_EDV_PC_ADD_TAC also turns the sum n + 1 of *)
(* the code into word(n + 1)), the simulation with the callees for the       *)
(* length nt (n, or 0 when it is substituted), the start of a path with the  *)
(* facts about the bytes of the protocol at s0, and the NULL error paths.    *)
(* ------------------------------------------------------------------------- *)

let S2N_EDV_PC_LEMMAS =
  [WORD_ZX_ZX_32_64; VAL_EQ_0; S2N_EDV_ZX16; WORD_SUB_EQ_0; S2N_EDV_ZX8_EQ;
   S2N_EDV_ZX16_EQ0];;

let S2N_EDV_PC_CONV_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    CONV_TAC(LAND_CONV(RAND_CONV S2N_EDV_ZX_CONV)) THEN
    ASM_REWRITE_TAC S2N_EDV_PC_LEMMAS THEN DISCH_TAC);;

let S2N_EDV_PC_ADD_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    CONV_TAC(LAND_CONV(RAND_CONV S2N_EDV_ZX_CONV)) THEN
    REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM WORD_ADD] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_EDV_RUN_TAC nt =
  let ex = S2N_EARLY_DATA_VALIDATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let wreg2 k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (subst [s,`s:armstate`; nt,`n:num`]
                    `read W2 s = word n:int32`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[S2N_EDV_WZX];
      ALL_TAC] in
  let subs =
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_protocol_version",
    (fun k ->
      sim S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
       [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
        `pc:num`; `read X30 s`] k);
    layout "plt_strlen",
    (fun k ->
      ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
      ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
      S2N_CALL_TAC "strlen" ex
       [`word_add conn (word 2384):int64`; nt;
        subst [nt,`n:num`] `ap MOD 2 EXP (8 * (n + 1))`; `read X30 s`]
       (k + 4));
    layout "s2n_constant_time_equals",
    (fun k ->
      wreg2 k THEN
      sim S2N_EDV_CTE
       [`pdata:int64`; `word_add conn (word 2384):int64`; nt;
        `pal:byte list`; subst [nt,`n:num`] `bytelist_of_num n ap`;
        `pc:num`; `read X30 s`] k)] in
  S2N_RUN_TAC (ex, subs);;

let S2N_EDV_INIT_TAC nt =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`word_add conn (word 2384):int64`; `256`; `ap:num`;
                mk_binop `(+):num->num->num` nt `1`; `s0:armstate`]
          S2N_EDV_READ_PREFIX) THEN
  MP_TAC(SPECL [`word_add conn (word 2384):int64`; `256`; `ap:num`;
                nt; `s0:armstate`] S2N_EDV_READ_PREFIX_BYTELIST) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ARITH_TAC ORELSE (UNDISCH_TAC `n < 256` THEN ARITH_TAC); DISCH_TAC] THEN
  ANTS_TAC THENL
   [ARITH_TAC ORELSE (UNDISCH_TAC `n < 256` THEN ARITH_TAC); DISCH_TAC];;

let S2N_EDV_NULL_TAC =
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_EDV_RUN_TAC `n:num` THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let init = S2N_EDV_INIT_TAC `n:num` and init0 = S2N_EDV_INIT_TAC `0`
  and run = S2N_EDV_RUN_TAC `n:num` and run0 = S2N_EDV_RUN_TAC `0`
  and pc = S2N_PC_TAC S2N_EDV_PC_LEMMAS and pcz = S2N_EDV_PC_CONV_TAC
  and pca = S2N_EDV_PC_ADD_TAC
  and final = S2N_FINAL_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `secure:int64`; `psk:int64`;
    `widx:int16`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
    `ap:num`; `scs:int64`; `maxed:int32`; `pv:byte`; `cs:int64`;
    `pdata:int64`; `psz:int32`; `pal:byte list`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `slf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let strl,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "strlen" (REWRITE_RULE[s2n_alpns_strlen_contract] strl) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN final;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[s2n_early_data_ok_gcc13_O2] THEN
  ASM_CASES_TAC `secure:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL secure *)
    S2N_EDV_NULL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(secure:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `psk:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* No chosen PSK *)
    S2N_EDV_NULL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(psk:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The facts about the protocol of the connection and its length n *)
  STRIP_TAC THEN
  SUBGOAL_THEN `?i. i < 256 /\ (ap DIV 2 EXP (8 * i)) MOD 256 = 0`
   (STRIP_ASSUME_TAC o MATCH_MP S2N_EDV_STRING) THENL
   [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `n = s2n_early_data_alpn_length_gcc13_O2 ap` THEN
  SUBGOAL_THEN `~(word_add conn (word 2384):int64 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN
     `(val(conn:int64) + 2384) MOD 18446744073709551616 = val conn + 2384`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_early_data_alpn_length_gcc13_O2 ap = n`
    then REWRITE_TAC[MATCH_MP S2N_EDV_ALPN_CASES th] else NO_TAC) THEN
  (* The tests in order: the index of the PSK, the maximum size, the version *)
  (* and the cipher suite                                                   *)
  ASM_CASES_TAC `widx:int16 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    init THEN run THEN pcz THEN run THEN final] THEN
  ASM_CASES_TAC `maxed:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [init THEN run THEN final;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `pv:byte = s2n_connection_protocol_version_gcc13_O2 actual mode cv sv` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    init THEN run THEN pc THEN run THEN pcz THEN run THEN final] THEN
  ASM_CASES_TAC `cs:int64 = scs` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    init THEN run THEN pc THEN run THEN pcz THEN run THEN pc THEN run THEN
    final] THEN
  (* The ALPN protocols: an empty protocol of the connection, ... *)
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 0`)) THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `psz:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [init0 THEN run0 THEN pc THEN run0 THEN pcz THEN run0 THEN final;
      ALL_TAC] THEN
    ASM_CASES_TAC `val(psz:int32) = 1` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `word_zx (psz:int32):int64 = word(0 + 1)` ASSUME_TAC THENL
       [REWRITE_TAC[word_zx] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      init0 THEN run0 THEN pc THEN run0 THEN pcz THEN run0 THEN final;
      MP_TAC(SPECL [`1`; `psz:int32`] S2N_EDV_WORD_ZX_EQ) THEN
      CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      init0 THEN run0 THEN pc THEN run0 THEN pcz THEN run0 THEN pc THEN
      run0 THEN pcz THEN run0 THEN final];
    (* ... and one that is not empty *)
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~(word n:int64 = word 0) /\ ~(val(word n:int64) = 0) /\
      n + 1 < 2 EXP 32`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `val(psz:int32) = n + 1` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n + 1`; `psz:int32`] S2N_EDV_WORD_ZX_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [ASM_CASES_TAC `~(pdata:int64 = word 0) /\ pal = bytelist_of_num n ap`
      THEN ASM_REWRITE_TAC[] THEN
      init THEN run THEN pc THEN run THEN pcz THEN run THEN pca THEN run THEN
      final;
      init THEN run THEN pc THEN run THEN pcz THEN run THEN pca THEN run THEN
      final]]);;
