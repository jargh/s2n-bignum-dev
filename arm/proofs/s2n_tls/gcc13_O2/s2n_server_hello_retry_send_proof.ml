(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_hello_retry_send_spec.ml: the error    *)
(* report for a NULL connection; otherwise the copy of the random of the     *)
(* HelloRetryRequest with s2n_ensure_memmove_trace, the fields with          *)
(* s2n_server_hello_write_message (and its errors), the extensions and the   *)
(* transcript with their contracts (and their errors), and the stores that   *)
(* clear the bitmap of the requests received and the two flags.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SHRS_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_hello_retry_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas (as in s2n_server_hello_send_proof.ml): the bytes of a list as two *)
(* parts, addresses that are not NULL, the length of a ServerHello, and the  *)
(* end of a path with the values of the variables abbreviated for the frame. *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRS_APPEND = prove
 (`!m (a:int64) n s.
     read (memory :> bytelist(a,m + n)) s =
     APPEND (read (memory :> bytelist(a,m)) s)
            (read (memory :> bytelist(word_add a (word m),n)) s)`,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
              APPEND; WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1; ADD_SYM]);;

let S2N_SHRS_PC_NONZERO = prove
 (`!pc k. aligned 4096 (word pc:int64) /\ ~(k MOD 4096 = 0)
          ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned; GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `\n. n MOD 4096`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. (n MOD 2 EXP 64) MOD 4096 = n MOD 4096`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
    REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`; MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `pc:num`)) (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL] THEN ASM_REWRITE_TAC[]);;

let S2N_SHRS_FIELD_NONZERO = prove
 (`!(a:int64) k n. ~(val a = 0) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN
   `k MOD 2 EXP 64 = k /\ (val(a:int64) + k) MOD 2 EXP 64 = val a + k`
  (fun th -> REWRITE_TAC[th]) THEN
  TRY(CONJ_TAC THEN MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC);;

let S2N_SHRS_BYTELIST_LENGTH = prove
 (`!(a:int64) k s. LENGTH(read (memory :> bytelist(a,k)) s) = k`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SHRS_TLS_U16_NUM = prove
 (`!l:byte list. LENGTH l = 2 ==> tls_u16 (word(tls_num l)) = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_u16] THEN
  SUBGOAL_THEN `val(word(tls_num l):int16) = tls_num l` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `l:byte list` TLS_NUM_BOUND) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[TLS_UINT_TLS_NUM]]);;

let S2N_SHRS_LENGTH_SH = prove
 (`!v r s c m e.
     LENGTH r = 32
     ==> LENGTH(tls_server_hello (ServerHello v r s c m e)) =
         38 + LENGTH s + LENGTH(tls_option tls_extensions e)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_server_hello; ITLIST; APPEND_NIL; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR; LENGTH] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_SHRS_MAX2 = prove
 (`!h a x. MAX (MAX h a) (a + x) = MAX h (a + x)`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

let S2N_SHRS_OPT_LE = prove
 (`!es. LENGTH(tls_option tls_extensions (s2n_server_extensions_gcc13_O2 es))
        <= LENGTH(tls_extensions es)`,
  GEN_TAC THEN REWRITE_TAC[s2n_server_extensions_gcc13_O2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[tls_option; LENGTH; LE_0; LE_REFL]);;

let S2N_SHRS_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32` || ty = `:byte`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_SHRS_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN S2N_SHRS_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_SHRS_WREG_TAC reg k v =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  SUBGOAL_THEN (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->
                                          int32`,[reg; s]),v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;


(* The theorem of s2n_ensure_memmove_trace for 32 bytes, and the random of  *)
(* a HelloRetryRequest as bytes                                              *)

let S2N_SHRS_MEMMOVE32 =
  let th = SPECL [`dst:int64`; `src:int64`; `word 32:int64`]
            S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV `val(word 32:int64)` in
  GENL [`dst:int64`; `src:int64`] (REWRITE_RULE[vth] th);;

let S2N_SHRS_HRR_LENGTH =
  (REWRITE_CONV[tls_hello_retry_request_random] THENC LENGTH_CONV)
  `LENGTH tls_hello_retry_request_random`;;

(* The bitmap of 3 bytes from a store of 2 bytes and a store of 1 byte, and *)
(* the flags cleared                                                         *)

let S2N_SHRS_BYTES3 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word 0 /\
     read (memory :> bytes8(word_add a (word 2))) s = word 0
     ==> read (memory :> bytes(a,3)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `3 = 2 + 1`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE] THEN
  REWRITE_TAC[bytes16; bytes8; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_16; DIMINDEX_8] THEN
  SIMP_TAC[READ_BYTES_BOUND; ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`;
           ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; MOD_LT] THEN
  ARITH_TAC);;

let S2N_SHRS_AND254 = prove
 (`!x:byte. word_zx(word_and (word_zx x:int32) (word 4294967294)):byte =
            word_and x (word 254) /\
            word_zx(word_and (word_zx x:int32) (word 4294967279)):byte =
            word_and x (word 239)`,
  GEN_TAC THEN CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* Chains of zero extensions (as in s2n_server_hello_write_message_proof.ml) *)
(* and the flags stored, in the form of the statement                       *)

let S2N_SHRS_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SHRS_ZX_CONV =
  SIMP_CONV[S2N_SHRS_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_SHRS_FLAGS_TAC =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       (can (find_term ((=) `word_add conn (word 2056):int64`)) (lhand c) ||
        can (find_term ((=) `word_add conn (word 3586):int64`)) (lhand c)) &&
       not (is_var(rand c))
    then CONV_RULE(RAND_CONV S2N_SHRS_ZX_CONV THENC
                   REWRITE_CONV[S2N_SHRS_AND254]) th
    else th);;

(* ------------------------------------------------------------------------- *)
(* The proof: the error report for a NULL connection; otherwise, for a NULL  *)
(* secure and not, the copy of the random, and the calls with their errors.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SHRS_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and mm32 = sim S2N_SHRS_MEMMOVE32
  and wmsg = sim
    S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let rest = [`bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`;
              `fl:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
              `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let wcall secure cs c =
    wmsg ([`conn:int64`; secure; cs; `av:byte`; `sidlen:byte`;
           `sid:byte list`; `tls_hello_retry_request_random`; c] @ rest) 15
  and errexit k = ARM_STEPS_TAC ex ((k + 1)--(k + 6)) THEN S2N_SHRS_FINAL_TAC
  and a = `val(wc:int32) + 38 + val(sidlen:byte)` in
  let extcall =
    USE_THEN "ext" (fun th -> sim th
     [`bdata:int64`; `bsize:int32`; `rc:int32`;
      mk_comb(`word:num->int32`,a);
      mk_comb(`word:num->int32`,
              list_mk_comb(`MAX`,[`val(hwm:int32)`; a]));
      `fl:byte`; `read X30 s`; `read SP s`] 20)
  and trcall =
    USE_THEN "tr" (fun th -> sim th [`read X30 s`; `read SP s`] 24) in
  let usefact t =
    FIRST_X_ASSUM(fun th -> if concl th = t
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) in
  (* The copy of the random, up to the call of the fields                  *)
  let random =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `val(sidlen:byte) < 256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `sidlen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(sid:byte list) = val(sidlen:byte)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `sid:byte list`
        then MP_TAC th THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
             SIMP_TAC[] THEN NO_TAC
        else NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN `~(word_add conn (word 1506):int64 = word 0) /\
                  ~(val(word_add conn (word 1506):int64) = 0)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_EQ_0] THEN MATCH_MP_TAC S2N_SHRS_FIELD_NONZERO THEN
      EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(word_add (word pc) (word 1146960):int64 = word 0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN MATCH_MP_TAC S2N_SHRS_PC_NONZERO THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--4) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (5--10) THEN
    mm32 [`word_add conn (word 1506):int64`;
          `word_add (word pc) (word 1146960):int64`;
          `num_of_bytelist tls_hello_retry_request_random`; `pc:num`;
          `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
          `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 11 THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         rand(concl th) = `num_of_bytelist tls_hello_retry_request_random` &&
         can (find_term ((=) `word_add conn (word 1506):int64`))
             (lhand(concl th))
      then ASSUME_TAC
             (ONCE_REWRITE_RULE[GSYM(SPEC_ALL READ_BYTELIST_EQ_BYTES)]
               (CONJ (S2N_SHRS_HRR_LENGTH) th))
      else NO_TAC) THEN
    ARM_STEPS_TAC ex (12--14) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `secure:int64`; `cs:int64`; `av:byte`;
    `sidlen:byte`; `sid:byte list`; `c:int16`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `es:tls_exts`;
    `err:num`; `ok:bool`; `e:num`; `chr:byte`; `chp:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `hr:int64`;
    `hl:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let extc,rest = CONJ_PAIR rest in
    let trc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    LABEL_TAC "ext"
     (REWRITE_RULE[s2n_server_hello_send_extensions_contract_gcc13_O2]
       extc) THEN
    LABEL_TAC "tr"
     (REWRITE_RULE[s2n_server_hello_retry_send_transcript_contract_gcc13_O2]
       trc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL connection: the error report *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ASM_CASES_TAC `secure:int64 = word 0` THENL
   [(* A NULL secure: the error of s2n_server_hello_write_message, with   *)
    (* the cipher suite as a ghost (it is not read)                       *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN random THEN
    SUBGOAL_THEN
     `?c0:int16.
        read (memory :> bytelist(word_add (read (memory :> bytes64 (word 0))
                                            s14) (word 24),2)) s14 =
        tls_u16 c0`
    (X_CHOOSE_TAC `c0:int16`) THENL
     [EXISTS_TAC `word(tls_num(read (memory :> bytelist(word_add
        (read (memory :> bytes64 (word 0)) s14) (word 24),2)) s14)):int16`
      THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_SHRS_TLS_U16_NUM THEN
      REWRITE_TAC[S2N_SHRS_BYTELIST_LENGTH];
      ALL_TAC] THEN
    wcall `word 0:int64` `read (memory :> bytes64 (word 0)) s` `c0:int16`
    THEN errexit 15;
    ALL_TAC] THEN
  (* A secure that is not NULL *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(secure:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32) /\
                (val bsize < val wc + 38 + val(sidlen:byte)
                 ==> ~bit 1 (fl:byte))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `val(wc:int32) <= val(hwm:int32)` THEN
      UNDISCH_TAC `val(hwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)`
      THEN ARITH_TAC];
    ALL_TAC] THEN
  random THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THENL
   [(* The 2 bytes of the version do not fit *)
    SUBGOAL_THEN `val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN ARITH_TAC;
      ALL_TAC] THEN
    wcall `secure:int64` `cs:int64` `c:int16` THEN errexit 15;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `bdata:int64 = word 0`)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)`
  THENL
   [(* The fields do not fit *)
    wcall `secure:int64` `cs:int64` `c:int16` THEN errexit 15;
    ALL_TAC] THEN
  (* The fields are written: the facts for the contract of the extensions *)
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  let fact t ths =
    SUBGOAL_THEN (subst [a,`a:num`] t) ASSUME_TAC THENL
     [TRY(REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT) THEN
      MAP_EVERY (fun u -> UNDISCH_TAC u) ths THEN ARITH_TAC;
      ALL_TAC] in
  let nfit = `~(val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte))`
  and hb = `val(hwm:int32) <= val(bsize:int32)`
  and bb = `val(bsize:int32) < 2 EXP 32` in
  fact `val(word a:int32) = a` [nfit; bb] THEN
  fact `val(rc:int32) <= a` [`val(rc:int32) <= val(wc:int32)`] THEN
  fact `a <= MAX (val(hwm:int32)) a` [] THEN
  fact `val(word(MAX (val(hwm:int32)) a):int32) = MAX (val hwm) a`
   [nfit; hb; bb] THEN
  fact `MAX (val(hwm:int32)) a <= val(bsize:int32)` [nfit; hb] THEN
  SUBGOAL_THEN (subst [a,`a:num`]
    `val(bsize:int32) < a + LENGTH(tls_extensions es) ==> ~bit 1 (fl:byte)`)
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_imp(concl th) &&
      can (find_term (fun t -> t = `LENGTH(tls_extensions es)`))
          (lhand(concl th)))) THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  wcall `secure:int64` `cs:int64` `c:int16` THEN
  ARM_STEPS_TAC ex (16--19) THEN
  ASM_CASES_TAC (subst [a,`a:num`]
    `val(bsize:int32) < a + LENGTH(tls_extensions es)`) THENL
   [(* The extensions do not fit: the error of the contract *)
    SUBGOAL_THEN `~bit 1 (fl:byte) /\
                  val(bsize:int32) <
                  val(wc:int32) + 38 + val(sidlen:byte) +
                  LENGTH(tls_extensions es)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
          can (find_term (fun t -> t = `LENGTH(tls_extensions es)`))
              (lhand(concl th)))) THEN FIRST_ASSUM ACCEPT_TAC;
        POP_ASSUM MP_TAC THEN ARITH_TAC];
      ALL_TAC] THEN
    extcall THEN
    usefact (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,a)),a))
    THEN errexit 20;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [a,`a:num`]
     `~(val(bsize:int32) <
        val(wc:int32) + 38 + val(sidlen:byte) + LENGTH(tls_extensions es)) /\
      a + LENGTH(tls_option tls_extensions
                  (s2n_server_extensions_gcc13_O2 es)) <= val bsize`)
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `es:tls_exts` S2N_SHRS_OPT_LE) THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  extcall THEN ARM_STEPS_TAC ex (21--23) THEN
  ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    (* The transcript fails *)
    trcall THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[WREG_EXPAND_CLAUSES;
      READ_COMPONENT_COMPOSE; READ_ZEROTOP_32] o
      check (fun th -> is_comb(concl th) &&
               fst(strip_comb(concl th)) = `bit:num->int32->bool`)) THEN
    usefact (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,a)),a))
    THEN errexit 24] THEN
  (* The transcript succeeds: the stores of the flags and the return       *)
  trcall THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[WREG_EXPAND_CLAUSES;
    READ_COMPONENT_COMPOSE; READ_ZEROTOP_32] o
    check (fun th -> concl th = `read W0 s24 = word 0`)) THEN
  ARM_STEPS_TAC ex (25--37) THEN S2N_SHRS_FLAGS_TAC THEN
  usefact (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,a)),a))
  THEN
  usefact (mk_eq(mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,
              list_mk_comb(`MAX`,[`val(hwm:int32)`; a]))),
            list_mk_comb(`MAX`,[`val(hwm:int32)`; a]))) THEN
  MP_TAC(SPECL [`38 + val(sidlen:byte)`;
                `word_add bdata (word(val(wc:int32))):int64`;
                `LENGTH(tls_option tls_extensions
                         (s2n_server_extensions_gcc13_O2 es))`;
                `s37:armstate`] S2N_SHRS_APPEND) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[GSYM S2N_SERVER_HELLO_WRITE_MESSAGE_TLS_SERVER_HELLO] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`word_add conn (word 83):int64`; `s37:armstate`]
    S2N_SHRS_BYTES3) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; S2N_SHRS_MAX2; GSYM ADD_ASSOC])
  THEN
  ASM_SIMP_TAC[S2N_SHRS_LENGTH_SH; S2N_SHRS_HRR_LENGTH] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN
  S2N_SHRS_FINAL_TAC);;
