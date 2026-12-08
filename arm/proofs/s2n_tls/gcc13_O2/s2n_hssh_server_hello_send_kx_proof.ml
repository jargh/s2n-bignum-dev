(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hssh_server_hello_send_kx_spec.ml: the        *)
(* statement of s2n_server_hello_send with the key-carrying contracts of the *)
(* send callbacks of the extension list and what the handler contract of the *)
(* lift needs of AWS-LC's region. It is the proof of                         *)
(* S2N_SERVER_HELLO_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT of                *)
(* s2n_server_hello_send_proof.ml (its helpers are copied here with the      *)
(* prefixes S2N_SHJ_ and S2N_SHJA_), with:                                   *)
(*  - the contents m of AWS-LC's region at the start, and the contents m1 of *)
(*    the region after the random generator (the ghost of the state at       *)
(*    0x8763c where the two parts meet), with rko m1 = rko m from the        *)
(*    contract of the generator, which keeps the decoder rko;                *)
(*  - the call of s2n_server_extensions_send through its theorem with the    *)
(*    key-carrying contracts (s2n_server_extensions_send_jgen_spec.ml) at    *)
(*    the region m1, whose outcome has the chained relation                  *)
(*    s2n_elsj_gcc13_O2                                                      *)
(*    from the kex_params of the start and m1 to those at the end, and the   *)
(*    keeping of the decoder kko of the region. The relation, read at the    *)
(*    state after the call, is named as a fact about the kex_params and the  *)
(*    region after it, carried across the steps (the rest of the function    *)
(*    does not write them) to the end.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_server_hello_send_kx_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_jgen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SHJ_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_hello_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: parts of a region of memory, a copy of 24 bytes, the bytes of a   *)
(* list as two parts, addresses that are not NULL, and the bytes of the      *)
(* downgrade protection in the image.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJ_READ_SUB = prove
 (`!(a:int64) n k m s.
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_SHJ_READ_BYTESN = prove
 (`(!(a:int64) s.
      read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s))`,
  REWRITE_TAC[bytes64; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read]);;

let S2N_SHJ_COPY24 = prove
 (`!(a:int64) b s.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_SHJ_READ_BYTESN] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  SIMP_TAC[S2N_SHJ_READ_SUB; ARITH_RULE `0 + 8 <= 24`;
           ARITH_RULE `8 + 4 <= 24`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHJ_APPEND = prove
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

let S2N_SHJ_STACK_NONZERO = prove
 (`!sp:int64 k. aligned 16 sp /\ ~(k MOD 16 = 0) /\ k < 2 EXP 64
                ==> ~(word_sub sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_SUB_EQ_0] THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `aligned 16 (word k:int64)` THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64; DIVIDES_MOD] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_SHJ_PC_NONZERO = prove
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

let S2N_SHJ_FIELD_NONZERO = prove
 (`!(a:int64) k n. ~(val a = 0) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN
   `k MOD 2 EXP 64 = k /\ (val(a:int64) + k) MOD 2 EXP 64 = val a + k`
  (fun th -> REWRITE_TAC[th]) THEN
  TRY(CONJ_TAC THEN MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC);;

(* The 8 bytes of a table of the downgrade protection in the image, at the  *)
(* offset k, as the number of the bytes l of its definition                 *)

let S2N_SHJ_DOWNGRADE_RULE chunk def =
  let th1 = REWRITE_RULE
   [s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk; bytes_loaded;
    READ_BYTELIST_EQ_BYTES]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV) th1 in
  let l = rand(rand(rand(concl th2))) in
  let dth = SYM def in
  if rand(concl def) <> l then failwith "S2N_SHJ_DOWNGRADE_RULE" else
  GEN_ALL(REWRITE_RULE[dth] th2);;

let S2N_SHJ_DOWNGRADE12 =
  S2N_SHJ_DOWNGRADE_RULE "rodata_tls12_downgrade_protection_bytes"
   s2n_server_hello_downgrade_tls12_gcc13_O2;;

let S2N_SHJ_DOWNGRADE11 =
  S2N_SHJ_DOWNGRADE_RULE "rodata_tls11_downgrade_protection_bytes"
   s2n_server_hello_downgrade_tls11_gcc13_O2;;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it, with   *)
(* b more instructions between the two calls of __tls_get_addr and d more    *)
(* before the call of s2n_calculate_stacktrace: the 28 + b + d steps from    *)
(* the ADRP at step k up to the return of s2n_calculate_stacktrace.          *)

let S2N_SHJ_ERROR_TAC (ex,cstac) b d k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 2)) THEN S2N_PLT_TAC ex (k + 2) THEN
  S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] (k + 7) THEN
  ARM_STEPS_TAC ex ((k + 8)--(k + 13 + b)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [k + 14 + b] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 15 + b)--(k + 16 + b)) THEN
  S2N_PLT_TAC ex (k + 16 + b) THEN
  S2N_CALL_TAC "tls_errno" ex [`read X30 s`] (k + 21 + b) THEN
  ARM_STEPS_TAC ex ((k + 22 + b)--(k + 26 + b + d)) THEN
  cstac [`pc:num`; `read X30 s`] (k + 27 + b + d);;

(* The byte av zero-extended to 64 bits and truncated to 32, the condition   *)
(* HI after CMP w0, #33 for the zero-extended byte, and stack addresses      *)
(* that are not NULL                                                         *)

let S2N_SHJ_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 64 = val x /\
                val(x:byte) MOD 2 EXP 32 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SHJ_HI_RULE k =
  let kt = mk_small_numeral k in
  let tm = subst [kt,`k:num`]
   `!av:byte.
      (&(val(word_zx av:int32)) - &k:int =
       &(val(word_sub (word_zx av:int32) (word k))) /\
       ~(val(word_sub (word_zx av:int32) (word k)) = 0)) <=>
      k < val av` in
  prove(tm,
    GEN_TAC THEN
    MP_TAC(GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
      (ISPECL [`a:int32`; mk_comb(`word:num->int32`,kt)]
         S2N_WORD_HI_LEMMA))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
    MP_TAC(ISPEC `av:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    DISCH_TAC THEN SUBGOAL_THEN `val(av:byte) MOD 2 EXP 32 = val av`
    SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_SHJ_HI33 = S2N_SHJ_HI_RULE 33;;
let S2N_SHJ_HI32 = S2N_SHJ_HI_RULE 32;;

let S2N_SHJ_EQ33 = prove
 (`!av:byte. val(word_sub (word_zx av:int32) (word 33)) = 0 <=> val av = 33`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(ISPEC `av:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN SUBGOAL_THEN `val(av:byte) MOD 2 EXP 32 = val av`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SHJ_STACK_NONZERO_BOUND = prove
 (`!sp:int64 k. k < val sp ==> ~(word_sub sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_SUB_EQ_0] THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; NOT_LT] THEN ARITH_TAC);;

let S2N_SHJ_SPNZ k =
  let t = subst [mk_small_numeral k,`k:num`]
   `~(word_add (word_sub stackpointer (word 144)) (word k):int64 = word 0)` in
  let e = subst [mk_small_numeral k,`k:num`; mk_small_numeral(144 - k),`j:num`]
   `word_add (word_sub (stackpointer:int64) (word 144)) (word k) =
    word_sub stackpointer (word j)` in
  SUBGOAL_THEN t ASSUME_TAC THENL
   [REWRITE_TAC[WORD_RULE e] THEN
    MATCH_MP_TAC S2N_SHJ_STACK_NONZERO_BOUND THEN
    UNDISCH_TAC `65888 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC];;

(* The 24 bytes of the blob copied into the stuffer, as fields             *)

let S2N_SHJ_CHAIN_TAC =
  let is_read t = match t with
      Comb(Comb(Const("read",_),_),_) -> true | _ -> false in
  let is_copy th =
    let c = concl th in is_eq c && is_read(rand c) in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_copy th then
      FIRST_ASSUM(fun th2 ->
        if is_eq(concl th2) && lhand(concl th2) = rand(concl th) &&
           not(is_read(rand(concl th2)))
        then ASSUME_TAC(TRANS th th2) else NO_TAC)
    else NO_TAC));;

let S2N_SHJ_COPY24_TAC =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
              DEPTH_CONV NUM_ADD_CONV) o
    MATCH_MP S2N_SHJ_COPY24 o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    can (find_term ((=) `24`)) (rand(concl th)))) THEN
  S2N_SHJ_CHAIN_TAC;;

(* The theorem of s2n_stuffer_raw_write for 32 bytes from the start of a     *)
(* stuffer on a blob of 32 bytes                                             *)

let S2N_SHJ_VAL32 = prove
 (`val(word 32:int32) = 32 /\ val(word 0:int32) = 0`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_SHJ_RAW_WRITE32 =
  let th = SPECL [`stuffer:int64`; `word 32:int32`; `bdata:int64`;
                  `word 32:int32`; `word 0:int32`; `word 0:int32`]
            S2N_STUFFER_RAW_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `bdata:int64`]
   (REWRITE_RULE[S2N_SHJ_VAL32; WORD_ADD_0; ADD_CLAUSES; LT_REFL; LE_0;
                 ARITH_RULE `MAX 0 32 = 32`] th);;

(* The theorem of s2n_ensure_memmove_trace for 8 bytes                       *)

let S2N_SHJ_MEMMOVE8 =
  let th = SPECL [`dst:int64`; `src:int64`; `word 8:int64`]
            S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV `val(word 8:int64)` in
  GENL [`dst:int64`; `src:int64`] (REWRITE_RULE[vth] th);;

(* The random as its first 24 bytes and its last 8                           *)

let S2N_SHJ_BYTELIST_LENGTH = prove
 (`!(a:int64) k s. LENGTH(read (memory :> bytelist(a,k)) s) = k`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SHJ_SPLIT24 = prove
 (`!(a:int64) s l.
     read (memory :> bytelist(a,32)) s = l
     ==> read (memory :> bytelist(a,24)) s = SUB_LIST(0,24) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `32 = 24 + 8`; S2N_SHJ_APPEND] THEN
  SIMP_TAC[SUB_LIST_APPEND_LEFT; S2N_SHJ_BYTELIST_LENGTH; LE_REFL] THEN
  MESON_TAC[SUB_LIST_LENGTH; S2N_SHJ_BYTELIST_LENGTH]);;

let S2N_SHJ_JOIN32 = prove
 (`!(a:int64) s l d.
     read (memory :> bytelist(a,24)) s = l /\
     read (memory :> bytes(word_add a (word 24),8)) s = num_of_bytelist d /\
     LENGTH d = 8
     ==> read (memory :> bytelist(a,32)) s = APPEND l d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `32 = 24 + 8`; S2N_SHJ_APPEND] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SHJ_DOWNGRADE_LENGTH = prove
 (`LENGTH s2n_server_hello_downgrade_tls12_gcc13_O2 = 8 /\
   LENGTH s2n_server_hello_downgrade_tls11_gcc13_O2 = 8`,
  REWRITE_TAC[s2n_server_hello_downgrade_tls12_gcc13_O2;
              s2n_server_hello_downgrade_tls11_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The connection at the call of s2n_server_extensions_send: its parts below *)
(* the server random, between it and the fields of handshake.io and above    *)
(* those, from its bytes cc at the start, the random and the fields.         *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJ_READ_PART = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_extension_send_bytes_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SHJ_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SHJ_FIELDS9 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,9)) s =
     val(read (memory :> bytes32 a) s) +
     2 EXP 32 * val(read (memory :> bytes32(word_add a (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes8(word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SHJ_VAL_BYTES] THEN
  REWRITE_TAC[ARITH_RULE `9 = 4 + 4 + 1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_SHJ_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_extension_send_bytes_gcc13_O2 y p (k + m) =
     s2n_extension_send_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_extension_send_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; LEFT_ADD_DISTRIB;
              EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_SHJ_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_extension_send_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_extension_send_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1;
           MOD_LT]);;

let S2N_SHJ_READ_SPLIT = prove
 (`!(a:int64) y p k m s.
     read (memory :> bytes(word_add a (word p),k)) s =
     s2n_extension_send_bytes_gcc13_O2 y p k /\
     read (memory :> bytes(word_add a (word(p + k)),m)) s =
     s2n_extension_send_bytes_gcc13_O2 y (p + k) m
     ==> read (memory :> bytes(word_add a (word p),k + m)) s =
         s2n_extension_send_bytes_gcc13_O2 y p (k + m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_SHJ_BYTES_SPLIT]);;

let S2N_SHJ_PUT_BOUND = prove
 (`!x k l v n.
     x < 2 EXP (8 * n) /\ k + l <= n
     ==> s2n_extension_send_put_gcc13_O2 x k l v < 2 EXP (8 * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP (8 * n) = 2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l)))`
  (fun th -> SUBST1_TAC th THEN
             UNDISCH_TAC `x < 2 EXP (8 * n)` THEN SUBST1_TAC th) THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `x:num`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`;
                `s2n_extension_send_put_gcc13_O2 x k l v`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_EXTENSION_SEND_PUT_PARTS] THEN
  MESON_TAC[]);;

let S2N_SHJ_CONN_JOIN = prove
 (`!(conn:int64) y s.
     y < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,1506)) s =
     s2n_extension_send_bytes_gcc13_O2 y 0 1506 /\
     read (memory :> bytes(word_add conn (word 1506),32)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1506 32 /\
     read (memory :> bytes(word_add conn (word 1538),362)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1538 362 /\
     read (memory :> bytes(word_add conn (word 1900),9)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1900 9 /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     s2n_extension_send_bytes_gcc13_O2 y 1909 2371
     ==> read (memory :> bytes(conn,4280)) s = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP S2N_SHJ_BYTES_ALL th)]) THEN
  REWRITE_TAC[ARITH_RULE `4280 = 1506 + 32 + 362 + 9 + 2371`] THEN
  REWRITE_TAC[S2N_SHJ_BYTES_SPLIT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHJ_BYTES_CONV =
  SIMP_CONV[S2N_EXTENSION_SEND_IO_BYTES; S2N_EXTENSION_SEND_PUT_BYTES;
            s2n_server_hello_send_conn_gcc13_O2; ARITH];;

let S2N_SHJ_FIELDS_BOUND = prove
 (`!(w:int32) (h:int32) (f:byte).
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f < 2 EXP (8 * 9)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`w:int32`; `h:int32`; `f:byte`] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* The kex_params put back into the bytes of the connection (as             *)
(* s2n_esg_conn_gcc13_O2 does) change nothing                                *)

let S2N_SHJ_PUT_SAME = prove
 (`!x k l. s2n_extension_send_put_gcc13_O2 x k l
             (s2n_extension_send_bytes_gcc13_O2 x k l) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_put_gcc13_O2;
              s2n_extension_send_bytes_gcc13_O2; MOD_MOD_REFL] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; GSYM DIV_DIV] THEN
  REWRITE_TAC[GSYM MULT_ASSOC; GSYM ADD_ASSOC; GSYM LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] (CONJUNCT2 DIVISION_SIMP)] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[DIVISION_SIMP]);;

let S2N_SHJ_ESG_CONN = prove
 (`!cc r (w:int32) (h:int32) (f:byte).
     s2n_esg_conn_gcc13_O2 T (s2n_server_hello_send_conn_gcc13_O2 cc r)
      (s2n_extension_send_bytes_gcc13_O2 cc 592 440) w h f =
     s2n_extension_send_io_gcc13_O2 T
      (s2n_server_hello_send_conn_gcc13_O2 cc r) w h f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_esg_conn_gcc13_O2] THEN
  SUBGOAL_THEN
   `s2n_extension_send_bytes_gcc13_O2 cc 592 440 =
    s2n_extension_send_bytes_gcc13_O2
     (s2n_server_hello_send_conn_gcc13_O2 cc r) 592 440`
  SUBST1_TAC THENL
   [REWRITE_TAC[s2n_server_hello_send_conn_gcc13_O2] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(CONJUNCT1 S2N_EXTENSION_SEND_PUT_BYTES) THEN ARITH_TAC;
    REWRITE_TAC[S2N_SHJ_PUT_SAME]]);;

(* ------------------------------------------------------------------------- *)
(* The constant data of the list of extension types as a predicate of the    *)
(* state (a1 and a2 are the addresses of the pointer to the array and of the *)
(* count in its entry), with the table of the ids, and its preservation by   *)
(* the frame of the function (the simulation drops these quantified facts at *)
(* the first store), as in s2n_server_extensions_send_proof.ml.              *)
(* ------------------------------------------------------------------------- *)

let s2n_shj_data_gcc13_O2 = new_definition
 `s2n_shj_data_gcc13_O2 (pc:num) (a1:int64) (a2:int64) (arr:int64) (n:num)
     (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
     (sendf:num->int64) (shouldf:num->int64) (s:armstate) <=>
    read (memory :> bytes64 a1) s = arr /\
    read (memory :> bytes8 a2) s = word n /\
    (!i. i < 60
         ==> read (memory :> bytes8
                    (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i))) /\
    (!j. j < n
         ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
             tys j /\
             read (memory :> bytes16(tys j)) s = iana j /\
             read (memory :> bytes8(word_add (tys j)
                    (word s2n_extension_type__is_response))) s = resp j /\
             read (memory :> bytes16(word_add (tys j)
                    (word s2n_extension_type__minimum_version))) s = minv j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__send))) s = sendf j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__should_send))) s = shouldf j)`;;

let s2n_shj_frame_gcc13_O2 = new_definition
 `s2n_shj_frame_gcc13_O2 (stackpointer:int64) (conn:int64) (bdata:int64)
                         (bsize:int32) (wc:int32) (ka:int64) (kl:num)
                         (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65888),65888);
              memory :> bytes(word_add conn (word 1506),32);
              memory :> bytes(word_add conn (word 165),1);
              memory :> bytes(word_add bdata (word(val wc)),
                              val bsize - val wc);
              memory :> bytes(word_add conn (word 1896),13);
              memory :> bytes(word_add conn (word 80),3);
              memory :> bytes(ka,kl);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_SHJ_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SHJ_DATA_PRESERVED = prove
 (`!pc a1 a2 arr n tys iana resp minv sendf shouldf stackpointer conn bdata
    bsize wc ka kl tlsb.
     val wc <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (a1,8))
         [word_sub stackpointer (word 65888),65888; conn,s2n_connection_size;
          bdata,val bsize; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (a2,1))
         [word_sub stackpointer (word 65888),65888; conn,s2n_connection_size;
          bdata,val bsize; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 65888),65888; conn,s2n_connection_size;
          bdata,val bsize; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 65888),65888; conn,s2n_connection_size;
          bdata,val bsize; ka,kl; tlsb,libs2n_tls_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 65888),65888;
                conn,s2n_connection_size; bdata,val bsize; ka,kl;
                tlsb,libs2n_tls_size])
     ==> !s s'.
           s2n_shj_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
            shouldf s /\
           s2n_shj_frame_gcc13_O2 stackpointer conn bdata bsize wc ka kl tlsb
            s s'
           ==> s2n_shj_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
                shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_shj_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_shj_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_SHJ_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_SHJ_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_SHJ_READ_FRAME_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (tys:num->int64) j` THEN
    S2N_SHJ_READ_FRAME_TAC THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The tactics of utils/alloc_call.ml for the call of                        *)
(* s2n_server_extensions_send and the frame of the function (copies of those *)
(* of s2n_server_extensions_send_proof.ml).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJA_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SHJA_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_SHJA_CONTAINED_SUB THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c)))) THEN
             ARITH_TAC
         | _ ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC)
    | _ -> failwith "S2N_SHJA_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)

let S2N_SHJA_CONTAINED_DATA = prove
 (`!(a:int64) w k n b.
     w + k + n <= b
     ==> contained (word_add a (word(w + k)),n) (word_add a (word w),b - w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add a (word(w + k))) (word_add a (word w)):int64 =
    word k`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_SHJA_CONTAINED_DATA_TAC =
  MATCH_MP_TAC S2N_SHJA_CONTAINED_DATA THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      is_binary "<=" c && rand c = `val(bsize:int32)` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

(* A region at an offset from a base inside one at a smaller offset from the *)
(* same base, by the arithmetic of the numeric facts (as for the regions of  *)
(* the stuffer's data after the write cursors)                               *)

let S2N_SHJA_CONTAINED_ADD = prove
 (`!(a:int64) x y n m.
     y <= x /\ (x - y) + n <= m
     ==> contained (word_add a (word x),n) (word_add a (word y),m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add a (word x)) (word_add a (word y)):int64 =
                word(x - y)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`x - y:num`; `x - y:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE)) THEN
  REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC);;

let S2N_SHJA_CONTAINED_ADD_TAC =
  MATCH_MP_TAC S2N_SHJA_CONTAINED_ADD THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      let c' = if is_neg c then dest_neg c else c in
      (is_binary "<=" c' || is_binary "<" c') &&
      type_of(lhand c') = `:num` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_SHJA_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_SHJA_CONTAINED_TAC ORELSE
     S2N_SHJA_CONTAINED_DATA_TAC ORELSE S2N_SHJA_CONTAINED_ADD_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_SHJA_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_SHJA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_SHJA_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_SHJA_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

let S2N_SHJA_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_SHJA_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJA_SUB_NONOV = prove
 (`(!a n b m c k.
      contained (b,m) (a:int64,n) /\ nonoverlapping (a,n) (c:int64,k)
      ==> nonoverlapping (b,m) (c,k)) /\
   (!a n b m l:(int64#num)list.
      contained (b,m) (a:int64,n) /\ ALL (nonoverlapping (a,n)) l
      ==> ALL (nonoverlapping (b,m)) l)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJA_FRAME_SPLIT_CONV =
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

let S2N_SHJA_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_SHJA_FRAME_SPLIT_CONV tm in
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

let S2N_SHJA_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_SHJA_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_SHJA_FINAL_TAC sv =
  S2N_SHJA_IDEMPOT_TAC THEN S2N_SHJA_ALLOC_FINAL_STATE_TAC sv;;

let S2N_SHJA_STACK_BOUND = prove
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

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_SHJA_STACK_NORM_CONV =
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

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_SHJA_SNAPSHOT_TAC sv =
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

(* The conditions of the theorem of a callee                                 *)

let S2N_SHJA_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ABBREV_TAC `t = (tys:num->int64) j` THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC]) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_SHJA_SUB_TAC (execth,subth) =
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
    S2N_SHJA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_SHJA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_SHJA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_SHJA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_SHJA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_SHJA_PLAIN_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> S2N_SHJA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_SHJA_PLAIN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_SHJA_PLAIN_SUBSUMED_TAC;;


(* The blocks whose contents are carried are in the owned regions, and the  *)
(* snapshot of the allocator at s0 with them                                 *)

let S2N_SHJ_BLOCKS_CONTAINED = prove
 (`!regions align heap_repr live alloc free (h:H) s blocks.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (!b. MEM b blocks ==> MEM b (live h))
     ==> ALL (\b. EX (contained b) regions) blocks`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_SHJ_SNAP0_TAC =
  S2N_SHJA_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s0:armstate`; `blocks:(int64#num)list`]
                S2N_SHJ_BLOCKS_CONTAINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* The ghosts of the end                                                     *)

let S2N_SHJ_HEAP_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(snd(dest_exists w))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl) in
    let hv = rand(rator(concl hth)) in
    EXISTS_TAC hv THEN CONJ_TAC THENL
     [ACCEPT_TAC hth;
      FIRST [REWRITE_TAC[] THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

let S2N_SHJ_KEX_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(lhand(snd(dest_exists w)))) in
    let kr = mk_comb(`read (memory :> bytes(word_add (conn:int64)
                        (word 592),440))`,s) in
    let kth = snd(find (fun (_,th) -> is_eq(concl th) &&
                         lhand(concl th) = kr) asl) in
    let kv = rand(concl kth) in
    EXISTS_TAC kv THEN CONJ_TAC THENL
     [ACCEPT_TAC kth; FIRST_ASSUM ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The state at 0x8763c, where the two parts meet: the frame and the saved  *)
(* registers, the fields of the connection that the rest reads, and the     *)
(* random.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJ_MID =
 `\s. read SP s = word_sub stackpointer (word 144) /\
      read X19 s = conn /\ read X20 s = word 0 /\
      read (memory :> bytes64 (word_sub stackpointer (word 144))) s =
      x29_init /\
      read (memory :> bytes64
             (word_add (word_sub stackpointer (word 144)) (word 8))) s =
      returnaddress /\
      read (memory :> bytes64
             (word_add (word_sub stackpointer (word 144)) (word 16))) s =
      x19_init /\
      read (memory :> bytes64
             (word_add (word_sub stackpointer (word 144)) (word 24))) s =
      x20_init /\
      read (memory :> bytes64
             (word_add (word_sub stackpointer (word 144)) (word 32))) s =
      x21_init /\
      read (memory :> bytes64
             (word_add conn (word s2n_connection__secure))) s = secure /\
      (~(secure = word 0)
       ==> read (memory :> bytes64 secure) s = cs /\
           read (memory :> bytelist
                  (word_add cs (word s2n_cipher_suite__iana_value),2)) s =
           tls_u16 c) /\
      read (memory :> bytes8(word_add conn
             (word s2n_connection__actual_protocol_version))) s = av /\
      read (memory :> bytes8
             (word_add conn (word s2n_connection__session_id_len))) s =
      sidlen /\
      read (memory :> bytelist
             (word_add conn (word s2n_connection__session_id),val sidlen))
           s = sid /\
      read (memory :> bytes64(word_add conn
             (word s2n_connection__handshake__io__blob__data))) s = bdata /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__handshake__io__blob__size))) s = bsize /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__handshake__io__read_cursor))) s = rc /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__handshake__io__write_cursor))) s = wc /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__handshake__io__high_water_mark))) s =
      hwm /\
      read (memory :> bytes8(word_add conn
             (word s2n_connection__handshake__io__growable))) s = fl /\
      read (memory :> bytelist(word_add conn
             (word s2n_connection__handshake_params__server_random),32)) s =
      s2n_server_hello_random_gcc13_O2 sv av rnd /\
      read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
      read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
      read (memory :> bytes64(word(pc + got_memset))) s = msf /\
      read (memory :> bytes8
             (word(pc + data_s_s2n_stack_traces_enabled))) s = word 0 /\
      read (memory :> bytes(ea,el)) s = ev /\
      cc < 2 EXP (8 * 4280) /\
      read (memory :> bytes(conn,1506)) s =
      s2n_extension_send_bytes_gcc13_O2 cc 0 1506 /\
      read (memory :> bytes(word_add conn (word 1538),362)) s =
      s2n_extension_send_bytes_gcc13_O2 cc 1538 362 /\
      read (memory :> bytes(word_add conn (word 1909),2371)) s =
      s2n_extension_send_bytes_gcc13_O2 cc 1909 2371 /\
      read (memory :> bytes(word_add conn (word 80),3)) s = snt /\
      read (memory :> bytes(word_add conn (word 83),3)) s = rcv /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__handshake__state_machine))) s = sm /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__handshake__handshake_type))) s = htype /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__handshake__message_number))) s = mn /\
      read (memory :> bytes(word(pc + data_tls13_handshakes),32768)) s =
      num_of_wordlist tls13_handshakes_gcc13_O2 /\
      read (memory :> bytes(word(pc + data_handshakes),32768)) s = hs12 /\
      (~(secure = word 0)
       ==> s2n_shj_data_gcc13_O2 pc
            (word(pc + data_extension_lists +
                  s2n_extension_type_list_size *
                  s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
                  s2n_extension_type_list__extension_types))
            (word(pc + data_extension_lists +
                  s2n_extension_type_list_size *
                  s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
                  s2n_extension_type_list__count))
            arr n tys iana resp minv sendf shouldf s) /\
      read (memory :> bytes(xa,xl)) s = xv /\
      read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
      dv /\
      read (memory :> bytes(ka,kl)) s = m1 /\
      heap_repr (h:H) s /\
      ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks`;;

let S2N_SHJ_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32` || ty = `:byte`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_SHJ_DATA_TM =
 `s2n_shj_data_gcc13_O2 pc
   (word(pc + data_extension_lists +
         s2n_extension_type_list_size *
         s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
         s2n_extension_type_list__extension_types))
   (word(pc + data_extension_lists +
         s2n_extension_type_list_size *
         s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
         s2n_extension_type_list__count))
   arr n tys iana resp minv sendf shouldf`;;

(* The data of the list at the state of the goal (eventually ... s) or at    *)
(* the state sname, from s0 and the frame so far                             *)

let S2N_SHJ_DATA_AT_TAC s =
  let dt = mk_comb(S2N_SHJ_DATA_TM,s) in
  SUBGOAL_THEN dt ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_shj_frame_gcc13_O2")) (concl th))) THEN
    EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_shj_frame_gcc13_O2;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      S2N_SHJ_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC];
    ALL_TAC];;

let S2N_SHJ_DATA_NOW_TAC = W(fun (asl,w) -> S2N_SHJ_DATA_AT_TAC (rand w));;

(* The list chosen is 1, 2 or 3, and the preservation of its data           *)

let S2N_SHJ_LIST123 = prove
 (`!sm hs12 htype mn av.
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 1 \/
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 2 \/
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 3`,
  REWRITE_TAC[s2n_server_extensions_list_gcc13_O2] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SHJ_PRESERVE_DATA_TAC =
  MP_TAC(SPECL [`pc:num`;
    `word(pc + data_extension_lists +
          s2n_extension_type_list_size *
          s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
          s2n_extension_type_list__extension_types):int64`;
    `word(pc + data_extension_lists +
          s2n_extension_type_list_size *
          s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
          s2n_extension_type_list__count):int64`;
    `arr:int64`; `n:num`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `sendf:num->int64`;
    `shouldf:num->int64`; `stackpointer:int64`; `conn:int64`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `ka:int64`; `kl:num`;
    `tlsb:int64`] S2N_SHJ_DATA_PRESERVED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST
     [TRANS_TAC LE_TRANS `val(hwm:int32)` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      W(fun (asl,w) ->
        if can (find_term (fun t -> is_const t &&
                  fst(dest_const t) = "s2n_server_extensions_list_gcc13_O2"))
               w
        then MP_TAC(SPECL [`sm:int32`; `hs12:num`; `htype:int32`;
                           `mn:int32`; `av:byte`] S2N_SHJ_LIST123) THEN
             STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
             CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN NONOVERLAPPING_TAC
        else NO_TAC);
      W(fun (asl,w) ->
        if is_forall w then
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "nonoverlapping")) (concl th) &&
            can (find_term ((=) `tys:num->int64`)) (concl th)))) THEN
          ASM_REWRITE_TAC[ALL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]
        else NO_TAC);
      NONOVERLAPPING_TAC];
    DISCH_TAC];;

(* The facts of a secure that is not NULL                                    *)

let S2N_SHJ_SECURE_TAC =
  FIRST_ASSUM(fun nth ->
    if concl nth = `~(secure:int64 = word 0)` then
      REPEAT(FIRST_X_ASSUM(fun th ->
        if is_imp(concl th) && lhand(concl th) = concl nth
        then STRIP_ASSUME_TAC(MP th nth) else NO_TAC))
    else NO_TAC);;

(* At the start: the parts of the connection that the function does not     *)
(* write, the bound of its bytes, and (for a secure that is not NULL) the    *)
(* data of the list                                                          *)

let S2N_SHJ_S0_TAC nonnull =
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) &&
       lhand(concl cth) = `read (memory :> bytes(conn:int64,4280)) s0`
    then
      let part (k,m) =
        REWRITE_RULE[WORD_ADD_0]
         (MATCH_MP S2N_SHJ_READ_PART
           (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV
             (mk_binop `(<=):num->num->bool`
               (mk_binop `(+):num->num->num` (mk_small_numeral k)
                  (mk_small_numeral m)) `4280`))))) in
      let bth = REWRITE_RULE[REWRITE_RULE[READ_COMPONENT_COMPOSE] cth]
                 (ISPECL [`conn:int64`; `4280`; `read memory s0`]
                   READ_BYTES_BOUND) in
      MAP_EVERY (ASSUME_TAC o part) [0,1506; 1538,362; 1909,2371] THEN
      ASSUME_TAC bth
    else NO_TAC) THEN
  (if nonnull then
     SUBGOAL_THEN (mk_comb(S2N_SHJ_DATA_TM,`s0:armstate`)) ASSUME_TAC THENL
      [REWRITE_TAC[s2n_shj_data_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC]
   else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first part, up to 0x8763c: the blob and the stuffer in the frame, the *)
(* random, and the downgrade protection in the cases of the versions.        *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJ_WREG_TAC reg k v =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  SUBGOAL_THEN (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->
                                          int32`,[reg; s]),v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

(* The window of the stack of s2n_get_public_random_data (sk + 16 bytes     *)
(* below the frame) inside the stack region of the function                  *)

let S2N_SHJ_RANDOM_STACK = prove
 (`!(sp:int64) sk.
     sk + 16 <= 65744
     ==> contained (word_sub (word_sub sp (word 144)) (word(sk + 16)),sk + 16)
                   (word_sub sp (word 65888),65888)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub (word_sub sp (word 144)) (word(sk + 16)))
             (word_sub sp (word 65888)):int64 =
    word(65744 - (sk + 16))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(65744 - (sk + 16)) MOD 2 EXP 64 = 65744 - (sk + 16)`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* The facts about the window that the theorem of the random needs          *)

let S2N_SHJ_RANDOM_STACK_TAC =
  let w = `word_sub (word_sub stackpointer (word 144)) (word(sk + 16)):int64,
           sk + 16` in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`] S2N_SHJ_RANDOM_STACK) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MAP_EVERY (fun r ->
    SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [w; r]) ASSUME_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `word_sub stackpointer (word 65888):int64,65888` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN NONOVERLAPPING_TAC];
      ALL_TAC])
   [`word pc:int64,846976`; `word(pc + 1016080):int64,205832`;
    `tlsb:int64,36`; `ea:int64,el:num`; `ka:int64,kl:num`;
    `word_add conn (word 1506):int64,32`] THEN
  SUBGOAL_THEN
   (list_mk_icomb "nonoverlapping"
     [`word_add (word_sub stackpointer (word 144)) (word 80):int64,12`; w])
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `word_add (word_sub stackpointer (word 144)) (word 80):int64,
                12` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTAINED_REFL];
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `word_sub stackpointer (word 65888):int64,65744` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
        SUBGOAL_THEN
         `word_sub (word_sub (word_sub stackpointer (word 144))
                     (word(sk + 16)))
                   (word_sub stackpointer (word 65888)):int64 =
          word(65744 - (sk + 16))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
        SUBGOAL_THEN `(65744 - (sk + 16)) MOD 2 EXP 64 = 65744 - (sk + 16)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
        NONOVERLAPPING_TAC]];
    ALL_TAC];;

(* The call of s2n_get_public_random_data at the step 42: its theorem for   *)
(* the blob of the random, with its hypotheses shown from the facts about    *)
(* the window of its stack                                                   *)

let S2N_SHJ_RAND_CALL_TAC =
  let th0 = SPECL
   [`word_add (word_sub stackpointer (word 144)) (word 80):int64`;
    `word_add conn (word 1506):int64`; `word 32:int32`;
    `m:num`; `pc:num`; `read X30 s41`;
    `read SP s41`; `tga:int64`; `rpf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `rko:num->R`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (INST_TYPE [`:R`,`:K`]
     S2N_GET_PUBLIC_RANDOM_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let ant = lhand(concl th0) in
  SUBGOAL_THEN ant ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ALIGNED_WORD_TAC THEN NO_TAC;
           ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
           FIRST_ASSUM ACCEPT_TAC;
           NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = ant then
      S2N_SUBROUTINE_SIM_TAC
       (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SHJ_EXEC,
        CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) (MP th0 th)) [] 42
    else NO_TAC);;

(* The contents of AWS-LC's region after the random generator, from the fact *)
(* about the state of the goal                                               *)

let S2N_SHJ_M1_TAC =
  W(fun (asl,w) ->
    let sv = find (fun v -> type_of v = `:armstate`) (frees w) in
    let rd = mk_comb(`read (memory :> bytes(ka:int64,kl:num)):armstate->num`,
                     sv) in
    let wit = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = rd && is_var(rand(concl th))) asl))) in
    EXISTS_TAC wit);;

let S2N_SHJ_PART1A_TAC nonnull =
  let ex = S2N_SHJ_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let binit = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sinit = sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rawt = sim S2N_SHJ_RAW_WRITE32
  and mm8 = sim S2N_SHJ_MEMMOVE8
  and rsim =
    sim S2N_GET_PUBLIC_RANDOM_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let spk k = subst [mk_small_numeral k,`k:num`]
    `word_add (word_sub stackpointer (word 144)) (word k):int64` in
  let rest = [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let randfact =
    `read (memory :> bytelist(word_add conn (word 1506),32))` in
  (* The end of a path at 0x8763c *)
  let final =
    (if nonnull then S2N_SHJ_DATA_NOW_TAC else ALL_TAC) THEN
    W(fun (asl,w) -> S2N_SHJA_FINAL_TAC (rand w)) THEN
    DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `rnd:byte list` THEN S2N_SHJ_M1_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES]) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    ASM_REWRITE_TAC[s2n_server_hello_random_gcc13_O2] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  (* The copy of the 8 bytes of a downgrade protection at the step k + 1, *)
  (* from the address src, with dth its theorem, and the path to the end   *)
  let downgrade k src dth def =
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SHJ_SPLIT24 o check (fun th ->
      is_eq(concl th) && lhand(concl th) = mk_comb(randfact,state k))) THEN
    MP_TAC(REWRITE_RULE[WORD_ADD] (SPECL [`pc:num`; state k] dth)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_neg(mk_eq(src,`word 0:int64`))) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN MATCH_MP_TAC S2N_SHJ_PC_NONZERO THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    mm8 ([`word_add conn (word 1530):int64`; src;
          mk_comb(`num_of_bytelist`,def); `pc:num`; `read X30 s`;
          `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
          `el:num`; `ev:num`]) (k + 1) THEN
    ARM_STEPS_TAC ex [k + 2] THEN
    MP_TAC(SPECL [`word_add conn (word 1506):int64`; state(k + 2);
                  `SUB_LIST(0,24) (rnd:byte list)`; def] S2N_SHJ_JOIN32) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; S2N_SHJ_DOWNGRADE_LENGTH]
    THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN final in
  let pcths = [WORD_ZX_ZX_32_64; S2N_SHJ_ZX8; S2N_SHJ_HI33; S2N_SHJ_HI32]
  and eqths = [WORD_ZX_ZX_32_64; S2N_SHJ_ZX8; S2N_SHJ_EQ33] in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_SHJ_S0_TAC nonnull THEN S2N_SHJ_SNAP0_TAC THEN
  (* The session id as bytes, with its bound, and addresses not NULL *)
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
    check (fun th -> is_eq(concl th) && rand(concl th) = `sid:byte list`)) THEN
  SUBGOAL_THEN `val(sidlen:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `sidlen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  S2N_SHJ_SPNZ 56 THEN S2N_SHJ_SPNZ 104 THEN S2N_SHJ_SPNZ 80 THEN
  MAP_EVERY (fun k ->
    let a = subst [mk_small_numeral k,`k:num`]
      `word_add conn (word k):int64` in
    SUBGOAL_THEN (mk_conj(mk_neg(mk_eq(a,`word 0:int64`)),
                          mk_neg(mk_eq(mk_comb(`val:int64->num`,a),`0`))))
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_EQ_0] THEN MATCH_MP_TAC S2N_SHJ_FIELD_NONZERO THEN
      EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC]) [1506; 1530] THEN
  (* The blob of the random, the stuffer on it, the 32 bytes taken, and    *)
  (* the blob of the random data                                           *)
  ARM_STEPS_TAC ex (1--15) THEN S2N_SHJ_WREG_TAC `W2` 15 `word 32:int32` THEN
  binit ([spk 56; `word_add conn (word 1506):int64`; `word 32:int32`] @
         rest) 16 THEN
  ARM_STEPS_TAC ex (17--22) THEN
  sinit ([spk 104; spk 56;
          subst [spk 56,`b:int64`] `read (memory :> bytes(b,24)) s`] @
         rest) 23 THEN
  S2N_SHJ_COPY24_TAC THEN
  ARM_STEPS_TAC ex (24--30) THEN S2N_SHJ_WREG_TAC `W1` 30 `word 32:int32` THEN
  rawt ([spk 104; `word_add conn (word 1506):int64`;
         subst [spk 104,`b:int64`]
          `read (memory :> bytes8 (word_add b (word 36))) s`] @ rest) 31 THEN
  ARM_STEPS_TAC ex (32--35) THEN S2N_SHJ_WREG_TAC `W2` 35 `word 32:int32` THEN
  binit ([spk 80; `word_add conn (word 1506):int64`; `word 32:int32`] @
         rest) 36 THEN
  ARM_STEPS_TAC ex (37--41);;

(* The window of the stack of the random generator at an offset from the     *)
(* stack region of the function, so that the frame tactics see its           *)
(* containment as arithmetic on the offsets                                  *)

let S2N_SHJ_RSTACK_EQ = prove
 (`!(sp:int64) sk.
     sk + 16 <= 65744
     ==> word_sub (word_sub sp (word 144)) (word(sk + 16)) =
         word_add (word_sub sp (word 65888)) (word(65744 - (sk + 16)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE);;

let S2N_SHJ_RSTACK_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `sk + 16 <= 65744` then
      RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_SHJ_RSTACK_EQ th])
    else NO_TAC);;

let S2N_SHJ_PART1C_TAC nonnull =
  let ex = S2N_SHJ_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let binit = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sinit = sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rawt = sim S2N_SHJ_RAW_WRITE32
  and mm8 = sim S2N_SHJ_MEMMOVE8
  and rsim =
    sim S2N_GET_PUBLIC_RANDOM_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let spk k = subst [mk_small_numeral k,`k:num`]
    `word_add (word_sub stackpointer (word 144)) (word k):int64` in
  let rest = [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let randfact =
    `read (memory :> bytelist(word_add conn (word 1506),32))` in
  (* The end of a path at 0x8763c *)
  let final =
    (if nonnull then S2N_SHJ_DATA_NOW_TAC else ALL_TAC) THEN
    W(fun (asl,w) -> S2N_SHJA_FINAL_TAC (rand w)) THEN
    DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `rnd:byte list` THEN S2N_SHJ_M1_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES]) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    ASM_REWRITE_TAC[s2n_server_hello_random_gcc13_O2] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  (* The copy of the 8 bytes of a downgrade protection at the step k + 1, *)
  (* from the address src, with dth its theorem, and the path to the end   *)
  let downgrade k src dth def =
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SHJ_SPLIT24 o check (fun th ->
      is_eq(concl th) && lhand(concl th) = mk_comb(randfact,state k))) THEN
    MP_TAC(REWRITE_RULE[WORD_ADD] (SPECL [`pc:num`; state k] dth)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_neg(mk_eq(src,`word 0:int64`))) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN MATCH_MP_TAC S2N_SHJ_PC_NONZERO THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    mm8 ([`word_add conn (word 1530):int64`; src;
          mk_comb(`num_of_bytelist`,def); `pc:num`; `read X30 s`;
          `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
          `el:num`; `ev:num`]) (k + 1) THEN
    ARM_STEPS_TAC ex [k + 2] THEN
    MP_TAC(SPECL [`word_add conn (word 1506):int64`; state(k + 2);
                  `SUB_LIST(0,24) (rnd:byte list)`; def] S2N_SHJ_JOIN32) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; S2N_SHJ_DOWNGRADE_LENGTH]
    THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN final in
  let pcths = [WORD_ZX_ZX_32_64; S2N_SHJ_ZX8; S2N_SHJ_HI33; S2N_SHJ_HI32]
  and eqths = [WORD_ZX_ZX_32_64; S2N_SHJ_ZX8; S2N_SHJ_EQ33] in
  S2N_SHJ_RSTACK_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_CASES_TAC `read X0 s42 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(X_CHOOSE_THEN `rnd:byte list` STRIP_ASSUME_TAC) THEN
    ARM_STEPS_TAC ex (43--47) THEN
    ASM_CASES_TAC `33 < val(sv:byte)` THENL
     [S2N_PC_TAC pcths THEN ARM_STEPS_TAC ex (48--51) THEN
      ASM_CASES_TAC `val(av:byte) = 33` THENL
       [(* TLS 1.2: the bytes ending with 01 *)
        S2N_PC_TAC eqths THEN
        ARM_STEPS_TAC ex [52] THEN S2N_ADRP_TAC THEN
        ARM_STEPS_TAC ex (53--55) THEN
        downgrade 55 `word_add (word pc) (word 846680):int64`
         S2N_SHJ_DOWNGRADE12 `s2n_server_hello_downgrade_tls12_gcc13_O2`;
        S2N_PC_TAC eqths THEN ARM_STEPS_TAC ex (52--53) THEN
        ASM_CASES_TAC `32 < val(av:byte)` THENL
         [(* TLS 1.3: the random as it is *)
          SUBGOAL_THEN `~(val(av:byte) < 33)` ASSUME_TAC THENL
           [UNDISCH_TAC `32 < val(av:byte)` THEN ARITH_TAC; ALL_TAC] THEN
          S2N_PC_TAC pcths THEN final;
          (* TLS 1.1 or below: the bytes ending with 00 *)
          SUBGOAL_THEN `val(av:byte) < 33` ASSUME_TAC THENL
           [UNDISCH_TAC `~(32 < val(av:byte))` THEN ARITH_TAC; ALL_TAC] THEN
          S2N_PC_TAC pcths THEN
          ARM_STEPS_TAC ex [54] THEN S2N_ADRP_TAC THEN
          ARM_STEPS_TAC ex (55--58) THEN
          downgrade 58 `word_add (word pc) (word 846688):int64`
           S2N_SHJ_DOWNGRADE11 `s2n_server_hello_downgrade_tls11_gcc13_O2`]];
      (* A server of TLS 1.2 or below: the random as it is *)
      S2N_PC_TAC pcths THEN final];
    (* The generator failed: the exit with -1 *)
    STRIP_TAC THEN ARM_STEPS_TAC ex (43--51) THEN
    W(fun (asl,w) -> S2N_SHJA_FINAL_TAC (rand w)) THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_SHJ_HEAP_POST_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
           CONV_TAC WORD_RULE THEN NO_TAC; ALL_TAC]];;

let S2N_SHJ_PART1B_TAC nonnull =
  (* The random data: some bytes rnd, or the failure of the generator      *)
  S2N_SHJ_RANDOM_STACK_TAC THEN S2N_SHJ_RAND_CALL_TAC THEN
  S2N_SHJ_PART1C_TAC nonnull;;

let S2N_SHJ_PART1_TAC nonnull =
  S2N_SHJ_PART1A_TAC nonnull THEN S2N_SHJ_PART1B_TAC nonnull;;

(* ------------------------------------------------------------------------- *)
(* The second part, from 0x8763c: the fields with                            *)
(* s2n_server_hello_write_message, the extensions with the theorem of        *)
(* s2n_server_extensions_send, the flag, and the return.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJ_TLS_U16_NUM = prove
 (`!l:byte list. LENGTH l = 2 ==> tls_u16 (word(tls_num l)) = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_u16] THEN
  SUBGOAL_THEN `val(word(tls_num l):int16) = tls_num l` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `l:byte list` TLS_NUM_BOUND) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[TLS_UINT_TLS_NUM]]);;

let S2N_SHJ_LENGTH_SH = prove
 (`!v r s c m e.
     LENGTH r = 32
     ==> LENGTH(tls_server_hello (ServerHello v r s c m e)) =
         38 + LENGTH s + LENGTH(tls_option tls_extensions e)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_server_hello; ITLIST; APPEND_NIL; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR; LENGTH] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_SHJ_MAX2 = prove
 (`!h a x. MAX (MAX h a) (a + x) = MAX h (a + x)`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

(* When no call of the list fails, its extensions fit (as in                 *)
(* s2n_extension_list_send_proof.ml), and the block written is at most the   *)
(* 2 bytes of its length and those extensions                                *)

let S2N_SHJ_LENGTH_EXTENSION = prove
 (`!t d. LENGTH(tls_extension(t,d)) = 4 + LENGTH d`,
  REWRITE_TAC[tls_extension; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_SHJ_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) l1 l2.
     tls_list e (APPEND l1 l2) = APPEND (tls_list e l1) (tls_list e l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_SHJ_BYTES_SUC = prove
 (`!iana resp minv b d av rcv i.
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)) =
     APPEND (tls_list tls_extension
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then tls_extension(iana i,d i) else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; S2N_SHJ_TLS_LIST_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; APPEND_NIL]);;

let S2N_SHJ_ERROR_FITS = prove
 (`!iana resp minv b d err av rcv size w n.
     w <= size /\
     s2n_els_error_gcc13_O2 iana resp minv b d err av rcv size w n = NONE
     ==> w + LENGTH(tls_list tls_extension
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n))
         <= size`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[s2n_els_exts_gcc13_O2; TLS_LIST_CLAUSES; LENGTH;
                    ADD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_els_error_gcc13_O2] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_els_call_error_gcc13_O2; S2N_SHJ_BYTES_SUC;
              LENGTH_APPEND] THEN
  ASM_CASES_TAC `MEM (iana(n:num):int16) s2n_supported_extensions_gcc13_O2`
  THEN
  ASM_CASES_TAC
   `s2n_els_sent_gcc13_O2 (iana(n:num)) (resp n) (minv n) (b n) av rcv` THEN
  ASM_REWRITE_TAC[option_DISTINCT; LENGTH; ADD_CLAUSES;
                  S2N_SHJ_LENGTH_EXTENSION] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_ARITH_TAC);;

let S2N_SHJ_OPT_LE = prove
 (`!es. LENGTH(tls_option tls_extensions (s2n_server_extensions_gcc13_O2 es))
        <= 2 + LENGTH(tls_list tls_extension es)`,
  GEN_TAC THEN REWRITE_TAC[s2n_server_extensions_gcc13_O2] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[tls_option; tls_extensions; LENGTH; LENGTH_TLS_VECTOR] THEN
  ARITH_TAC);;

(* The sum that the theorem of s2n_server_extensions_send has for the       *)
(* write cursor after the fields, and the bytes of the connection at its    *)
(* call: the random, the fields of handshake.io, and the whole              *)

let S2N_SHJ_ASSOC2 = ARITH_RULE `!x y. x + 38 + y + 2 = (x + 38 + y) + 2`;;

let S2N_SHJ_IO_FIELDS = prove
 (`!x (w:int32) (h:int32) (f:byte).
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T x w h f) 1900 9 =
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_io_gcc13_O2;
              S2N_EXTENSION_SEND_PUT_BYTES] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[S2N_SHJ_FIELDS_BOUND]);;

let S2N_SHJ_IO_RANDOM = prove
 (`!x (w:int32) (h:int32) (f:byte) r.
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T
        (s2n_server_hello_send_conn_gcc13_O2 x r) w h f) 1506 32 =
     num_of_bytelist r MOD 2 EXP (8 * 32)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[S2N_EXTENSION_SEND_IO_BYTES; ARITH_RULE `1506 + 32 <= 1900`] THEN
  REWRITE_TAC[s2n_server_hello_send_conn_gcc13_O2;
              S2N_EXTENSION_SEND_PUT_BYTES]);;

let S2N_SHJ_RANDOM_PART = prove
 (`!(a:int64) r s.
     read (memory :> bytelist(a,32)) s = r
     ==> read (memory :> bytes(a,32)) s =
         num_of_bytelist r MOD 2 EXP (8 * 32)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD_LEN]);;

let S2N_SHJ_Y =
 `s2n_extension_send_io_gcc13_O2 T
   (s2n_server_hello_send_conn_gcc13_O2 cc
     (s2n_server_hello_random_gcc13_O2 sv av rnd))
   (word(val(wc:int32) + 38 + val(sidlen:byte)))
   (word(MAX (val(hwm:int32)) (val wc + 38 + val sidlen))) (fl:byte)`;;

let S2N_SHJ_JOIN_TAC s =
  let g = mk_eq(mk_comb(`read (memory :> bytes(conn:int64,4280))`,s),
                S2N_SHJ_Y) in
  let part = CONV_TAC(RAND_CONV S2N_SHJ_BYTES_CONV) THEN ASM_REWRITE_TAC[] in
  SUBGOAL_THEN g ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SHJ_CONN_JOIN THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[s2n_extension_send_io_gcc13_O2;
                  s2n_server_hello_send_conn_gcc13_O2] THEN
      MATCH_MP_TAC S2N_SHJ_PUT_BOUND THEN
      CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_SHJ_PUT_BOUND THEN
      CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
      part;
      REWRITE_TAC[S2N_SHJ_IO_RANDOM] THEN
      MATCH_MP_TAC S2N_SHJ_RANDOM_PART THEN ASM_REWRITE_TAC[];
      part;
      REWRITE_TAC[S2N_SHJ_IO_FIELDS; S2N_SHJ_FIELDS9] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
      part];
    ALL_TAC];;

(* The end of a path: the frame from the snapshot of the start of the part, *)
(* the heap and the kex_params, and the facts of the postcondition          *)

let S2N_SHJ_GFINAL_TAC =
  W(fun (asl,w) -> S2N_SHJA_FINAL_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_SHJ_HEAP_POST_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE THEN NO_TAC; ALL_TAC];;

(* The call of s2n_server_hello_write_message (at the step 3) and the exit  *)
(* after an error of the call before the step k                             *)

let S2N_SHJ_WCALL secure cs c =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SHJ_EXEC,
    S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; secure; cs; `av:byte`; `sidlen:byte`; `sid:byte list`;
    `s2n_server_hello_random_gcc13_O2 sv av rnd`; c; `bdata:int64`;
    `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 3;;

let S2N_SHJ_ERREXIT k =
  ARM_STEPS_TAC S2N_SHJ_EXEC ((k + 1)--(k + 8)) THEN S2N_SHJ_GFINAL_TAC;;

(* The start: the random of the first part, the bound of the session id and *)
(* the lengths of the lists, and the snapshot of the allocator               *)

let S2N_SHJ_START2_TAC =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `rnd:byte list`
    (X_CHOOSE_THEN `m1:num`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) o
    check (is_exists o concl)) THEN
  S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `val(sidlen:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `sidlen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(s2n_server_hello_random_gcc13_O2 sv av rnd) = 32 /\
                LENGTH(sid:byte list) = val(sidlen:byte)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         (rand(concl th) = `s2n_server_hello_random_gcc13_O2 sv av rnd` ||
          rand(concl th) = `sid:byte list`)
      then MP_TAC th THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
           SIMP_TAC[] THEN NO_TAC
      else NO_TAC);
    ALL_TAC] THEN
  S2N_SHJ_SNAP0_TAC;;

(* A NULL secure: the error of s2n_server_hello_write_message, with the     *)
(* cipher suite as a ghost (it is not read)                                 *)

let S2N_SHJ_PART2_NULL_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `secure:int64 = word 0`)) THEN
  REWRITE_TAC[] THEN S2N_SHJ_START2_TAC THEN
  ARM_STEPS_TAC S2N_SHJ_EXEC (1--2) THEN
  SUBGOAL_THEN
   `?c0:int16.
      read (memory :> bytelist(word_add (read (memory :> bytes64 (word 0))
                                          s2) (word 24),2)) s2 =
      tls_u16 c0`
  (X_CHOOSE_TAC `c0:int16`) THENL
   [EXISTS_TAC `word(tls_num(read (memory :> bytelist(word_add
      (read (memory :> bytes64 (word 0)) s2) (word 24),2)) s2)):int16` THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_SHJ_TLS_U16_NUM THEN
    REWRITE_TAC[S2N_SHJ_BYTELIST_LENGTH];
    ALL_TAC] THEN
  S2N_SHJ_WCALL `word 0:int64` `read (memory :> bytes64 (word 0)) s`
   `c0:int16` THEN
  S2N_SHJ_ERREXIT 3;;

(* The callbacks for the random of the connection: the hypotheses about     *)
(* them for this j, combined                                                 *)

let S2N_SHJ_CBS_SUB_TAC =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
        "s2n_extension_send_send_jcontract_gcc13_O2")) (concl th)
    then MP_TAC(SPECL
      [`j:num`; `s2n_server_hello_random_gcc13_O2 sv av rnd`] th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
        "s2n_supported_extensions_gcc13_O2")) (concl th) &&
      not(can (find_term (fun t -> is_const t && fst(dest_const t) =
        "s2n_extension_send_send_jcontract_gcc13_O2")) (concl th))
    then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if concl th = `j < n` then REWRITE_TAC[th]
                        else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if concl th =
      `LENGTH(s2n_server_hello_random_gcc13_O2 sv av rnd) = 32`
    then REWRITE_TAC[th] else NO_TAC) THEN
  SIMP_TAC[];;

(* The facts at the call of s2n_server_extensions_send (the step 8): the    *)
(* data of the list, the bytes of the connection, the stack, the stuffer    *)
(* not NULL, the types separate from the frames, and the callbacks for the  *)
(* random of the connection                                                  *)

let S2N_SHJ_CALL_SETUP_TAC =
  S2N_SHJ_DATA_AT_TAC `s7:armstate` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_shj_data_gcc13_O2] o
    check (fun th -> concl th = mk_comb(S2N_SHJ_DATA_TM,`s7:armstate`))) THEN
  S2N_SHJ_JOIN_TAC `s7:armstate` THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    ONCE_REWRITE_RULE[GSYM S2N_SHJ_ESG_CONN] o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `read (memory :> bytes(conn:int64,4280)) s7`)) THEN
  SUBGOAL_THEN `65744 <= val(word_sub stackpointer (word 144):int64)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `65888 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_SHJ_FIELD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_extension_send_bytes_gcc13_O2 cc 592 440 < 2 EXP (8 * 440)`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; MOD_LT_EQ] THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ALL (nonoverlapping ((tys:num->int64) j,40)) regions /\
            nonoverlapping (tys j,40)
             (word_sub (word_sub stackpointer (word 144)) (word 65744),
              65744) /\
            nonoverlapping (tys j,40) (tlsb,36) /\
            nonoverlapping (tys j,40) (ka,kl) /\
            nonoverlapping (tys j,40) (conn,4280) /\
            nonoverlapping (tys j,40) (word_add conn (word 1872),40) /\
            nonoverlapping (tys j,40) (bdata,val(bsize:int32))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "nonoverlapping")) (concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th)))) THEN
    ASM_REWRITE_TAC[ALL] THEN ABBREV_TAC `t = (tys:num->int64) j` THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_sub (x:int64) (word 144))
                                     (word 65744) =
                           word_sub x (word 65888)`] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> s2n_extension_send_should_send_gcontract_gcc13_O2 (shouldf j)
             pc tga mmf msf tlsb ea el ev xa xl xv T conn
             (s2n_extension_send_put_gcc13_O2
               (s2n_server_hello_send_conn_gcc13_O2 cc
                 (s2n_server_hello_random_gcc13_O2 sv av rnd))
               80 3 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
             ((PS:num->num->bool) j) ((b:num->bool) j) /\
            s2n_extension_send_send_jcontract_gcc13_O2 (sendf j) 65536 pc
             tga mmf msf tlsb ea el ev xa xl xv dv ka kl (kko:num->M) regions
             (heap_repr:H->armstate->bool) live T conn
             (s2n_extension_send_put_gcc13_O2
               (s2n_server_hello_send_conn_gcc13_O2 cc
                 (s2n_server_hello_random_gcc13_O2 sv av rnd))
               80 3 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
             (PS j) (PS (SUC j)) ((l:num->num) j)
             ((D:num->byte list->bool) j)
             ((J:num->byte list->num->num->num->num->bool) j) /\
            (!x. PS j x ==> PS (SUC j) x) /\
            MEM ((iana:num->int16) j) s2n_supported_extensions_gcc13_O2 /\
            ~((tys:num->int64) j = word 0) /\ ~(shouldf j = word 0) /\
            ~(sendf j = word 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN S2N_SHJ_CBS_SUB_TAC;
    ALL_TAC];;

let S2N_SHJ_VALFACT_TAC tm =
  FIRST_X_ASSUM(fun th ->
    if concl th = tm then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC);;

let S2N_SHJ_ROOM_BOUND = prove
 (`!iana resp minv b d av rcv l i.
     (!j. j < i /\ s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j) (b j)
                    av rcv ==> LENGTH(d j) = l j)
     ==> LENGTH(tls_list tls_extension
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)) <=
         s2n_elsg_room_gcc13_O2 l i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; s2n_elsg_room_gcc13_O2;
              TLS_LIST_CLAUSES; LENGTH; LE_REFL] THEN
  DISCH_TAC THEN
  REWRITE_TAC[GSYM s2n_els_exts_gcc13_O2; S2N_SHJ_BYTES_SUC;
              LENGTH_APPEND] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[S2N_SHJ_LENGTH_EXTENSION; LENGTH] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[LT] THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* After the call of s2n_server_extensions_send: the extensions written fit  *)
(* in the stuffer (so that their bytes are kept by the later store)          *)

let S2N_SHJ_FIT_TAC =
  let a = `val(wc:int32) + 38 + val(sidlen:byte)` in
  let es = `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n` in
  SUBGOAL_THEN
   (subst [a,`a:num`; es,`es:tls_exts`]
     `a + LENGTH(tls_option tls_extensions
                  (s2n_server_extensions_gcc13_O2 es)) <= val(bsize:int32)`)
  ASSUME_TAC THENL
   [MP_TAC(SPEC es S2N_SHJ_OPT_LE) THEN
    MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                  `b:num->bool`; `d:num->byte list`; `av:byte`; `rcv:num`;
                  `l:num->num`; `n:num`] S2N_SHJ_ROOM_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `D:num->byte list->bool`)) (concl th) &&
        not(can (find_term (fun t -> is_const t && fst(dest_const t) =
          "s2n_extension_send_send_jcontract_gcc13_O2")) (concl th)))) THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC
       `(val(wc:int32) + 38 + val(sidlen:byte)) + 2 +
        s2n_elsg_room_gcc13_O2 l n <= val(bsize:int32)` THEN
      ARITH_TAC];
    ALL_TAC];;

let S2N_SHJ_KEX2_TAC =
  W(fun (asl,w) ->
    let v = lhand(lhand(snd(dest_exists w))) in
    EXISTS_TAC v THEN ASM_REWRITE_TAC[]);;

let S2N_SHJ_PART2_TAC =
  let ex = S2N_SHJ_EXEC in
  let a = `val(wc:int32) + 38 + val(sidlen:byte)` in
  let es = `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n` in
  let ext = S2N_SHJA_SUB_TAC
   (ex, INST_TYPE [`:M`,`:K`]
          S2N_SERVER_EXTENSIONS_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `word_add conn (word 1872):int64`; `T`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `n:num`; `arr:int64`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `PS:num->num->bool`; `l:num->num`;
    `D:num->byte list->bool`;
    `J:num->byte list->num->num->num->num->bool`;
    `s2n_server_hello_send_conn_gcc13_O2 cc
      (s2n_server_hello_random_gcc13_O2 sv av rnd)`;
    `s2n_extension_send_bytes_gcc13_O2 cc 592 440`;
    `av:byte`; `rcv:num`; `snt:num`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `word(val(wc:int32) + 38 + val(sidlen:byte)):int32`;
    `word(MAX (val(hwm:int32))
               (val(wc:int32) + 38 + val(sidlen:byte))):int32`;
    `fl:byte`; `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`;
    `kko:num->M`; `m1:num`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`] 8 in
  (* The relation of the outcome, read at the state after the call, named  *)
  (* as a fact about the kex_params and the region after it                *)
  let relation =
    W(fun (asl,w) ->
      let is_r th = match strip_comb(concl th) with
          (Const("s2n_elsj_gcc13_O2",_),_) -> true | _ -> false in
      let rth = snd(find (fun (_,th) -> is_r th) asl) in
      let args = snd(strip_comb(concl rth)) in
      let a = el 11 args and b = el 12 args in
      let eq t = snd(find (fun (_,th) -> is_eq(concl th) &&
                                         lhand(concl th) = t) asl) in
      ASSUME_TAC(REWRITE_RULE[eq a; eq b] rth) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl rth))) in
  let vfact = subst [a,`a:num`] `val(word a:int32) = a`
  and mfact = subst [a,`a:num`]
    `val(word(MAX (val(hwm:int32)) a):int32) = MAX (val hwm) a` in
  S2N_SHJ_START2_TAC THEN S2N_SHJ_SECURE_TAC THEN
  SUBGOAL_THEN
   `val(wc:int32) <= val(bsize:int32) /\
    ~(val bsize < val wc + 2) /\
    ~(val bsize < val wc + 38 + val(sidlen:byte)) /\
    (val wc + 38 + val sidlen) + 2 + s2n_elsg_room_gcc13_O2 l n <= val bsize`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `val(wc:int32) + 38 + val(sidlen:byte) + 2 + s2n_elsg_room_gcc13_O2 l n
      <= val(bsize:int32)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (* The fields are written: the cursors for the extensions *)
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
  ARM_STEPS_TAC ex (1--2) THEN
  S2N_SHJ_WCALL `secure:int64` `cs:int64` `c:int16` THEN
  ARM_STEPS_TAC ex (4--7) THEN
  S2N_SHJ_CALL_SETUP_TAC THEN
  ext THENL
   [(* The extensions are written: the bytes of the ServerHello, the flag  *)
    (* and the return                                                      *)
    relation THEN
    S2N_SHJ_FIT_TAC THEN ARM_STEPS_TAC ex (9--16) THEN
    S2N_SHJ_VALFACT_TAC vfact THEN S2N_SHJ_VALFACT_TAC mfact THEN
    MP_TAC(SPECL [`38 + val(sidlen:byte)`;
                  `word_add bdata (word(val(wc:int32))):int64`;
                  mk_comb(`LENGTH:byte list->num`,
                    mk_comb(`tls_option tls_extensions`,
                      mk_comb(`s2n_server_extensions_gcc13_O2`,es)));
                  `s16:armstate`] S2N_SHJ_APPEND) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ASM_REWRITE_TAC[GSYM S2N_SERVER_HELLO_WRITE_MESSAGE_TLS_SERVER_HELLO] THEN
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; S2N_SHJ_MAX2;
                                GSYM ADD_ASSOC]) THEN
    W(fun (asl,w) -> S2N_SHJA_FINAL_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [S2N_SHJ_HEAP_POST_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
           CONV_TAC WORD_RULE THEN NO_TAC;
           DISJ1_TAC THEN
           MAP_EVERY EXISTS_TAC [`rnd:byte list`; `d:num->byte list`;
                                 `m1:num`] THEN
           ASM_SIMP_TAC[S2N_SHJ_LENGTH_SH] THEN
           REWRITE_TAC[GSYM ADD_ASSOC] THEN ASM_REWRITE_TAC[] THEN
           REPEAT CONJ_TAC THEN
           FIRST [S2N_SHJ_KEX_POST_TAC; S2N_SHJ_KEX2_TAC;
                  ASM_REWRITE_TAC[] THEN NO_TAC;
                  CONV_TAC WORD_RULE THEN NO_TAC]];
    (* A callback failed *)
    ARM_STEPS_TAC ex (9--16) THEN S2N_SHJ_GFINAL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The two parts joined: the first ends at 0x8763c or at the return.         *)
(* ------------------------------------------------------------------------- *)

let S2N_SHJ_SPLIT = prove
 (`!(step:A->A->bool) P Q R C.
     C ,, C = C /\ (=) subsumed C /\
     ensures step P (\s. Q s \/ R s) C /\ ensures step Q R C
     ==> ensures step P R C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
  EXISTS_TAC `\s:A. Q s \/ R s` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ensures (step:A->A->bool) Q R C` THEN
  UNDISCH_TAC `((=):A->A->bool) subsumed C` THEN
  REWRITE_TAC[ensures; subsumed] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[];
    ONCE_REWRITE_TAC[eventually_CASES] THEN DISJ1_TAC THEN
    BETA_TAC THEN ASM_MESON_TAC[]]);;

let S2N_SHJ_MIDQ =
  let s = `s:armstate` and rnd = `rnd:byte list` and m1 = `m1:num` in
  mk_abs(s,
    mk_conj(`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`,
      mk_conj(`read PC s = word(pc + 0x8763c)`,
        mk_exists(rnd,mk_exists(m1,
          mk_conj(`LENGTH(rnd:byte list) = 32`,
            mk_conj(`(rko:num->R) m1 = rko m`,
                  rand(concl(BETA_CONV(mk_comb(S2N_SHJ_MID,s)))))))))));;

let S2N_SHJ_SPLIT_TAC =
  MATCH_MP_TAC S2N_SHJ_SPLIT THEN EXISTS_TAC S2N_SHJ_MIDQ THEN
  REPEAT CONJ_TAC THENL
   [W(fun (asl,w) ->
      ACCEPT_TAC(S2N_SHJA_FRAME_IDEMPOT_RULE(rand(lhand w))));
    CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN ALLOC_SUBSUMED_ID_TAC;
    ALL_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof: the error report for a NULL connection, then the two parts,    *)
(* for a NULL secure and not.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_SEND_KX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_HELLO_SEND_KX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SHJ_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [(* A NULL connection: the error report *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_SHJ_SNAP0_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN S2N_SHJ_ERROR_TAC (ex,cs) 1 0 5 THEN
    ARM_STEPS_TAC ex (34--38) THEN S2N_SHJ_GFINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `secure:int64 = word 0` THENL
   [S2N_SHJ_SPLIT_TAC THENL
     [ASM_REWRITE_TAC[] THEN S2N_SHJ_PART1_TAC false;
      S2N_SHJ_PART2_NULL_TAC];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(secure:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    S2N_SHJ_PRESERVE_DATA_TAC THEN
    S2N_SHJ_SPLIT_TAC THENL
     [S2N_SHJ_PART1_TAC true; S2N_SHJ_PART2_TAC]]);;
