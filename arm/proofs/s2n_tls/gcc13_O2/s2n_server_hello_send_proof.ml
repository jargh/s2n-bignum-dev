(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_hello_send_spec.ml: the error report   *)
(* for a NULL connection; otherwise two parts, joined at 0x8763c (the call   *)
(* of s2n_server_hello_write_message): the random (the blob and the stuffer  *)
(* in the frame, s2n_stuffer_raw_write, the random contract, and the 8 bytes *)
(* of the downgrade protection copied in the two cases of a lower actual     *)
(* protocol version), and the messages (the fields with                      *)
(* s2n_server_hello_write_message, the extensions with the theorem of        *)
(* s2n_server_extensions_send for the stuffer handshake.io, and the flag of  *)
(* the version established). For the extensions, the bytes of the            *)
(* connection at the call are joined from its parts that the code leaves,    *)
(* the random and the cursors (S2N_SHS_CONN_JOIN), and the constant data of  *)
(* the list (quantified facts, which the simulation drops) are carried as    *)
(* the predicate s2n_shs_data_gcc13_O2 of the state, which the frame of the  *)
(* function preserves (S2N_SHS_DATA_PRESERVED).                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SHS_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_hello_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: parts of a region of memory, a copy of 24 bytes, the bytes of a   *)
(* list as two parts, addresses that are not NULL, and the bytes of the      *)
(* downgrade protection in the image.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SHS_READ_SUB = prove
 (`!(a:int64) n k m s.
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_SHS_READ_BYTESN = prove
 (`(!(a:int64) s.
      read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s))`,
  REWRITE_TAC[bytes64; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read]);;

let S2N_SHS_COPY24 = prove
 (`!(a:int64) b s.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_SHS_READ_BYTESN] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  SIMP_TAC[S2N_SHS_READ_SUB; ARITH_RULE `0 + 8 <= 24`;
           ARITH_RULE `8 + 4 <= 24`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHS_APPEND = prove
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

let S2N_SHS_STACK_NONZERO = prove
 (`!sp:int64 k. aligned 16 sp /\ ~(k MOD 16 = 0) /\ k < 2 EXP 64
                ==> ~(word_sub sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_SUB_EQ_0] THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `aligned 16 (word k:int64)` THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64; DIVIDES_MOD] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_SHS_PC_NONZERO = prove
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

let S2N_SHS_FIELD_NONZERO = prove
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

let S2N_SHS_DOWNGRADE_RULE chunk def =
  let th1 = REWRITE_RULE
   [s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk; bytes_loaded;
    READ_BYTELIST_EQ_BYTES]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV) th1 in
  let l = rand(rand(rand(concl th2))) in
  let dth = SYM def in
  if rand(concl def) <> l then failwith "S2N_SHS_DOWNGRADE_RULE" else
  GEN_ALL(REWRITE_RULE[dth] th2);;

let S2N_SHS_DOWNGRADE12 =
  S2N_SHS_DOWNGRADE_RULE "rodata_tls12_downgrade_protection_bytes"
   s2n_server_hello_downgrade_tls12_gcc13_O2;;

let S2N_SHS_DOWNGRADE11 =
  S2N_SHS_DOWNGRADE_RULE "rodata_tls11_downgrade_protection_bytes"
   s2n_server_hello_downgrade_tls11_gcc13_O2;;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it, with   *)
(* b more instructions between the two calls of __tls_get_addr and d more    *)
(* before the call of s2n_calculate_stacktrace: the 28 + b + d steps from    *)
(* the ADRP at step k up to the return of s2n_calculate_stacktrace.          *)

let S2N_SHS_ERROR_TAC (ex,cstac) b d k =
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

let S2N_SHS_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 64 = val x /\
                val(x:byte) MOD 2 EXP 32 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SHS_HI_RULE k =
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

let S2N_SHS_HI33 = S2N_SHS_HI_RULE 33;;
let S2N_SHS_HI32 = S2N_SHS_HI_RULE 32;;

let S2N_SHS_EQ33 = prove
 (`!av:byte. val(word_sub (word_zx av:int32) (word 33)) = 0 <=> val av = 33`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(ISPEC `av:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN SUBGOAL_THEN `val(av:byte) MOD 2 EXP 32 = val av`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SHS_STACK_NONZERO_BOUND = prove
 (`!sp:int64 k. k < val sp ==> ~(word_sub sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_SUB_EQ_0] THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; NOT_LT] THEN ARITH_TAC);;

let S2N_SHS_SPNZ k =
  let t = subst [mk_small_numeral k,`k:num`]
   `~(word_add (word_sub stackpointer (word 144)) (word k):int64 = word 0)` in
  let e = subst [mk_small_numeral k,`k:num`; mk_small_numeral(144 - k),`j:num`]
   `word_add (word_sub (stackpointer:int64) (word 144)) (word k) =
    word_sub stackpointer (word j)` in
  SUBGOAL_THEN t ASSUME_TAC THENL
   [REWRITE_TAC[WORD_RULE e] THEN
    MATCH_MP_TAC S2N_SHS_STACK_NONZERO_BOUND THEN
    UNDISCH_TAC `1168 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC];;

(* The 24 bytes of the blob copied into the stuffer, as fields             *)

let S2N_SHS_CHAIN_TAC =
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

let S2N_SHS_COPY24_TAC =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
              DEPTH_CONV NUM_ADD_CONV) o
    MATCH_MP S2N_SHS_COPY24 o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    can (find_term ((=) `24`)) (rand(concl th)))) THEN
  S2N_SHS_CHAIN_TAC;;

(* The theorem of s2n_stuffer_raw_write for 32 bytes from the start of a     *)
(* stuffer on a blob of 32 bytes                                             *)

let S2N_SHS_VAL32 = prove
 (`val(word 32:int32) = 32 /\ val(word 0:int32) = 0`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_SHS_RAW_WRITE32 =
  let th = SPECL [`stuffer:int64`; `word 32:int32`; `bdata:int64`;
                  `word 32:int32`; `word 0:int32`; `word 0:int32`]
            S2N_STUFFER_RAW_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `bdata:int64`]
   (REWRITE_RULE[S2N_SHS_VAL32; WORD_ADD_0; ADD_CLAUSES; LT_REFL; LE_0;
                 ARITH_RULE `MAX 0 32 = 32`] th);;

(* The theorem of s2n_ensure_memmove_trace for 8 bytes                       *)

let S2N_SHS_MEMMOVE8 =
  let th = SPECL [`dst:int64`; `src:int64`; `word 8:int64`]
            S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV `val(word 8:int64)` in
  GENL [`dst:int64`; `src:int64`] (REWRITE_RULE[vth] th);;

(* The random as its first 24 bytes and its last 8                           *)

let S2N_SHS_BYTELIST_LENGTH = prove
 (`!(a:int64) k s. LENGTH(read (memory :> bytelist(a,k)) s) = k`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SHS_SPLIT24 = prove
 (`!(a:int64) s l.
     read (memory :> bytelist(a,32)) s = l
     ==> read (memory :> bytelist(a,24)) s = SUB_LIST(0,24) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `32 = 24 + 8`; S2N_SHS_APPEND] THEN
  SIMP_TAC[SUB_LIST_APPEND_LEFT; S2N_SHS_BYTELIST_LENGTH; LE_REFL] THEN
  MESON_TAC[SUB_LIST_LENGTH; S2N_SHS_BYTELIST_LENGTH]);;

let S2N_SHS_JOIN32 = prove
 (`!(a:int64) s l d.
     read (memory :> bytelist(a,24)) s = l /\
     read (memory :> bytes(word_add a (word 24),8)) s = num_of_bytelist d /\
     LENGTH d = 8
     ==> read (memory :> bytelist(a,32)) s = APPEND l d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `32 = 24 + 8`; S2N_SHS_APPEND] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SHS_DOWNGRADE_LENGTH = prove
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

let S2N_SHS_READ_PART = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_extension_send_bytes_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SHS_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SHS_FIELDS9 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,9)) s =
     val(read (memory :> bytes32 a) s) +
     2 EXP 32 * val(read (memory :> bytes32(word_add a (word 4))) s) +
     2 EXP 64 * val(read (memory :> bytes8(word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SHS_VAL_BYTES] THEN
  REWRITE_TAC[ARITH_RULE `9 = 4 + 4 + 1`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let S2N_SHS_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_extension_send_bytes_gcc13_O2 y p (k + m) =
     s2n_extension_send_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_extension_send_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; LEFT_ADD_DISTRIB;
              EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_SHS_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_extension_send_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_extension_send_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1;
           MOD_LT]);;

let S2N_SHS_READ_SPLIT = prove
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
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_SHS_BYTES_SPLIT]);;

let S2N_SHS_PUT_BOUND = prove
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

let S2N_SHS_CONN_JOIN = prove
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
   [GSYM(MATCH_MP S2N_SHS_BYTES_ALL th)]) THEN
  REWRITE_TAC[ARITH_RULE `4280 = 1506 + 32 + 362 + 9 + 2371`] THEN
  REWRITE_TAC[S2N_SHS_BYTES_SPLIT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHS_BYTES_CONV =
  SIMP_CONV[S2N_EXTENSION_SEND_IO_BYTES; S2N_EXTENSION_SEND_PUT_BYTES;
            s2n_server_hello_send_conn_gcc13_O2; ARITH];;

let S2N_SHS_FIELDS_BOUND = prove
 (`!(w:int32) (h:int32) (f:byte).
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f < 2 EXP (8 * 9)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`w:int32`; `h:int32`; `f:byte`] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The constant data of the list of extension types as a predicate of the    *)
(* state (a1 and a2 are the addresses of the pointer to the array and of the *)
(* count in its entry), with the table of the ids, and its preservation by   *)
(* the frame of the function (the simulation drops these quantified facts at *)
(* the first store), as in s2n_server_extensions_send_proof.ml.              *)
(* ------------------------------------------------------------------------- *)

let s2n_shs_data_gcc13_O2 = new_definition
 `s2n_shs_data_gcc13_O2 (pc:num) (a1:int64) (a2:int64) (arr:int64) (n:num)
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

let s2n_shs_frame_gcc13_O2 = new_definition
 `s2n_shs_frame_gcc13_O2 (stackpointer:int64) (conn:int64) (bdata:int64)
                         (bsize:int32) (wc:int32) (ra:int64) (rl:num)
                         (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 1168),1168);
              memory :> bytes(word_add conn (word 1506),32);
              memory :> bytes(word_add conn (word 165),1);
              memory :> bytes(word_add bdata (word(val wc)),
                              val bsize - val wc);
              memory :> bytes(word_add conn (word 1896),13);
              memory :> bytes(word_add conn (word 80),3);
              memory :> bytes(ra,rl);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_SHS_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SHS_DATA_PRESERVED = prove
 (`!pc a1 a2 arr n tys iana resp minv sendf shouldf stackpointer conn bdata
    bsize wc ra rl tlsb.
     val wc <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (a1,8))
         [word_sub stackpointer (word 1168),1168; conn,s2n_connection_size;
          bdata,val bsize; ra,rl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (a2,1))
         [word_sub stackpointer (word 1168),1168; conn,s2n_connection_size;
          bdata,val bsize; ra,rl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 1168),1168; conn,s2n_connection_size;
          bdata,val bsize; ra,rl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 1168),1168; conn,s2n_connection_size;
          bdata,val bsize; ra,rl; tlsb,libs2n_tls_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 1168),1168;
                conn,s2n_connection_size; bdata,val bsize; ra,rl;
                tlsb,libs2n_tls_size])
     ==> !s s'.
           s2n_shs_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
            shouldf s /\
           s2n_shs_frame_gcc13_O2 stackpointer conn bdata bsize wc ra rl tlsb
            s s'
           ==> s2n_shs_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
                shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_shs_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_shs_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_SHS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_SHS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_SHS_READ_FRAME_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (tys:num->int64) j` THEN
    S2N_SHS_READ_FRAME_TAC THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The state at 0x8763c, where the two parts meet: the frame and the saved  *)
(* registers, the fields of the connection that the rest reads, and the     *)
(* random.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SHS_MID =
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
       ==> s2n_shs_data_gcc13_O2 pc
            (word(pc + data_extension_lists +
                  s2n_extension_type_list_size *
                  s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
                  s2n_extension_type_list__extension_types))
            (word(pc + data_extension_lists +
                  s2n_extension_type_list_size *
                  s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av +
                  s2n_extension_type_list__count))
            arr n tys iana resp minv sendf shouldf s) /\
      read (memory :> bytes(xa,xl)) s = xv`;;

let S2N_SHS_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32` || ty = `:byte`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_SHS_DATA_TM =
 `s2n_shs_data_gcc13_O2 pc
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

let S2N_SHS_DATA_AT_TAC s =
  let dt = mk_comb(S2N_SHS_DATA_TM,s) in
  SUBGOAL_THEN dt ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_shs_frame_gcc13_O2")) (concl th))) THEN
    EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_shs_frame_gcc13_O2;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      S2N_SHS_ABBREV_VALS_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC];
    ALL_TAC];;

let S2N_SHS_DATA_NOW_TAC = W(fun (asl,w) -> S2N_SHS_DATA_AT_TAC (rand w));;

(* The list chosen is 1, 2 or 3, and the preservation of its data           *)

let S2N_SHS_LIST123 = prove
 (`!sm hs12 htype mn av.
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 1 \/
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 2 \/
     s2n_server_extensions_list_gcc13_O2 sm hs12 htype mn av = 3`,
  REWRITE_TAC[s2n_server_extensions_list_gcc13_O2] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SHS_PRESERVE_DATA_TAC =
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
    `bdata:int64`; `bsize:int32`; `wc:int32`; `ra:int64`; `rl:num`;
    `tlsb:int64`] S2N_SHS_DATA_PRESERVED) THEN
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
                           `mn:int32`; `av:byte`] S2N_SHS_LIST123) THEN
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

let S2N_SHS_SECURE_TAC =
  FIRST_ASSUM(fun nth ->
    if concl nth = `~(secure:int64 = word 0)` then
      REPEAT(FIRST_X_ASSUM(fun th ->
        if is_imp(concl th) && lhand(concl th) = concl nth
        then STRIP_ASSUME_TAC(MP th nth) else NO_TAC))
    else NO_TAC);;

(* At the start: the parts of the connection that the function does not     *)
(* write, the bound of its bytes, and (for a secure that is not NULL) the    *)
(* data of the list                                                          *)

let S2N_SHS_S0_TAC nonnull =
  FIRST_ASSUM(fun cth ->
    if is_eq(concl cth) &&
       lhand(concl cth) = `read (memory :> bytes(conn:int64,4280)) s0`
    then
      let part (k,m) =
        REWRITE_RULE[WORD_ADD_0]
         (MATCH_MP S2N_SHS_READ_PART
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
     SUBGOAL_THEN (mk_comb(S2N_SHS_DATA_TM,`s0:armstate`)) ASSUME_TAC THENL
      [REWRITE_TAC[s2n_shs_data_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC]
   else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first part, up to 0x8763c: the blob and the stuffer in the frame, the *)
(* random, and the downgrade protection in the cases of the versions.        *)
(* ------------------------------------------------------------------------- *)

let S2N_SHS_WREG_TAC reg k v =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  SUBGOAL_THEN (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->
                                          int32`,[reg; s]),v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

let S2N_SHS_PART1_TAC nonnull =
  let ex = S2N_SHS_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let binit = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sinit = sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rawt = sim S2N_SHS_RAW_WRITE32
  and mm8 = sim S2N_SHS_MEMMOVE8 in
  let spk k = subst [mk_small_numeral k,`k:num`]
    `word_add (word_sub stackpointer (word 144)) (word k):int64` in
  let rest = [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let randfact =
    `read (memory :> bytelist(word_add conn (word 1506),32))` in
  (* The end of a path at 0x8763c *)
  let final =
    (if nonnull then S2N_SHS_DATA_NOW_TAC else ALL_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN
    W(fun (asl,w) ->
      let mcjs,ocjs = partition maychange_term (conjuncts w) in
      if mcjs = [] then ALL_TAC
      else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
      else
        let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
        GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
        CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES]) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    ASM_REWRITE_TAC[s2n_server_hello_random_gcc13_O2] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  (* The copy of the 8 bytes of a downgrade protection at the step k + 1, *)
  (* from the address src, with dth its theorem, and the path to the end   *)
  let downgrade k src dth def =
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SHS_SPLIT24 o check (fun th ->
      is_eq(concl th) && lhand(concl th) = mk_comb(randfact,state k))) THEN
    MP_TAC(REWRITE_RULE[WORD_ADD] (SPECL [`pc:num`; state k] dth)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_neg(mk_eq(src,`word 0:int64`))) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN MATCH_MP_TAC S2N_SHS_PC_NONZERO THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    mm8 ([`word_add conn (word 1530):int64`; src;
          mk_comb(`num_of_bytelist`,def); `pc:num`; `read X30 s`;
          `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
          `el:num`; `ev:num`]) (k + 1) THEN
    ARM_STEPS_TAC ex [k + 2] THEN
    MP_TAC(SPECL [`word_add conn (word 1506):int64`; state(k + 2);
                  `SUB_LIST(0,24) (rnd:byte list)`; def] S2N_SHS_JOIN32) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; S2N_SHS_DOWNGRADE_LENGTH]
    THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN final in
  let pcths = [WORD_ZX_ZX_32_64; S2N_SHS_ZX8; S2N_SHS_HI33; S2N_SHS_HI32]
  and eqths = [WORD_ZX_ZX_32_64; S2N_SHS_ZX8; S2N_SHS_EQ33] in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_SHS_S0_TAC nonnull THEN
  (* The session id as bytes, with its bound, and addresses not NULL *)
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
    check (fun th -> is_eq(concl th) && rand(concl th) = `sid:byte list`)) THEN
  SUBGOAL_THEN `val(sidlen:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `sidlen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  S2N_SHS_SPNZ 56 THEN S2N_SHS_SPNZ 104 THEN S2N_SHS_SPNZ 80 THEN
  MAP_EVERY (fun k ->
    let a = subst [mk_small_numeral k,`k:num`]
      `word_add conn (word k):int64` in
    SUBGOAL_THEN (mk_conj(mk_neg(mk_eq(a,`word 0:int64`)),
                          mk_neg(mk_eq(mk_comb(`val:int64->num`,a),`0`))))
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_EQ_0] THEN MATCH_MP_TAC S2N_SHS_FIELD_NONZERO THEN
      EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC]) [1506; 1530] THEN
  (* The blob of the random, the stuffer on it, the 32 bytes taken, and    *)
  (* the blob of the random data                                           *)
  ARM_STEPS_TAC ex (1--15) THEN S2N_SHS_WREG_TAC `W2` 15 `word 32:int32` THEN
  binit ([spk 56; `word_add conn (word 1506):int64`; `word 32:int32`] @
         rest) 16 THEN
  ARM_STEPS_TAC ex (17--22) THEN
  sinit ([spk 104; spk 56;
          subst [spk 56,`b:int64`] `read (memory :> bytes(b,24)) s`] @
         rest) 23 THEN
  S2N_SHS_COPY24_TAC THEN
  ARM_STEPS_TAC ex (24--30) THEN S2N_SHS_WREG_TAC `W1` 30 `word 32:int32` THEN
  rawt ([spk 104; `word_add conn (word 1506):int64`;
         subst [spk 104,`b:int64`]
          `read (memory :> bytes8 (word_add b (word 36))) s`] @ rest) 31 THEN
  ARM_STEPS_TAC ex (32--35) THEN S2N_SHS_WREG_TAC `W2` 35 `word 32:int32` THEN
  binit ([spk 80; `word_add conn (word 1506):int64`; `word 32:int32`] @
         rest) 36 THEN
  ARM_STEPS_TAC ex (37--41) THEN
  USE_THEN "rand" (fun th ->
    sim th [spk 80; `word_add conn (word 1506):int64`; `read X30 s`;
            `read SP s`] 42) THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[WREG_EXPAND_CLAUSES;
    READ_COMPONENT_COMPOSE; READ_ZEROTOP_32] o
    check (fun th -> concl th = `read W0 s42 = word 0`)) THEN
  ARM_STEPS_TAC ex (43--47) THEN
  ASM_CASES_TAC `33 < val(sv:byte)` THENL
   [S2N_PC_TAC pcths THEN ARM_STEPS_TAC ex (48--51) THEN
    ASM_CASES_TAC `val(av:byte) = 33` THENL
     [(* TLS 1.2: the bytes ending with 01 *)
      S2N_PC_TAC eqths THEN
      ARM_STEPS_TAC ex [52] THEN S2N_ADRP_TAC THEN
      ARM_STEPS_TAC ex (53--55) THEN
      downgrade 55 `word_add (word pc) (word 846680):int64`
       S2N_SHS_DOWNGRADE12 `s2n_server_hello_downgrade_tls12_gcc13_O2`;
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
         S2N_SHS_DOWNGRADE11 `s2n_server_hello_downgrade_tls11_gcc13_O2`]];
    (* A server of TLS 1.2 or below: the random as it is *)
    S2N_PC_TAC pcths THEN final];;

(* ------------------------------------------------------------------------- *)
(* The second part, from 0x8763c: the fields with                            *)
(* s2n_server_hello_write_message, the extensions with the theorem of        *)
(* s2n_server_extensions_send, the flag, and the return.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SHS_TLS_U16_NUM = prove
 (`!l:byte list. LENGTH l = 2 ==> tls_u16 (word(tls_num l)) = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_u16] THEN
  SUBGOAL_THEN `val(word(tls_num l):int16) = tls_num l` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `l:byte list` TLS_NUM_BOUND) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[TLS_UINT_TLS_NUM]]);;

let S2N_SHS_LENGTH_SH = prove
 (`!v r s c m e.
     LENGTH r = 32
     ==> LENGTH(tls_server_hello (ServerHello v r s c m e)) =
         38 + LENGTH s + LENGTH(tls_option tls_extensions e)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_server_hello; ITLIST; APPEND_NIL; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR; LENGTH] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_SHS_MAX2 = prove
 (`!h a x. MAX (MAX h a) (a + x) = MAX h (a + x)`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

(* When no call of the list fails, its extensions fit (as in                 *)
(* s2n_extension_list_send_proof.ml), and the block written is at most the   *)
(* 2 bytes of its length and those extensions                                *)

let S2N_SHS_LENGTH_EXTENSION = prove
 (`!t d. LENGTH(tls_extension(t,d)) = 4 + LENGTH d`,
  REWRITE_TAC[tls_extension; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_SHS_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) l1 l2.
     tls_list e (APPEND l1 l2) = APPEND (tls_list e l1) (tls_list e l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_SHS_BYTES_SUC = prove
 (`!iana resp minv b d av rcv i.
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)) =
     APPEND (tls_list tls_extension
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then tls_extension(iana i,d i) else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; S2N_SHS_TLS_LIST_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; APPEND_NIL]);;

let S2N_SHS_ERROR_FITS = prove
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
  REWRITE_TAC[s2n_els_call_error_gcc13_O2; S2N_SHS_BYTES_SUC;
              LENGTH_APPEND] THEN
  ASM_CASES_TAC `MEM (iana(n:num):int16) s2n_supported_extensions_gcc13_O2`
  THEN
  ASM_CASES_TAC
   `s2n_els_sent_gcc13_O2 (iana(n:num)) (resp n) (minv n) (b n) av rcv` THEN
  ASM_REWRITE_TAC[option_DISTINCT; LENGTH; ADD_CLAUSES;
                  S2N_SHS_LENGTH_EXTENSION] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_ARITH_TAC);;

let S2N_SHS_OPT_LE = prove
 (`!es. LENGTH(tls_option tls_extensions (s2n_server_extensions_gcc13_O2 es))
        <= 2 + LENGTH(tls_list tls_extension es)`,
  GEN_TAC THEN REWRITE_TAC[s2n_server_extensions_gcc13_O2] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[tls_option; tls_extensions; LENGTH; LENGTH_TLS_VECTOR] THEN
  ARITH_TAC);;

(* The sum that the theorem of s2n_server_extensions_send has for the       *)
(* write cursor after the fields, and the bytes of the connection at its    *)
(* call: the random, the fields of handshake.io, and the whole              *)

let S2N_SHS_ASSOC2 = ARITH_RULE `!x y. x + 38 + y + 2 = (x + 38 + y) + 2`;;

let S2N_SHS_IO_FIELDS = prove
 (`!x (w:int32) (h:int32) (f:byte).
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T x w h f) 1900 9 =
     val w + 2 EXP 32 * val h + 2 EXP 64 * val f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_io_gcc13_O2;
              S2N_EXTENSION_SEND_PUT_BYTES] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[S2N_SHS_FIELDS_BOUND]);;

let S2N_SHS_IO_RANDOM = prove
 (`!x (w:int32) (h:int32) (f:byte) r.
     s2n_extension_send_bytes_gcc13_O2
      (s2n_extension_send_io_gcc13_O2 T
        (s2n_server_hello_send_conn_gcc13_O2 x r) w h f) 1506 32 =
     num_of_bytelist r MOD 2 EXP (8 * 32)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[S2N_EXTENSION_SEND_IO_BYTES; ARITH_RULE `1506 + 32 <= 1900`] THEN
  REWRITE_TAC[s2n_server_hello_send_conn_gcc13_O2;
              S2N_EXTENSION_SEND_PUT_BYTES]);;

let S2N_SHS_RANDOM_PART = prove
 (`!(a:int64) r s.
     read (memory :> bytelist(a,32)) s = r
     ==> read (memory :> bytes(a,32)) s =
         num_of_bytelist r MOD 2 EXP (8 * 32)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD_LEN]);;

let S2N_SHS_Y =
 `s2n_extension_send_io_gcc13_O2 T
   (s2n_server_hello_send_conn_gcc13_O2 cc
     (s2n_server_hello_random_gcc13_O2 sv av rnd))
   (word(val(wc:int32) + 38 + val(sidlen:byte)))
   (word(MAX (val(hwm:int32)) (val wc + 38 + val sidlen))) (fl:byte)`;;

let S2N_SHS_JOIN_TAC s =
  let g = mk_eq(mk_comb(`read (memory :> bytes(conn:int64,4280))`,s),
                S2N_SHS_Y) in
  let part = CONV_TAC(RAND_CONV S2N_SHS_BYTES_CONV) THEN ASM_REWRITE_TAC[] in
  SUBGOAL_THEN g ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SHS_CONN_JOIN THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[s2n_extension_send_io_gcc13_O2;
                  s2n_server_hello_send_conn_gcc13_O2] THEN
      MATCH_MP_TAC S2N_SHS_PUT_BOUND THEN
      CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_SHS_PUT_BOUND THEN
      CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
      part;
      REWRITE_TAC[S2N_SHS_IO_RANDOM] THEN
      MATCH_MP_TAC S2N_SHS_RANDOM_PART THEN ASM_REWRITE_TAC[];
      part;
      REWRITE_TAC[S2N_SHS_IO_FIELDS; S2N_SHS_FIELDS9] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
      part];
    ALL_TAC];;

let S2N_SHS_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN S2N_SHS_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* The call of s2n_server_hello_write_message (at the step 3) and the exit  *)
(* after an error of the call before the step k                             *)

let S2N_SHS_WCALL secure cs c =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SHS_EXEC,
    S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; secure; cs; `av:byte`; `sidlen:byte`; `sid:byte list`;
    `s2n_server_hello_random_gcc13_O2 sv av rnd`; c; `bdata:int64`;
    `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 3;;

let S2N_SHS_ERREXIT k =
  ARM_STEPS_TAC S2N_SHS_EXEC ((k + 1)--(k + 8)) THEN S2N_SHS_FINAL_TAC;;

(* The start: the bound of the session id and the lengths of the lists      *)

let S2N_SHS_START2_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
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
    ALL_TAC];;

(* A NULL secure: the error of s2n_server_hello_write_message, with the     *)
(* cipher suite as a ghost (it is not read)                                 *)

let S2N_SHS_PART2_NULL_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `secure:int64 = word 0`)) THEN
  REWRITE_TAC[] THEN S2N_SHS_START2_TAC THEN
  ARM_STEPS_TAC S2N_SHS_EXEC (1--2) THEN
  SUBGOAL_THEN
   `?c0:int16.
      read (memory :> bytelist(word_add (read (memory :> bytes64 (word 0))
                                          s2) (word 24),2)) s2 =
      tls_u16 c0`
  (X_CHOOSE_TAC `c0:int16`) THENL
   [EXISTS_TAC `word(tls_num(read (memory :> bytelist(word_add
      (read (memory :> bytes64 (word 0)) s2) (word 24),2)) s2)):int16` THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_SHS_TLS_U16_NUM THEN
    REWRITE_TAC[S2N_SHS_BYTELIST_LENGTH];
    ALL_TAC] THEN
  S2N_SHS_WCALL `word 0:int64` `read (memory :> bytes64 (word 0)) s`
   `c0:int16` THEN
  S2N_SHS_ERREXIT 3;;

(* The facts at the call of s2n_server_extensions_send (the step 8): the    *)
(* data of the list, the bytes of the connection, the stack, the stuffer    *)
(* not NULL, the types separate from the frames, and the room               *)

let S2N_SHS_CALL_SETUP_TAC =
  S2N_SHS_DATA_AT_TAC `s7:armstate` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_shs_data_gcc13_O2] o
    check (fun th -> concl th = mk_comb(S2N_SHS_DATA_TM,`s7:armstate`))) THEN
  S2N_SHS_JOIN_TAC `s7:armstate` THEN
  SUBGOAL_THEN `464 <= val(word_sub stackpointer (word 144):int64)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `1168 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_SHS_FIELD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ALL (nonoverlapping ((tys:num->int64) j,40))
             [word_sub (word_sub stackpointer (word 144)) (word 464),464;
              tlsb,libs2n_tls_size; conn,s2n_connection_size;
              word_add conn (word 1872),40; bdata:int64,val(bsize:int32)]`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "nonoverlapping")) (concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th)))) THEN
    ASM_REWRITE_TAC[ALL] THEN ABBREV_TAC `t = (tys:num->int64) j` THEN
    REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(bsize:int32) <
    (val(wc:int32) + 38 + val(sidlen:byte)) + 2 + s2n_els_room_gcc13_O2 d n
    ==> ~bit 1 (fl:byte)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_els_room_gcc13_O2")) (lhand(concl th)) &&
      rand(concl th) = `~bit 1 (fl:byte)`)) THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC];;

let S2N_SHS_VALFACT_TAC tm =
  FIRST_X_ASSUM(fun th ->
    if concl th = tm then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC);;

let S2N_SHS_PART2_TAC =
  let ex = S2N_SHS_EXEC in
  let a = `val(wc:int32) + 38 + val(sidlen:byte)` in
  let es = `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n` in
  let ext = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `word_add conn (word 1872):int64`; `T`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `n:num`; `arr:int64`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `d:num->byte list`; `err:num->num`;
    `s2n_server_hello_send_conn_gcc13_O2 cc
      (s2n_server_hello_random_gcc13_O2 sv av rnd)`;
    `av:byte`; `rcv:num`; `snt:num`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `word(val(wc:int32) + 38 + val(sidlen:byte)):int32`;
    `word(MAX (val(hwm:int32))
               (val(wc:int32) + 38 + val(sidlen:byte))):int32`;
    `fl:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `xa:int64`; `xl:num`; `xv:num`] 8 in
  let vfact = subst [a,`a:num`] `val(word a:int32) = a`
  and mfact = subst [a,`a:num`]
    `val(word(MAX (val(hwm:int32)) a):int32) = MAX (val hwm) a` in
  let exterr =
    ext THEN ARM_STEPS_TAC ex (9--16) THEN S2N_SHS_VALFACT_TAC vfact THEN
    S2N_SHS_FINAL_TAC in
  REWRITE_TAC[S2N_SHS_ASSOC2] THEN S2N_SHS_START2_TAC THEN
  S2N_SHS_SECURE_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32) /\
                (val bsize < val wc + 38 + val(sidlen:byte)
                 ==> ~bit 1 (fl:byte))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `val(wc:int32) <= val(hwm:int32)` THEN
      UNDISCH_TAC `val(hwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        rand(concl th) = `~bit 1 (fl:byte)`)) THEN
      UNDISCH_TAC `val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)`
      THEN ARITH_TAC];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--2) THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THENL
   [(* The 2 bytes of the version do not fit *)
    SUBGOAL_THEN `val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte) /\
                  val bsize < (val wc + 38 + val sidlen) + 2`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_SHS_WCALL `secure:int64` `cs:int64` `c:int16` THEN
    S2N_SHS_ERREXIT 3;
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
    SUBGOAL_THEN
     `val(bsize:int32) < (val(wc:int32) + 38 + val(sidlen:byte)) + 2`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    S2N_SHS_WCALL `secure:int64` `cs:int64` `c:int16` THEN
    S2N_SHS_ERREXIT 3;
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
  S2N_SHS_WCALL `secure:int64` `cs:int64` `c:int16` THEN
  ARM_STEPS_TAC ex (4--7) THEN
  S2N_SHS_CALL_SETUP_TAC THEN
  (* The cases of the theorem of s2n_server_extensions_send *)
  ASM_CASES_TAC
   `val(bsize:int32) < (val(wc:int32) + 38 + val(sidlen:byte)) + 2` THENL
   [exterr; ALL_TAC] THEN
  ASM_CASES_TAC
   `s2n_els_error_gcc13_O2 iana resp minv b d err av rcv (val(bsize:int32))
     ((val(wc:int32) + 38 + val(sidlen:byte)) + 2) n = NONE` THENL
   [ALL_TAC; exterr] THEN
  ASM_CASES_TAC
   `2 EXP 16 <= LENGTH(tls_list tls_extension
                        (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n))`
  THENL [exterr; ALL_TAC] THEN
  (* The extensions are written: the bytes of the ServerHello, the flag    *)
  (* and the return                                                        *)
  SUBGOAL_THEN
   (subst [a,`a:num`; es,`es:tls_exts`]
     `a + LENGTH(tls_option tls_extensions
                  (s2n_server_extensions_gcc13_O2 es)) <= val(bsize:int32)`)
  ASSUME_TAC THENL
   [MP_TAC(SPEC es S2N_SHS_OPT_LE) THEN
    MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                  `b:num->bool`; `d:num->byte list`; `err:num->num`;
                  `av:byte`; `rcv:num`; `val(bsize:int32)`;
                  `(val(wc:int32) + 38 + val(sidlen:byte)) + 2`; `n:num`]
                 S2N_SHS_ERROR_FITS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC
         `~(val(bsize:int32) < (val(wc:int32) + 38 + val(sidlen:byte)) + 2)`
        THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ARITH_TAC];
    ALL_TAC] THEN
  ext THEN ARM_STEPS_TAC ex (9--16) THEN
  S2N_SHS_VALFACT_TAC vfact THEN S2N_SHS_VALFACT_TAC mfact THEN
  MP_TAC(SPECL [`38 + val(sidlen:byte)`;
                `word_add bdata (word(val(wc:int32))):int64`;
                mk_comb(`LENGTH:byte list->num`,
                  mk_comb(`tls_option tls_extensions`,
                    mk_comb(`s2n_server_extensions_gcc13_O2`,es)));
                `s16:armstate`] S2N_SHS_APPEND) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[GSYM S2N_SERVER_HELLO_WRITE_MESSAGE_TLS_SERVER_HELLO] THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; S2N_SHS_MAX2;
                              GSYM ADD_ASSOC]) THEN
  ASM_SIMP_TAC[S2N_SHS_LENGTH_SH] THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
  S2N_SHS_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof: the error report for a NULL connection, then the two parts,    *)
(* for a NULL secure and not.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_HELLO_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SHS_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `secure:int64`; `cs:int64`; `sv:byte`;
    `av:byte`; `sidlen:byte`; `sid:byte list`; `c:int16`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `cc:num`; `rnd:byte list`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `n:num`; `arr:int64`; `tys:num->int64`;
    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
    `sendf:num->int64`; `shouldf:num->int64`; `b:num->bool`;
    `d:num->byte list`; `err:num->num`; `rcv:num`; `snt:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ra:int64`;
    `rl:num`; `xa:int64`; `xl:num`; `xv:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbig,rest = CONJ_PAIR rest in
    let nlt,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let lrnd,rest = CONJ_PAIR rest in
    let rndc,rest = CONJ_PAIR rest in
    let cbs,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbig THEN ASSUME_TAC nlt THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN ASSUME_TAC mmc THEN
    ASSUME_TAC msc THEN ASSUME_TAC lrnd THEN
    LABEL_TAC "rand"
     (REWRITE_RULE[s2n_server_hello_send_random_contract_gcc13_O2; lrnd]
       rndc) THEN
    ASSUME_TAC cbs THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL connection: the error report *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN S2N_SHS_ERROR_TAC (ex,cs) 1 0 5 THEN
    ARM_STEPS_TAC ex (34--38) THEN S2N_FINAL_TAC THEN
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
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ASM_CASES_TAC `secure:int64 = word 0` THENL
   [ENSURES_SEQUENCE_TAC `pc + 0x8763c` S2N_SHS_MID THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN S2N_SHS_PART1_TAC false;
      S2N_SHS_PART2_NULL_TAC];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(secure:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    S2N_SHS_PRESERVE_DATA_TAC THEN
    ENSURES_SEQUENCE_TAC `pc + 0x8763c` S2N_SHS_MID THEN CONJ_TAC THENL
     [S2N_SHS_PART1_TAC true; S2N_SHS_PART2_TAC]]);;
