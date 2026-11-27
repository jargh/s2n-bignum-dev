(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_hello_write_message_spec.ml: the error *)
(* reports for a NULL connection and a NULL secure, the two bytes of the     *)
(* version (CMP and CSEL for the minimum with 33, then the division by 10 by *)
(* the multiplication by 0xcccccccd) stored in the frame, and the six calls  *)
(* of s2n_stuffer_write_bytes and s2n_stuffer_write_uint8, each followed by  *)
(* the return of -1 if it fails.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_write_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_server_hello_write_message"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: chains of zero extensions and a conversion that removes them; the *)
(* values of zero extensions and of small words; the two bytes of the        *)
(* version, as the code computes them from apv, checked for all 256 values   *)
(* of apv; the version as two bytes; the buffer in the frame and the fields  *)
(* are not NULL; the cursor and the high water mark after a write; and the   *)
(* bytes written, assembled into the fields of the ServerHello.             *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_WRITE_MESSAGE_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_ZX_CONV =
  SIMP_CONV[S2N_SERVER_HELLO_WRITE_MESSAGE_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_SERVER_HELLO_WRITE_MESSAGE_VAL_ZX = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_VAL_WORD = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

(* The bytes of the version: |- e = rhs for a term e in the byte apv, by     *)
(* the evaluation of the 256 cases.                                          *)

let S2N_SERVER_HELLO_WRITE_MESSAGE_BYTE_RULE e rhs =
  let n = `n:num` in
  let e' = vsubst [`word n:byte`,`apv:byte`] e
  and rhs' = subst [n,`val(apv:byte)`] rhs in
  let th = prove
   (mk_forall(n,mk_imp(`n < 256`,mk_eq(e',rhs'))),
    CONV_TAC(EXPAND_CASES_CONV THENC
             REPEATC(CHANGED_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV THENC
                                  INT_REDUCE_CONV THENC REWRITE_CONV[])))) in
  let th1 = REWRITE_RULE[WORD_VAL] (SPEC `val(apv:byte)` th) in
  GEN `apv:byte`
   (MP th1 (CONV_RULE NUM_REDUCE_CONV
             (REWRITE_RULE[DIMINDEX_8] (ISPEC `apv:byte` VAL_BOUND))));;

let S2N_SERVER_HELLO_WRITE_MESSAGE_MIN33 =
  `(if ~(&(val (apv:byte)) - &33:int =
         &(val (word_sub (word_zx apv:int32) (word 33))) /\
         ~(val (word_sub (word_zx apv:int32) (word 33)) = 0))
    then word_zx apv else word 33):int32`;;

let S2N_SERVER_HELLO_WRITE_MESSAGE_QUOT =
  subst [S2N_SERVER_HELLO_WRITE_MESSAGE_MIN33,`m:int32`]
   `word_zx (word_ushr (word (0 + val (word_and (m:int32) (word 255)) *
                              3435973837):int64) 35):byte`;;

let S2N_SERVER_HELLO_WRITE_MESSAGE_BYTE0 =
  S2N_SERVER_HELLO_WRITE_MESSAGE_BYTE_RULE
   S2N_SERVER_HELLO_WRITE_MESSAGE_QUOT
   `word(MIN (val(apv:byte)) 33 DIV 10):byte`;;

let S2N_SERVER_HELLO_WRITE_MESSAGE_BYTE1 =
  let q = subst [S2N_SERVER_HELLO_WRITE_MESSAGE_MIN33,`m:int32`]
   `word_zx (word_ushr (word (0 + val (word_and (m:int32) (word 255)) *
                              3435973837):int64) 35):int32` in
  S2N_SERVER_HELLO_WRITE_MESSAGE_BYTE_RULE
   (subst [S2N_SERVER_HELLO_WRITE_MESSAGE_MIN33,`m:int32`; q,`q:int32`]
     `word_zx (word_sub (word_and (m:int32) (word 255))
                        (word_shl (word_add q (word_shl q 2)) 1)):byte`)
   `word(MIN (val(apv:byte)) 33 MOD 10):byte`;;

let S2N_SERVER_HELLO_WRITE_MESSAGE_U16 = prove
 (`!q r. q < 256 /\ r < 256
         ==> tls_u16 (word(256 * q + r)) = [word q; word r]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_u16; tls_uint; ARITH_RULE `2 = SUC(SUC 0)`;
              bytelist_of_num; REVERSE; APPEND] THEN
  SUBGOAL_THEN `val(word (256 * q + r):int16) = 256 * q + r` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(256 * q + r) DIV 256 = q /\ (256 * q + r) MOD 256 = r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r:num`;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num`] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]]);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_VERSION = prove
 (`!apv:byte.
     tls_u16
      (word(256 * (MIN (val apv) 33 DIV 10) + MIN (val apv) 33 MOD 10)) =
     [word(MIN (val apv) 33 DIV 10); word(MIN (val apv) 33 MOD 10)]`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SERVER_HELLO_WRITE_MESSAGE_U16 THEN
  MP_TAC(SPECL [`MIN (val(apv:byte)) 33`; `10`] MOD_LT_EQ) THEN
  REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_BUF_NONZERO = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 48)) (word 40) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub (sp:int64) (word 48)) (word 40) =
                         word_sub sp (word 8)`; WORD_SUB_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_FIELD_NONZERO = prove
 (`!(a:int64) k n. (~(val a = 0) \/ 0 < k) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN
   `k MOD 2 EXP 64 = k /\ (val(a:int64) + k) MOD 2 EXP 64 = val a + k`
  (fun th -> REWRITE_TAC[th]) THEN
  TRY(CONJ_TAC THEN MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_WADD = prove
 (`(!(w:int32) k. word_add w (word k) = word(val w + k)) /\
   (!w k m. word_add (word(w + k):int32) (word m) = word(w + (k + m)))`,
  CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]]);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_HWM = prove
 (`!(h:int32) a b c.
     a <= b /\ b < 2 EXP 32 /\ b = c
     ==> word(MAX (val(word(MAX (val h) a):int32)) b):int32 =
         word(MAX (val h) c)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `val(word(MAX (val(h:int32)) a):int32) = MAX (val h) a`
  SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_SERVER_HELLO_WRITE_MESSAGE_VAL_WORD THEN
    MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32; MAX] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[MAX] THEN ASM_ARITH_TAC]);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_BYTELIST2 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,2)) s =
     [read (memory :> bytes8 a) s;
      read (memory :> bytes8 (word_add a (word 1))) s]`,
  REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; BYTES8_ELEMENT; READ_ELEMENT]);;

let S2N_SERVER_HELLO_WRITE_MESSAGE_ASSEMBLE = prove
 (`!(a:int64) w (sidlen:byte) v0 v1 r sid cb s.
     LENGTH r = 32 /\ LENGTH sid = val sidlen /\ LENGTH cb = 2 /\
     read (memory :> bytes(word_add a (word w),2)) s =
     num_of_bytelist [v0;v1] /\
     read (memory :> bytes(word_add a (word(w + 2)),32)) s =
     num_of_bytelist r /\
     read (memory :> bytes8(word_add a (word(w + 34)))) s = sidlen /\
     read (memory :> bytes(word_add a (word(w + 35)),val sidlen)) s =
     num_of_bytelist sid /\
     read (memory :> bytes(word_add a (word(w + 35 + val sidlen)),2)) s =
     num_of_bytelist cb /\
     read (memory :> bytes8(word_add a (word(w + 37 + val sidlen)))) s =
     word 0
     ==> read (memory :> bytelist(word_add a (word w),38 + val sidlen)) s =
         ITLIST APPEND [[v0;v1]; r; tls_vector 1 sid; cb; [word 0]] []`,
  let append = prove
   (`!m (a:int64) n s.
       read (memory :> bytelist(a,m + n)) s =
       APPEND (read (memory :> bytelist(a,m)) s)
              (read (memory :> bytelist(word_add a (word m),n)) s)`,
    INDUCT_TAC THEN
    REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
                APPEND; WORD_ADD_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    REWRITE_TAC[ADD1; ADD_SYM])
  and one = prove
   (`!(a:int64) s.
       read (memory :> bytelist(a,1)) s = [read (memory :> bytes8 a) s]`,
    REWRITE_TAC[num_CONV `1`; READ_COMPONENT_COMPOSE; bytelist_clauses;
                BYTES8_ELEMENT; READ_ELEMENT]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `38 + n = 2 + 32 + 1 + n + 2 + 1`] THEN
  REWRITE_TAC[append] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; one] THEN
  REWRITE_TAC[ARITH_RULE `2 + 32 + 1 + n = 35 + n`;
              ARITH_RULE `2 + 32 + 1 + n + 2 = 37 + n`] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  SUBGOAL_THEN `LENGTH [v0:byte; v1] = 2` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:int64) k (l:byte list).
      LENGTH l = k /\ read (memory :> bytes(x,k)) s = num_of_bytelist l
      ==> read (memory :> bytelist(x,k)) s = l`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [MESON_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ITLIST; APPEND; tls_vector; APPEND_NIL] THEN
  REWRITE_TAC[tls_uint; num_CONV `1`; bytelist_of_num; REVERSE; APPEND] THEN
  MP_TAC(ISPEC `sidlen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT; WORD_VAL]);;

(* The statement of s2n_stuffer_write_bytes for a size of zero              *)

let S2N_SERVER_HELLO_WRITE_MESSAGE_WRITE_BYTES0 =
  let th = S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = SPEC `word 0:int32` (SPECL [`stuffer:int64`; `data:int64`] th) in
  GENL [`stuffer:int64`; `data:int64`]
   (REWRITE_RULE[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] th1);;

(* ------------------------------------------------------------------------- *)
(* The proof. The callees are used with the stuffer handshake.io, at         *)
(* conn + 1872, and the write cursor before each write in the form           *)
(* word(val wc + k), with k the bytes written before it (2, 34, 35,          *)
(* 35 + val sidlen, 37 + val sidlen); the other fields of the stuffer are    *)
(* given by their values in the state of the call. The cases of the frame    *)
(* are split first; those of a NULL address of the bytes (after the first    *)
(* write), of the write that does not fit, and of an empty session id (for   *)
(* which the fourth write does nothing) are split on the way.                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wb = sim S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wb0 = sim S2N_SERVER_HELLO_WRITE_MESSAGE_WRITE_BYTES0
  and w8 = sim S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and zxconv = S2N_SERVER_HELLO_WRITE_MESSAGE_ZX_CONV
  and vzx = S2N_SERVER_HELLO_WRITE_MESSAGE_VAL_ZX
  and vword = S2N_SERVER_HELLO_WRITE_MESSAGE_VAL_WORD
  and nonzero = S2N_SERVER_HELLO_WRITE_MESSAGE_FIELD_NONZERO in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let off k = mk_binop `(+):num->num->num` `val(wc:int32)` k in
  let wk k = mk_comb(`word:num->int32`,off k) in
  (* The bounds on the write cursor in the cases                           *)
  let b2 = `~(val(bsize:int32) < val(wc:int32) + 2)`
  and b34 = `~(val(bsize:int32) < val(wc:int32) + 34)`
  and b35 = `~(val(bsize:int32) < val(wc:int32) + 35)`
  and b4 = `~(val(bsize:int32) < val(wc:int32) + 35 + val(sidlen:byte))`
  and b5 = `~(val(bsize:int32) < val(wc:int32) + 37 + val(sidlen:byte))`
  and b6 = `~(val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte))`
  and f34 = `val(bsize:int32) < val(wc:int32) + 34`
  and f35 = `val(bsize:int32) < val(wc:int32) + 35`
  and f4 = `val(bsize:int32) < val(wc:int32) + 35 + val(sidlen:byte)`
  and f5 = `val(bsize:int32) < val(wc:int32) + 37 + val(sidlen:byte)`
  and f6 = `val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)`
  and sid0 = `word_zx (sidlen:byte):int32 = word 0` in
  (* The facts about the offset k of the write cursor and the size m of a  *)
  (* write that fits (fits = true) or not, from the facts facts            *)
  let kfacts facts fits k m =
    let a = off k in
    let arith = subst [a,`a:num`; m,`m:num`]
     (if fits
      then `a < 2 EXP 32 /\ a <= val(bsize:int32) /\ ~(val bsize < a + m)`
      else `a < 2 EXP 32 /\ a <= val(bsize:int32) /\ val bsize < a + m`) in
    SUBGOAL_THEN arith STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      MAP_EVERY UNDISCH_TAC facts THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     (subst [a,`a:num`] `val(word a:int32) = a /\ ~(word a:int32 = word 0)`)
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC vword THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC];
      ALL_TAC] in
  (* The value of a component in the current state in the form v          *)
  let cfix c v prover =
    W(fun (asl,w) ->
      let rt = mk_comb(mk_icomb(`read:(A,B)component->A->B`,c),rand w) in
      let th = snd(find (fun (_,th) ->
                 is_eq(concl th) && lhand(concl th) = rt) asl) in
      SUBGOAL_THEN (mk_eq(rhs(concl th),v))
       (fun eth -> FIRST_X_ASSUM(fun th' ->
          if concl th' = concl th then ASSUME_TAC(TRANS th' eth)
          else NO_TAC)) THENL
       [prover; ALL_TAC]) in
  (* val sidlen = 0 from the case of an empty session id                   *)
  let sidzero =
    FIRST_ASSUM(MP_TAC o check (fun th -> concl th = sid0)) THEN
    REWRITE_TAC[GSYM VAL_EQ_0; vzx] THEN DISCH_THEN SUBST1_TAC in
  let wcomp = `memory :> bytes32 (word_add (conn:int64) (word 1900))`
  and hcomp = `memory :> bytes32 (word_add (conn:int64) (word 1904))` in
  let wcanon k =
    cfix wcomp (wk k)
     (REWRITE_TAC[S2N_SERVER_HELLO_WRITE_MESSAGE_WADD; word_zx] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      REWRITE_TAC[ARITH_RULE `(35 + s) + 2 = 37 + s`;
                  ARITH_RULE `(37 + s) + 1 = 38 + s`] THEN
      TRY(sidzero THEN REWRITE_TAC[ADD_CLAUSES]))
  and hcanon bnd k =
    cfix hcomp (subst [off k,`b:num`] `word(MAX (val(hwm:int32)) b):int32`)
     (FIRST
       [MATCH_MP_TAC S2N_SERVER_HELLO_WRITE_MESSAGE_HWM THEN
        MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN UNDISCH_TAC bnd THEN ARITH_TAC;
        sidzero THEN REWRITE_TAC[ADD_CLAUSES]]) in
  (* A register fact for W1 (8 bits) or W2 (32 bits) at the call k        *)
  let u8fact k u =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`; u,`u:byte`]
                   `read (W1 :> bottom_16 :> bottom_8) s = u`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
      ALL_TAC]
  and w2fact k v =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] (mk_eq(`read W2 s`,v)))
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN TRY(CONV_TAC zxconv) THEN ASM_REWRITE_TAC[] THEN
      TRY(CONV_TAC WORD_REDUCE_CONV);
      ALL_TAC] in
  let ghosts k =
    [`bdata:int64`; `bsize:int32`; wk k;
     `read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s`;
     `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s`] in
  let rest = [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let io = `word_add conn (word 1872):int64` in
  let wbcall k data size kk x =
    wb ([io; data; size] @ ghosts kk @ [x] @ rest) k
  and w8call k u kk = w8 ([io; u] @ ghosts kk @ rest) k in
  (* The two bytes of the version in the frame, as a number                *)
  let spb k = subst [mk_small_numeral k,`k:num`]
   `word_add (word_sub stackpointer (word 48)) (word k):int64` in
  let verbytes =
    RULE_ASSUM_TAC(fun th ->
      let c = concl th in
      if is_eq c &&
         (match lhand c with
            Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),
                      Const("memory",_)),Comb(Const("bytes8",_),a))),_) ->
              a = spb 40 || a = spb 41
          | _ -> false)
      then CONV_RULE(RAND_CONV(zxconv THENC REWRITE_CONV[vzx] THENC
                     REWRITE_CONV[S2N_SERVER_HELLO_WRITE_MESSAGE_BYTE0;
                                  S2N_SERVER_HELLO_WRITE_MESSAGE_BYTE1])) th
      else th) THEN
    SUBGOAL_THEN (subst [spb 40,`a:int64`]
     `read (memory :> bytelist(a,2)) s25 =
      [word(MIN (val(apv:byte)) 33 DIV 10); word(MIN (val apv) 33 MOD 10)]`)
     (STRIP_ASSUME_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES]) THENL
     [REWRITE_TAC[S2N_SERVER_HELLO_WRITE_MESSAGE_BYTELIST2;
                  GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  (* The facts of memory as bytelist turned into facts as bytes            *)
  let bl2bytes =
    ASSUM_LIST(fun ths ->
      MAP_EVERY (fun th ->
        let c = concl th in
        if is_eq c &&
           (match lhand c with
              Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),
                     Const("memory",_)),Comb(Const("bytelist",_),_))),_) ->
                true
            | _ -> false)
        then STRIP_ASSUME_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th)
        else ALL_TAC) ths) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN bl2bytes in
  (* The six calls, at the steps 26, 32, 37, 43, 51 and 56               *)
  let call1 =
    preserve THEN ARM_STEPS_TAC ex (1--25) THEN verbytes THEN
    w2fact 26 `word 2:int32` THEN
    wb ([io; spb 40; `word 2:int32`; `bdata:int64`; `bsize:int32`;
         `wc:int32`; `hwm:int32`; `fl:byte`;
         `num_of_bytelist [word(MIN (val(apv:byte)) 33 DIV 10);
                           word(MIN (val apv) 33 MOD 10)]`] @ rest) 26
  and call2 =
    ARM_STEPS_TAC ex (27--31) THEN wcanon `2` THEN
    w2fact 32 `word 32:int32` THEN
    wbcall 32 `word_add conn (word 1506):int64` `word 32:int32` `2`
     `num_of_bytelist r`
  and call3 bnd =
    ARM_STEPS_TAC ex (33--36) THEN wcanon `34` THEN hcanon bnd `34` THEN
    u8fact 37 `sidlen:byte` THEN w8call 37 `sidlen:byte` `34`
  and call4 bnd z =
    ARM_STEPS_TAC ex (38--42) THEN wcanon `35` THEN hcanon bnd `35` THEN
    (if z then
       w2fact 43 `word 0:int32` THEN
       wb0 ([io; `word_add conn (word 128):int64`] @ ghosts `35` @
            [`0`] @ rest) 43
     else
       w2fact 43 `word_zx (sidlen:byte):int32` THEN
       wbcall 43 `word_add conn (word 128):int64`
        `word_zx (sidlen:byte):int32` `35` `num_of_bytelist sid`)
  and call5 bnd =
    ARM_STEPS_TAC ex (44--50) THEN wcanon `35 + val(sidlen:byte)` THEN
    hcanon bnd `35 + val(sidlen:byte)` THEN w2fact 51 `word 2:int32` THEN
    wbcall 51 `word_add cs (word 24):int64` `word 2:int32`
     `35 + val(sidlen:byte)` `num_of_bytelist (tls_u16 c)`
  and call6 bnd =
    ARM_STEPS_TAC ex (52--55) THEN wcanon `37 + val(sidlen:byte)` THEN
    hcanon bnd `37 + val(sidlen:byte)` THEN
    u8fact 56 `word 0:byte` THEN
    w8call 56 `word 0:byte` `37 + val(sidlen:byte)`
  and errexit k =
    ARM_STEPS_TAC ex ((k + 1)--(k + 6)) THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  (* The same (after the last call, the sign of its result is returned)    *)
  (* with the values of the cursor, the size and the length of the session *)
  (* id abstracted, so that the arithmetic of the frame (which leaves out   *)
  (* facts with val) can use the facts about them                          *)
  let errexit_mid k =
    (if k = 56 then ARM_STEPS_TAC ex (57--60)
     else ARM_STEPS_TAC ex ((k + 1)--(k + 6))) THEN
    MAP_EVERY (fun (v,t) ->
       ABBREV_TAC (mk_eq(v,t)) THEN
       FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])))
     [`nb:num`,`val(bsize:int32)`; `nw:num`,`val(wc:int32)`;
      `ns:num`,`val(sidlen:byte)`] THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  (* The case of an empty session id, and the facts for the fourth write  *)
  let sidcases tac =
    ASM_CASES_TAC `sidlen:byte = word 0` THENL
     [SUBGOAL_THEN sid0 ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
      (* The case assumption itself would rewrite sidlen in the callees    *)
      FIRST_X_ASSUM(fun th ->
        if concl th = `sidlen:byte = word 0` then ALL_TAC else NO_TAC) THEN
      tac true;
      SUBGOAL_THEN `val(word_zx (sidlen:byte):int32) = val sidlen /\
                    ~(word_zx sidlen:int32 = word 0)` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[vzx; GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[VAL_EQ_0];
        ALL_TAC] THEN
      tac false] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `secure:int64`; `cs:int64`; `apv:byte`;
    `sidlen:byte`; `sid:byte list`; `r:byte list`; `c:int16`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  (* A NULL connection or secure: the error reports *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `secure:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(secure:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Facts for all the calls *)
  MP_TAC(SPEC `stackpointer:int64` S2N_SERVER_HELLO_WRITE_MESSAGE_BUF_NONZERO)
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`conn:int64`; mk_small_numeral k; `4280`] nonzero) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC)
   [1872; 1506; 128] THEN
  MP_TAC(SPECL [`cs:int64`; `24`; `104`] nonzero) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word 2:int32) = 2 /\ ~(word 2:int32 = word 0) /\
    val(word 32:int32) = 32 /\ ~(word 32:int32 = word 0)`
  STRIP_ASSUME_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(ISPEC `sidlen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  (* The version does not fit: the error of the first call *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    call1 THEN errexit 26;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `bdata:int64 = word 0 /\ wc:int32 = word 0 \/
    val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)`
  THEN ASM_REWRITE_TAC[] THENL
   [(* The frame of the errors after the first write: its failure for a  *)
    (* NULL address, or a later write that does not fit                   *)
    call1 THEN
    ASM_CASES_TAC `bdata:int64 = word 0 /\ wc:int32 = word 0` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
                    check (is_cond o concl)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES;
                                  SUB_0]) THEN
      REWRITE_TAC[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; SUB_0] THEN
      errexit_mid 26;
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[EQF_INTRO(ASSUME
        `~(bdata:int64 = word 0 /\ wc:int32 = word 0)`)] o
      check (is_cond o concl)) THEN
    SUBGOAL_THEN f6 ASSUME_TAC THENL
     [UNDISCH_TAC
       `bdata:int64 = word 0 /\ wc:int32 = word 0 \/
        val(bsize:int32) < val(wc:int32) + 38 + val(sidlen:byte)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = f6)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC f34 THENL
     [kfacts [b2; f34] false `2` `32` THEN call2 THEN errexit_mid 32;
      ALL_TAC] THEN
    kfacts [b34] true `2` `32` THEN call2 THEN
    ASM_CASES_TAC f35 THENL
     [kfacts [b34; f35] false `34` `1` THEN call3 b34 THEN errexit_mid 37;
      ALL_TAC] THEN
    kfacts [b35] true `34` `1` THEN call3 b35 THEN
    sidcases (fun z ->
      (if z then
         SUBGOAL_THEN b4 ASSUME_TAC THENL
          [UNDISCH_TAC b35 THEN sidzero THEN REWRITE_TAC[ADD_CLAUSES];
           ALL_TAC]
       else
         ASM_CASES_TAC f4 THENL
          [kfacts [b35; f4] false `35` `val(sidlen:byte)` THEN
           call4 b35 z THEN errexit_mid 43;
           kfacts [b4] true `35` `val(sidlen:byte)`]) THEN
      call4 b4 z THEN
      ASM_CASES_TAC f5 THENL
       [kfacts [b4; f5] false `35 + val(sidlen:byte)` `2` THEN call5 b4 THEN
        errexit_mid 51;
        ALL_TAC] THEN
      kfacts [b5] true `35 + val(sidlen:byte)` `2` THEN call5 b5 THEN
      kfacts [b5; f6] false `37 + val(sidlen:byte)` `1` THEN call6 b5 THEN
      errexit_mid 56);
    ALL_TAC] THEN
  (* All the writes succeed *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    is_disj(dest_neg(concl th)))) THEN
  REWRITE_TAC[TAUT `~(a \/ b) <=> ~a /\ ~b`] THEN STRIP_TAC THEN
  kfacts [b6] true `2` `32` THEN kfacts [b6] true `34` `1` THEN
  kfacts [b6] true `35 + val(sidlen:byte)` `2` THEN
  kfacts [b6] true `37 + val(sidlen:byte)` `1` THEN
  call1 THEN
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[EQF_INTRO(ASSUME
          `~(bdata:int64 = word 0 /\ wc:int32 = word 0)`)] o
        check (is_cond o concl))) THEN
  call2 THEN call3 b6 THEN
  sidcases (fun z ->
    (if z then ALL_TAC else kfacts [b6] true `35` `val(sidlen:byte)`) THEN
    call4 b6 z THEN call5 b6 THEN call6 b6 THEN
    ARM_STEPS_TAC ex (57--60) THEN
    wcanon `38 + val(sidlen:byte)` THEN hcanon b6 `38 + val(sidlen:byte)` THEN
    (if z then
       SUBGOAL_THEN
        `read (memory :> bytes(word_add bdata (word(val(wc:int32) + 35)),
                               val(sidlen:byte))) s60 =
         num_of_bytelist sid`
       ASSUME_TAC THENL
        [sidzero THEN
         FIRST_ASSUM(MP_TAC o check (fun th ->
           concl th = `LENGTH(sid:byte list) = val(sidlen:byte)`)) THEN
         sidzero THEN REWRITE_TAC[LENGTH_EQ_NIL] THEN
         DISCH_THEN SUBST1_TAC THEN
         REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist];
         ALL_TAC]
     else ALL_TAC) THEN
    S2N_FINAL_TAC THEN REWRITE_TAC[S2N_SERVER_HELLO_WRITE_MESSAGE_VERSION] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC S2N_SERVER_HELLO_WRITE_MESSAGE_ASSEMBLE THEN
        ASM_REWRITE_TAC[LENGTH_TLS_U16] THEN NO_TAC) THEN
    CONV_TAC WORD_RULE));;
