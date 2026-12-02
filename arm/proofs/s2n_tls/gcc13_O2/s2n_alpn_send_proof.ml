(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_alpn_send_spec.ml. For each contract: the     *)
(* string of the protocol from the bytes of the connection (its length n is  *)
(* the least index of a NUL byte, below 256), the call of strlen through the *)
(* PLT (the slot of the GOT from the environment, in the state of the load   *)
(* of the stub) and its contract, the low byte of the result, and the three  *)
(* writers: s2n_stuffer_write_uint16 for n + 1, s2n_stuffer_write_uint8 for  *)
(* n and s2n_stuffer_write_bytes for the n bytes of the string (which        *)
(* returns at once for n = 0). The error contract has three paths, by the    *)
(* writer that finds no room (with the return of -1 after the first two).    *)
(* The write cursors after the writers are abbreviated, with the bounds of   *)
(* their values, as in s2n_extension_send_proof.ml.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ALPN_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_alpn_send"; "plt_strlen"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the string: a byte of a number below a power of 256, a       *)
(* quotient of quotients, the length of the string and its bytes as strlen   *)
(* needs them.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPNS_BYTE_MOD = prove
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

let S2N_ALPNS_DIV_DIV = prove
 (`!cc a i. (cc DIV 2 EXP (8 * a)) DIV 2 EXP (8 * i) =
            cc DIV 2 EXP (8 * (a + i))`,
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; LEFT_ADD_DISTRIB]);;

let S2N_ALPNS_STRING = prove
 (`!cc. (?i. i < s2n_connection__application_protocol_size /\
             (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
             MOD 256 = 0)
        ==> s2n_alpns_length_gcc13_O2 cc < 256 /\
            (!i. i < s2n_alpns_length_gcc13_O2 cc
                 ==> ~((((cc DIV 2 EXP
                            (8 * s2n_connection__application_protocol))
                         MOD 2 EXP (8 * (s2n_alpns_length_gcc13_O2 cc + 1)))
                        DIV 2 EXP (8 * i)) MOD 256 = 0)) /\
            (((cc DIV 2 EXP (8 * s2n_connection__application_protocol))
              MOD 2 EXP (8 * (s2n_alpns_length_gcc13_O2 cc + 1)))
             DIV 2 EXP (8 * s2n_alpns_length_gcc13_O2 cc)) MOD 256 = 0`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   `(?i:num. P i /\ Q i) ==> (?i. Q i)`)) THEN
  REWRITE_TAC[MINIMAL; GSYM s2n_alpns_length_gcc13_O2] THEN
  ABBREV_TAC `n = s2n_alpns_length_gcc13_O2 cc` THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ARITH_RULE `~(256 <= n) ==> n < 256`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[S2N_ALPNS_BYTE_MOD; ARITH_RULE `i < n ==> i < n + 1`;
                 S2N_ALPNS_DIV_DIV];
    ASM_SIMP_TAC[S2N_ALPNS_BYTE_MOD; ARITH_RULE `n < n + 1`;
                 S2N_ALPNS_DIV_DIV]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about memory: parts of a region with known contents, a bytelist as *)
(* two parts, one byte as a list, and the bytes of the data from the three   *)
(* writes.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPNS_READ_BYTES = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (N DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_ALPNS_APPEND = prove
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

let S2N_ALPNS_BYTELIST1 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,1)) s = [read (memory :> bytes8 a) s]`,
  REWRITE_TAC[ONE; READ_COMPONENT_COMPOSE; bytelist_clauses;
              BYTES8_ELEMENT; READ_ELEMENT]);;

let S2N_ALPNS_BYTES = prove
 (`!(a:int64) w0 w2 w3 n N s.
     w2 = w0 + 2 /\ w3 = w0 + 3 /\ n < 256 /\
     read (memory :> bytelist(word_add a (word w0),2)) s =
     tls_u16 (word(n + 1)) /\
     read (memory :> bytes8(word_add a (word w2))) s = word n /\
     read (memory :> bytes(word_add a (word w3),n)) s = N MOD 2 EXP (8 * n)
     ==> read (memory :> bytelist(word_add a (word w0),3 + n)) s =
         tls_vector 2 (tls_vector 1 (bytelist_of_num n N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_vector; LENGTH_APPEND; LENGTH_TLS_UINT;
              LENGTH_BYTELIST_OF_NUM] THEN
  REWRITE_TAC[ARITH_RULE `3 + n = 2 + (1 + n)`] THEN
  REWRITE_TAC[SPECL [`2`; `word_add (a:int64) (word w0)`; `1 + n`]
                    S2N_ALPNS_APPEND] THEN
  REWRITE_TAC[SPECL [`1`; `word_add (word_add (a:int64) (word w0)) (word 2)`;
                     `n:num`] S2N_ALPNS_APPEND] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `w0 + 2 + 1 = w0 + 3`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "w3")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "w2")) THEN
  SUBGOAL_THEN `read (memory :> bytelist(word_add a (word(w0 + 3)),n)) s =
                bytelist_of_num n N` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_BYTELIST_OF_NUM;
                    NUM_OF_BYTELIST_OF_NUM] THEN
    REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[S2N_ALPNS_BYTELIST1; tls_u16; tls_uint] THEN
  SUBGOAL_THEN `val(word(n + 1):int16) = 1 + n` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
    SUBGOAL_THEN `(n + 1) MOD 2 EXP 16 = n + 1` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ONE; bytelist_of_num; REVERSE; APPEND; CONS_11] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about words: the low byte of the length and the arguments of the   *)
(* writers as the code computes them, a cursor and a high water mark after a *)
(* write, and the address of the string.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPNS_AND255 = prove
 (`!n. n < 256
       ==> word_zx (word_and (word_zx (word n:int64):int32) (word 255)):int64 =
           word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `255 = 2 EXP 8 - 1`; WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `n < 2 EXP 8 /\ n < 2 EXP 32 /\ n < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

let S2N_ALPNS_W16 = prove
 (`!n. n < 256
       ==> word_subword (word_zx (word_zx (word_add
             (word_zx (word n:int64):int32) (word 1)):int64):int32)
             (0,16):int16 = word(n + 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ADD; VAL_WORD_ZX_GEN;
              VAL_WORD; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  SUBGOAL_THEN `n MOD 18446744073709551616 = n /\ n MOD 4294967296 = n /\
                (n + 1) MOD 4294967296 = n + 1 /\ (n + 1) MOD 65536 = n + 1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_ALPNS_W8 = prove
 (`!n. n < 256
       ==> word_subword (word_subword (word_zx (word_zx (word_zx
             (word n:int64):int32):int64):int32) (0,16):int16) (0,8):byte =
           word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  SUBGOAL_THEN `n MOD 18446744073709551616 = n /\ n MOD 4294967296 = n /\
                n MOD 65536 = n /\ n MOD 256 = n`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_ALPNS_W32 = prove
 (`!n. n < 256
       ==> word_zx (word_zx (word_zx (word n:int64):int32):int64):int32 =
           word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n /\ n MOD 2 EXP 32 = n`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_ALPNS_VAL_ADD = prove
 (`!(w:int32) k.
     val w + k < 2 EXP 32 ==> val(word_add w (word k)) = val w + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_ALPNS_VAL_MAX = prove
 (`!(h:int32) n.
     n < 2 EXP 32 ==> val(word(MAX (val h) n):int32) = MAX (val h) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32; MAX] THEN ASM_ARITH_TAC);;

let S2N_ALPNS_NONZERO = prove
 (`!(conn:int64) k.
     val conn + 4280 <= 2 EXP 64 /\ ~(conn = word 0) /\ k < 4280
     ==> ~(word_add conn (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\
                (val(conn:int64) + k) MOD 2 EXP 64 = val conn + k`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Linear arithmetic with the assumptions about numbers (with val), as       *)
(* S2N_VAL_ARITH_TAC of common.ml, but without those with MAX unless the     *)
(* goal has MAX (each MAX doubles the cases of ARITH_RULE).                  *)
(* ------------------------------------------------------------------------- *)

let (S2N_ALPNS_ARITH_TAC:tactic) =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="]
  and avoiders = ["read"; "write"; "word"] in
  let avoiderp tm =
    match tm with Const(n,_) -> mem n avoiders | _ -> false in
  let has_max tm =
    can (find_term (fun t -> match t with
           Const("MAX",_) -> true | _ -> false)) tm in
  W(fun (asl,w) ->
    let mx = has_max w in
    let filtered tm =
      (is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm))) &&
      not(can (find_term avoiderp) tm) && (mx || not(has_max tm)) in
    let asl' = filter (fun (_,th) -> filtered(concl th)) asl in
    MAP_EVERY (MP_TAC o snd) asl' THEN CONV_TAC ARITH_RULE);;

(* ------------------------------------------------------------------------- *)
(* Tactics: the abbreviation of a cursor word_add w (word k) after a write   *)
(* as v, with the bounds of its value, and of a high water mark              *)
(* word(MAX (val h) (val w + k)) as v.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPNS_CURSOR_TAC w k v =
  let kt = mk_small_numeral k in
  let tm = mk_comb(mk_comb(`word_add:int32->int32->int32`,w),
                   mk_comb(`word:num->int32`,kt)) in
  let vw = mk_comb(`val:int32->num`,w) and vt = mk_comb(`val:int32->num`,tm) in
  let sum = mk_binop `(+):num->num->num` vw kt in
  SUBGOAL_THEN (mk_conj(mk_binop `(<=):num->num->bool` sum vt,
                        mk_binop `(<=):num->num->bool` vt sum))
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [w; kt] S2N_ALPNS_VAL_ADD) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_ALPNS_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC (mk_eq(mk_var(v,`:int32`),tm));;

let S2N_ALPNS_HWM_TAC h w k v =
  let kt = mk_small_numeral k in
  let sum = mk_binop `(+):num->num->num` (mk_comb(`val:int32->num`,w)) kt in
  let mx = list_mk_comb(`MAX`,[mk_comb(`val:int32->num`,h); sum]) in
  let tm = mk_comb(`word:num->int32`,mx) in
  let vt = mk_comb(`val:int32->num`,tm) in
  SUBGOAL_THEN (mk_conj(mk_binop `(<=):num->num->bool` mx vt,
                        mk_binop `(<=):num->num->bool` vt mx))
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [h; sum] S2N_ALPNS_VAL_MAX) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_ALPNS_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC (mk_eq(mk_var(v,`:int32`),tm));;

(* The end of a path, with the values of the 32-bit variables abbreviated    *)
(* for the frame (CONTAINED_TAC ignores the facts about val)                 *)

let S2N_ALPNS_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs) THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The parts of the paths: the simulation of the callees; the steps from     *)
(* the start to the call of s2n_stuffer_write_uint16 (with strlen) and from  *)
(* its return to the call of s2n_stuffer_write_uint8, which the paths share  *)
(* (the cases of the room are split after them); the calls of the writers    *)
(* (steps 20, 25 and 31), each with fits, the fact about the room for the    *)
(* bytes that the callee writes; then the ends of the paths.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPNS_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ALPN_SEND_GCC13_O2_EXEC, th);;

let S2N_ALPNS_STEPS_TAC = ARM_STEPS_TAC S2N_ALPN_SEND_GCC13_O2_EXEC;;

let S2N_ALPNS_BOUND_TAC =
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC;;

let S2N_ALPNS_FIRST_TAC =
  SUBGOAL_THEN
   `~(val(conn:int64) = 0) /\ val(wc:int32) <= val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN S2N_ALPNS_ARITH_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_ALPNS_STEPS_TAC (1--10) THEN S2N_ADRP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (word pc) (word got_strlen))) s10 =
    slf`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `slf:int64`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_ALPNS_STEPS_TAC (11--13) THEN
  MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                `s2n_connection__application_protocol:num`; `n + 1`;
                `s13:armstate`] S2N_ALPNS_READ_BYTES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]
  THEN DISCH_TAC THEN
  S2N_CALL_TAC "strlen" S2N_ALPN_SEND_GCC13_O2_EXEC
   [`word_add conn (word 2384):int64`; `n:num`;
    `N MOD 2 EXP (8 * (n + 1))`; `read X30 s`] 14 THEN
  S2N_ALPNS_STEPS_TAC (15--19) THEN
  FIRST_ASSUM(fun th -> if concl th = `n < 256`
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_ALPNS_AND255 th])
    else NO_TAC) THEN
  SUBGOAL_THEN `read (W1 :> bottom_16) s19 = word(n + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf;
                READ_SUBWORD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[S2N_ALPNS_W16];
    ALL_TAC] THEN
  ALL_TAC;;

let S2N_ALPNS_W16_TAC fits =
  SUBGOAL_THEN fits ASSUME_TAC THENL [S2N_ALPNS_ARITH_TAC; ALL_TAC] THEN
  S2N_ALPNS_SIM S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`; `word(n + 1):int16`; `bdata:int64`; `bsize:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] 20;;

let S2N_ALPNS_SECOND_TAC =
  S2N_ALPNS_STEPS_TAC (21--24) THEN
  S2N_ALPNS_CURSOR_TAC `wc:int32` 2 "wc2" THEN
  S2N_ALPNS_HWM_TAC `hwm:int32` `wc:int32` 2 "hwm2" THEN
  SUBGOAL_THEN `read (W1 :> bottom_16 :> bottom_8) s24 = word n`
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[S2N_ALPNS_W8];
    ALL_TAC] THEN
  ALL_TAC;;

let S2N_ALPNS_W8_TAC fits =
  SUBGOAL_THEN (mk_conj(`val(wc2:int32) <= val(bsize:int32)`,fits))
  STRIP_ASSUME_TAC THENL [S2N_ALPNS_ARITH_TAC; ALL_TAC] THEN
  S2N_ALPNS_SIM S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`; `word n:byte`; `bdata:int64`; `bsize:int32`;
    `wc2:int32`; `hwm2:int32`; `fl:byte`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] 25;;

let S2N_ALPNS_THIRD_TAC fits =
  S2N_ALPNS_STEPS_TAC (26--30) THEN
  S2N_ALPNS_CURSOR_TAC `wc2:int32` 1 "wc3" THEN
  S2N_ALPNS_HWM_TAC `hwm2:int32` `wc2:int32` 1 "hwm3" THEN
  SUBGOAL_THEN `read W2 s30 = word n` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[S2N_ALPNS_W32];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int32) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 2384):int64 = word 0)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_ALPNS_NONZERO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                `s2n_connection__application_protocol:num`; `n:num`;
                `s30:armstate`] S2N_ALPNS_READ_BYTES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]
  THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_conj(`val(wc3:int32) <= val(bsize:int32)`,fits))
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN S2N_ALPNS_ARITH_TAC; ALL_TAC];;

(* n = 0 from word n = word 0 (and the value of word n), and the call of     *)
(* s2n_stuffer_write_bytes after the case split on word n = word 0 (whose    *)
(* instance has a precondition about no bytes in the case of 0)              *)

let S2N_ALPNS_N0_TAC =
  SUBGOAL_THEN `n = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `word n:int32 = word 0` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_ALPNS_WB_TAC =
  S2N_ALPNS_SIM S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`; `word_add conn (word 2384):int64`; `word n:int32`;
    `bdata:int64`; `bsize:int32`; `wc3:int32`; `hwm3:int32`; `fl:byte`;
    `N MOD 2 EXP (8 * n)`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] 31 THEN
  TRY(S2N_ALPNS_N0_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
      REWRITE_TAC[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL; MULT_CLAUSES; EXP;
                  MOD_1] THEN
      NO_TAC);;

(* An error: the result -1 and the errno of the writer                       *)

let S2N_ALPNS_ERROR_TAC =
  S2N_ALPNS_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* The success: the bytes written, the cursor and the high water mark (after *)
(* the write of the string, word_add wc3 (word n) and                        *)
(* word(MAX (val hwm3) (val wc3 + n)) for n > 0, wc3 and hwm3 for n = 0)     *)

let S2N_ALPNS_SUCCESS_TAC nz =
  let wc4,hwm4 =
    if nz then `word_add wc3 (word n):int32`,
               `word(MAX (val(hwm3:int32)) (val(wc3:int32) + n)):int32`
    else `wc3:int32`,`hwm3:int32` in
  let n0 = if nz then ALL_TAC else S2N_ALPNS_N0_TAC in
  let vadd w k =
    MP_TAC(SPECL [w; k] S2N_ALPNS_VAL_ADD) THEN
    ANTS_TAC THENL [S2N_ALPNS_BOUND_TAC THEN n0 THEN S2N_ALPNS_ARITH_TAC;
                    DISCH_THEN SUBST1_TAC]
  and vmax h k =
    MP_TAC(SPECL [h; k] S2N_ALPNS_VAL_MAX) THEN
    ANTS_TAC THENL [S2N_ALPNS_BOUND_TAC THEN n0 THEN S2N_ALPNS_ARITH_TAC;
                    DISCH_THEN SUBST1_TAC] in
  (if nz then ALL_TAC else
   SUBGOAL_THEN
    `read (memory :> bytes(word_add bdata (word(val(wc3:int32))),n)) s36 =
     N MOD 2 EXP (8 * n)`
   ASSUME_TAC THENL
    [S2N_ALPNS_N0_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
     REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL; MULT_CLAUSES; EXP; MOD_1];
     ALL_TAC]) THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add bdata (word(val(wc:int32))),3 + n))
         s36 =
    tls_vector 2 (tls_vector 1 (bytelist_of_num n N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ALPNS_BYTES THEN
    MAP_EVERY EXISTS_TAC [`val(wc2:int32)`; `val(wc3:int32)`] THEN
    ASM_REWRITE_TAC[] THEN S2N_ALPNS_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(wc4,`word_add wc (word(3 + n)):int32`)) ASSUME_TAC
  THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN vadd `wc:int32` `3 + n` THEN
    (if nz then vadd `wc3:int32` `n:num` else ALL_TAC) THEN
    n0 THEN S2N_ALPNS_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(hwm4,`word(MAX (val(hwm:int32)) (val(wc:int32) + 3 + n)):int32`))
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN
    vmax `hwm:int32` `val(wc:int32) + 3 + n` THEN
    (if nz then vmax `hwm3:int32` `val(wc3:int32) + n` else ALL_TAC) THEN
    n0 THEN
    SUBGOAL_THEN
     `val(hwm3:int32) = MAX (val(hwm2:int32)) (val(wc2:int32) + 1) /\
      val hwm2 = MAX (val(hwm:int32)) (val(wc:int32) + 2) /\
      val(wc3:int32) = val wc2 + 1 /\ val wc2 = val wc + 2`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[];
      (if nz then ALL_TAC else ASM_REWRITE_TAC[]) THEN ARITH_TAC];
    ALL_TAC] THEN
  S2N_ALPNS_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let strl,rest = CONJ_PAIR th in
    let got,rest = CONJ_PAIR rest in
    let nw,exi = CONJ_PAIR rest in
    LABEL_TAC "strlen" (REWRITE_RULE[s2n_alpns_strlen_contract] strl) THEN
    ASSUME_TAC got THEN ASSUME_TAC nw THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_ALPNS_STRING exi)) THEN
  REWRITE_TAC[s2n_alpns_protocol_gcc13_O2] THEN
  ABBREV_TAC `n = s2n_alpns_length_gcc13_O2 cc` THEN
  ABBREV_TAC
   `N = cc DIV 2 EXP (8 * s2n_connection__application_protocol)` THEN
  REWRITE_TAC[s2n_extension_send_send_contract_gcc13_O2;
              s2n_extension_send_send_error_contract_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  REWRITE_TAC[s2n_alpns_tls_protocol_name_list; TLS_LIST_CLAUSES;
              APPEND_NIL; LENGTH_TLS_VECTOR; LENGTH_BYTELIST_OF_NUM;
              ARITH_RULE `2 + 1 + n = 3 + n`] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  S2N_ALPNS_FIRST_TAC THENL
   [(* The contract of success: the three writes *)
    S2N_ALPNS_W16_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN
    S2N_ALPNS_SECOND_TAC THEN
    S2N_ALPNS_W8_TAC `~(val(bsize:int32) < val(wc2:int32) + 1)` THEN
    S2N_ALPNS_THIRD_TAC
     `~(val(bsize:int32) < val(wc3:int32) + val(word n:int32))` THEN
    ASM_CASES_TAC `word n:int32 = word 0` THENL
     [S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
      S2N_ALPNS_SUCCESS_TAC false;
      S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
      S2N_ALPNS_SUCCESS_TAC true];
    (* The contract of the error: the first writer that has no room *)
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THENL
     [S2N_ALPNS_W16_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN
      S2N_ALPNS_STEPS_TAC (21--27) THEN S2N_ALPNS_ERROR_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_W16_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN
    S2N_ALPNS_SECOND_TAC THEN
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 3` THENL
     [S2N_ALPNS_W8_TAC `val(bsize:int32) < val(wc2:int32) + 1` THEN
      S2N_ALPNS_STEPS_TAC (26--32) THEN S2N_ALPNS_ERROR_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_W8_TAC `~(val(bsize:int32) < val(wc2:int32) + 1)` THEN
    S2N_ALPNS_THIRD_TAC
     `val(bsize:int32) < val(wc3:int32) + val(word n:int32)` THEN
    SUBGOAL_THEN `~(word n:int32 = word 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
      S2N_ALPNS_ARITH_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
    S2N_ALPNS_ERROR_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The extended contracts, for any location of the stuffer: the same proof,  *)
(* with the bytes of the string taken before the first write (the stuffer    *)
(* may be inside the connection, whose bytes the writes change) and the      *)
(* stuffer separate from the buffer of the protocol.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPNSX_FIRST_TAC =
  SUBGOAL_THEN
   `~(val(conn:int64) = 0) /\ val(wc:int32) <= val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN S2N_ALPNS_ARITH_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_ALPNS_STEPS_TAC (1--10) THEN S2N_ADRP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (word pc) (word got_strlen))) s10 =
    slf`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `slf:int64`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_ALPNS_STEPS_TAC (11--13) THEN
  MAP_EVERY (fun m ->
    MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                  `s2n_connection__application_protocol:num`; m;
                  `s13:armstate`] S2N_ALPNS_READ_BYTES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
      ASM_REWRITE_TAC[]]
    THEN DISCH_TAC) [`n + 1`; `n:num`] THEN
  S2N_CALL_TAC "strlen" S2N_ALPN_SEND_GCC13_O2_EXEC
   [`word_add conn (word 2384):int64`; `n:num`;
    `N MOD 2 EXP (8 * (n + 1))`; `read X30 s`] 14 THEN
  S2N_ALPNS_STEPS_TAC (15--19) THEN
  FIRST_ASSUM(fun th -> if concl th = `n < 256`
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_ALPNS_AND255 th])
    else NO_TAC) THEN
  SUBGOAL_THEN `read (W1 :> bottom_16) s19 = word(n + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf;
                READ_SUBWORD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[S2N_ALPNS_W16];
    ALL_TAC] THEN
  ALL_TAC;;

let S2N_ALPNSX_THIRD_TAC fits =
  S2N_ALPNS_STEPS_TAC (26--30) THEN
  S2N_ALPNS_CURSOR_TAC `wc2:int32` 1 "wc3" THEN
  S2N_ALPNS_HWM_TAC `hwm2:int32` `wc2:int32` 1 "hwm3" THEN
  SUBGOAL_THEN `read W2 s30 = word n` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[S2N_ALPNS_W32];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int32) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 2384):int64 = word 0)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_ALPNS_NONZERO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(`val(wc3:int32) <= val(bsize:int32)`,fits))
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN S2N_ALPNS_ARITH_TAC; ALL_TAC];;

(* The stuffer apart from the buffer of the protocol, for both locations     *)

let S2N_ALPNSX_INS_TAC =
  SUBGOAL_THEN
   `nonoverlapping (out:int64,40) (word_add conn (word 2384),256)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    COND_CASES_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        lhand(concl th) = `out:int64` then SUBST1_TAC th else NO_TAC);
      ALL_TAC] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_cond(concl th)));;

let S2N_ALPN_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ALPN_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let strl,rest = CONJ_PAIR th in
    let got,rest = CONJ_PAIR rest in
    let nw,exi = CONJ_PAIR rest in
    LABEL_TAC "strlen" (REWRITE_RULE[s2n_alpns_strlen_contract] strl) THEN
    ASSUME_TAC got THEN ASSUME_TAC nw THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_ALPNS_STRING exi)) THEN
  REWRITE_TAC[s2n_alpns_protocol_gcc13_O2] THEN
  ABBREV_TAC `n = s2n_alpns_length_gcc13_O2 cc` THEN
  ABBREV_TAC
   `N = cc DIV 2 EXP (8 * s2n_connection__application_protocol)` THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2;
              s2n_extension_send_send_error_xcontract_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  REWRITE_TAC[s2n_alpns_tls_protocol_name_list; TLS_LIST_CLAUSES;
              APPEND_NIL; LENGTH_TLS_VECTOR; LENGTH_BYTELIST_OF_NUM;
              ARITH_RULE `2 + 1 + n = 3 + n`] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  S2N_ALPNSX_INS_TAC THEN
  S2N_ALPNSX_FIRST_TAC THENL
   [(* The contract of success: the three writes *)
    S2N_ALPNS_W16_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN
    S2N_ALPNS_SECOND_TAC THEN
    S2N_ALPNS_W8_TAC `~(val(bsize:int32) < val(wc2:int32) + 1)` THEN
    S2N_ALPNSX_THIRD_TAC
     `~(val(bsize:int32) < val(wc3:int32) + val(word n:int32))` THEN
    ASM_CASES_TAC `word n:int32 = word 0` THENL
     [S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
      S2N_ALPNS_SUCCESS_TAC false;
      S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
      S2N_ALPNS_SUCCESS_TAC true];
    (* The contract of the error: the first writer that has no room *)
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THENL
     [S2N_ALPNS_W16_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN
      S2N_ALPNS_STEPS_TAC (21--27) THEN S2N_ALPNS_ERROR_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_W16_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN
    S2N_ALPNS_SECOND_TAC THEN
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 3` THENL
     [S2N_ALPNS_W8_TAC `val(bsize:int32) < val(wc2:int32) + 1` THEN
      S2N_ALPNS_STEPS_TAC (26--32) THEN S2N_ALPNS_ERROR_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_W8_TAC `~(val(bsize:int32) < val(wc2:int32) + 1)` THEN
    S2N_ALPNSX_THIRD_TAC
     `val(bsize:int32) < val(wc3:int32) + val(word n:int32)` THEN
    SUBGOAL_THEN `~(word n:int32 = word 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
      S2N_ALPNS_ARITH_TAC;
      ALL_TAC] THEN
    S2N_ALPNS_WB_TAC THEN S2N_ALPNS_STEPS_TAC (32--36) THEN
    S2N_ALPNS_ERROR_TAC]);;
