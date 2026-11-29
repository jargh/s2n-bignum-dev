(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_write_signature_spec.ml: the cases of   *)
(* the room for the length, of a NULL blob, of the size of the signature, of *)
(* a NULL signature and of the room for it, split before the simulation (the *)
(* equations as rewrites of the conditions only, so that the simulation does *)
(* not substitute them into the frame), and the calls of the two writers, as *)
(* in s2n_alpn_send_proof.ml (whose helpers these are copies of).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_write_signature_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_write_signature"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the low half of a 32-bit word in memory (the size loaded with     *)
(* LDRH), the stuffer of a connection that does not wrap around is not NULL, *)
(* the length as a uint16, a bytelist as two parts, and the vector written.  *)
(* ------------------------------------------------------------------------- *)

let S2N_TWS_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word_zx (read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16] THEN
  REWRITE_TAC[bytes16; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_16; DIMINDEX_32; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `65536 = 2 EXP (8 * 2)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_TWS_IO_NONZERO = prove
 (`!conn:int64.
     val conn + s2n_connection_size <= 2 EXP 64
     ==> ~(word_add conn (word s2n_connection__handshake__io) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                           DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `c + 4280 <= 18446744073709551616 ==> c + 1872 < 18446744073709551616`]
  THEN ARITH_TAC);;

let S2N_TWS_U16 = prove
 (`!u:int32. tls_u16 (word_zx u) = tls_uint 2 (val u)`,
  GEN_TAC THEN
  REWRITE_TAC[tls_u16; tls_uint; VAL_WORD_ZX_GEN; DIMINDEX_16] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 16 = 256 EXP 2`; BYTELIST_OF_NUM_MOD]);;

let S2N_TWS_APPEND = prove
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

let S2N_TWS_VECTOR = prove
 (`!(b:int64) i w2 (u:int32) sg s.
     w2 = i + 2 /\ LENGTH sg = val u /\
     read (memory :> bytelist(word_add b (word i),2)) s =
     tls_u16 (word_zx u) /\
     read (memory :> bytes(word_add b (word w2),val u)) s =
     num_of_bytelist sg
     ==> read (memory :> bytelist(word_add b (word i),2 + val u)) s =
         tls_vector 2 sg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `w2 = i + 2`)) THEN
  REWRITE_TAC[tls_vector; S2N_TWS_APPEND] THEN
  ASM_REWRITE_TAC[S2N_TWS_U16] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the cursor and the high water mark after a write (as in      *)
(* s2n_alpn_send_proof.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_TWS_VAL_ADD = prove
 (`!(w:int32) k.
     val w + k < 2 EXP 32 ==> val(word_add w (word k)) = val w + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_TWS_VAL_MAX = prove
 (`!(h:int32) n.
     n < 2 EXP 32 ==> val(word(MAX (val h) n):int32) = MAX (val h) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32; MAX] THEN ASM_ARITH_TAC);;

(* Linear arithmetic with the assumptions about numbers (with val), without  *)
(* those with MAX unless the goal has MAX (as in s2n_alpn_send_proof.ml).    *)

let (S2N_TWS_ARITH_TAC:tactic) =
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

let S2N_TWS_BOUND_TAC =
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC;;

(* The cursor word_add wc (word 2) after the length as wc2, with the bounds  *)
(* of its value, and the high water mark word(MAX (val hwm) (val wc + 2)) as *)
(* hwm2, with the bounds of its value.                                       *)

let S2N_TWS_CURSOR_TAC =
  SUBGOAL_THEN `val(wc:int32) + 2 <= val(word_add wc (word 2)) /\
                val(word_add wc (word 2)) <= val wc + 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`wc:int32`; `2`] S2N_TWS_VAL_ADD) THEN
    ANTS_TAC THENL [S2N_TWS_BOUND_TAC THEN S2N_TWS_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `MAX (val(hwm:int32)) (val(wc:int32) + 2) <=
    val(word(MAX (val hwm) (val wc + 2)):int32) /\
    val(word(MAX (val hwm) (val wc + 2)):int32) <=
    MAX (val hwm) (val wc + 2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`hwm:int32`; `val(wc:int32) + 2`] S2N_TWS_VAL_MAX) THEN
    ANTS_TAC THENL [S2N_TWS_BOUND_TAC THEN S2N_TWS_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `wc2 = word_add (wc:int32) (word 2)` THEN
  ABBREV_TAC `hwm2 = word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32`;;

(* The end of a path, with the values of the 32-bit variables abbreviated    *)
(* for the frame (as S2N_ALPNS_FINAL_TAC of s2n_alpn_send_proof.ml)          *)

let S2N_TWS_FINAL_TAC =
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

let S2N_TWS_RESULT_TAC =
  S2N_TWS_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The calls: s2n_stuffer_write_uint16 with the low half of the size (W1 as  *)
(* a 16-bit word), s2n_stuffer_write_bytes with the cursors abbreviated and  *)
(* fit, the fact about the room for the signature in the form of the         *)
(* callee's conditions (if any).                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_TWS_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_EXEC, th);;

let S2N_TWS_UINT16_TAC k =
  let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
  SUBGOAL_THEN
   (subst [s,`s:armstate`] `read (W1 :> bottom_16) s = word_zx(ssz:int32)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  S2N_TWS_SIM S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word s2n_connection__handshake__io):int64`;
    `word_zx(ssz:int32):int16`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_TWS_BYTES_TAC fit k =
  let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
  S2N_TWS_CURSOR_TAC THEN
  SUBGOAL_THEN `val(wc2:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [S2N_TWS_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (subst [s,`s:armstate`] `read W2 s = (ssz:int32)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
    ALL_TAC] THEN
  (match fit with
     Some t -> SUBGOAL_THEN t ASSUME_TAC THENL
                [S2N_TWS_ARITH_TAC; ALL_TAC]
   | None -> ALL_TAC) THEN
  S2N_TWS_SIM S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word s2n_connection__handshake__io):int64`;
    `sd:int64`; `ssz:int32`; `bdata:int64`; `bsize:int32`; `wc2:int32`;
    `hwm2:int32`; `fl:byte`; `num_of_bytelist(sg:byte list)`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_TWS_RUN_TAC fit =
  S2N_RUN_TAC (S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_EXEC,
   [layout "s2n_stuffer_write_uint16", S2N_TWS_UINT16_TAC;
    layout "s2n_stuffer_write_bytes", S2N_TWS_BYTES_TAC fit]);;

(* The success: the bytes written (for no bytes of the signature, its bytes  *)
(* are trivially those at the cursor), the cursor and the high water mark.   *)

let S2N_TWS_MAX_MAX = prove
 (`!a b c. MAX (MAX a b) (b + c) = MAX a (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_TWS_SUCCESS_TAC zero =
  W(fun (asl,w) ->
    let s = rand w in
    (if zero then
       FIRST_ASSUM(fun th ->
         if concl th = `(ssz:int32 = word 0) <=> T` then
           let th' = EQT_ELIM th in
           SUBGOAL_THEN `val(ssz:int32) = 0 /\ sg:byte list = []`
           STRIP_ASSUME_TAC THENL
            [REWRITE_TAC[th'; VAL_WORD_0; GSYM LENGTH_EQ_NIL] THEN
             ASM_REWRITE_TAC[th'; VAL_WORD_0];
             ALL_TAC]
         else NO_TAC) THEN
       SUBGOAL_THEN
        (subst [s,`s:armstate`]
          `read (memory :> bytes(word_add bdata (word(val(wc2:int32))),
                                 val(ssz:int32))) s =
           num_of_bytelist(sg:byte list)`)
       ASSUME_TAC THENL
        [ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist];
         ALL_TAC]
     else ALL_TAC) THEN
    SUBGOAL_THEN
     (subst [s,`s:armstate`]
       `read (memory :> bytelist(word_add bdata (word(val(wc:int32))),
                                 2 + val(ssz:int32))) s =
        tls_vector 2 sg`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_TWS_VECTOR THEN EXISTS_TAC `val(wc2:int32)` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      S2N_TWS_ARITH_TAC;
      ALL_TAC] THEN
    (if zero then
       SUBGOAL_THEN
        `wc2:int32 = word(val(wc:int32) + 2 + val(ssz:int32)) /\
         hwm2:int32 = word(MAX (val(hwm:int32)) (val wc + 2 + val ssz))`
       STRIP_ASSUME_TAC THENL
        [FIRST_ASSUM(fun th ->
           if concl th = `word_add wc (word 2):int32 = wc2`
           then REWRITE_TAC[SYM th] else NO_TAC) THEN
         FIRST_ASSUM(fun th ->
           if concl th =
              `word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32 = hwm2`
           then REWRITE_TAC[SYM th] else NO_TAC) THEN
         FIRST_ASSUM(fun th ->
           if concl th = `val(ssz:int32) = 0`
           then REWRITE_TAC[th; ADD_CLAUSES] else NO_TAC) THEN
         REWRITE_TAC[WORD_ADD; WORD_VAL];
         ALL_TAC]
     else
       SUBGOAL_THEN
        `word_add wc2 ssz:int32 = word(val(wc:int32) + 2 + val(ssz:int32)) /\
         word(MAX (val(hwm2:int32)) (val(wc2:int32) + val(ssz:int32))):int32 =
         word(MAX (val(hwm:int32)) (val wc + 2 + val ssz))`
       STRIP_ASSUME_TAC THENL
        [SUBGOAL_THEN `val(wc2:int32) = val(wc:int32) + 2 /\
                       val(hwm2:int32) = MAX (val(hwm:int32)) (val wc + 2)`
         STRIP_ASSUME_TAC THENL
          [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
         CONJ_TAC THENL
          [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
           GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM WORD_VAL] THEN
           ASM_REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC];
           AP_TERM_TAC THEN ASM_REWRITE_TAC[S2N_TWS_MAX_MAX; ADD_ASSOC]];
         ALL_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  (* A case split on an equation t, kept as t <=> T in its case            *)
  let eqt_cases t =
    ASM_CASES_TAC t THENL
     [FIRST_X_ASSUM(ASSUME_TAC o EQT_INTRO); ALL_TAC] in
  let start_tac =
    ASM_REWRITE_TAC[] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN
     `read (memory :> bytes16 (word_add sig (word 8))) s0 =
      word_zx(ssz:int32)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[S2N_TWS_BYTES16]; ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
      check (fun th -> concl th =
        `read (memory :> bytelist(sd,val(ssz:int32))) s0 = sg`)) in
  let not_growable_tac =
    SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN S2N_TWS_ARITH_TAC; ALL_TAC] in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `sig:int64`; `sd:int64`; `ssz:int32`; `sg:byte list`;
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
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_TWS_IO_NONZERO) THEN
  (* No room for the length *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THENL
   [not_growable_tac THEN start_tac THEN S2N_TWS_RUN_TAC None THEN
    S2N_TWS_RESULT_TAC;
    ALL_TAC] THEN
  (* A NULL blob: the error after the cursors have changed *)
  eqt_cases `bdata:int64 = word 0` THENL
   [start_tac THEN S2N_TWS_RUN_TAC None THEN S2N_TWS_RESULT_TAC;
    ALL_TAC] THEN
  (* No bytes in the signature *)
  eqt_cases `ssz:int32 = word 0` THENL
   [SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 2 + val(ssz:int32))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `val(ssz:int32) = 0` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[VAL_EQ_0]; ASM_REWRITE_TAC[ADD_CLAUSES]];
      ALL_TAC] THEN
    start_tac THEN S2N_TWS_RUN_TAC None THEN S2N_TWS_SUCCESS_TAC true THEN
    S2N_TWS_RESULT_TAC;
    ALL_TAC] THEN
  (* A NULL signature *)
  eqt_cases `sd:int64 = word 0` THENL
   [start_tac THEN S2N_TWS_RUN_TAC None THEN S2N_TWS_RESULT_TAC;
    ALL_TAC] THEN
  (* No room for the signature, or the success *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2 + val(ssz:int32)` THENL
   [not_growable_tac THEN start_tac THEN
    S2N_TWS_RUN_TAC
     (Some `val(bsize:int32) < val(wc2:int32) + val(ssz:int32)`) THEN
    S2N_TWS_RESULT_TAC;
    start_tac THEN
    S2N_TWS_RUN_TAC
     (Some `~(val(bsize:int32) < val(wc2:int32) + val(ssz:int32))`) THEN
    S2N_TWS_SUCCESS_TAC false THEN S2N_TWS_RESULT_TAC]);;
