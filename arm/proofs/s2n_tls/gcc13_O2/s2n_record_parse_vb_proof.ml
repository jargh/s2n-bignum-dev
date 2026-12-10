(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_parse_vb_spec.ml: the proof of         *)
(* s2n_record_parse_proof.ml, whose lemmas and tactics are copied with the   *)
(* prefix S2N_RPV_, with the clauses of the variant on every path. The proof *)
(* splits, at the level of the ensures, on whether the cipher is             *)
(* s2n_null_cipher, on the protocol version (TLS 1.3 or not), on the content *)
(* type (20, 21, 23 or another), on whether the handshake is complete (for   *)
(* the types 20 and 21 of TLS 1.3) and on the mode; on each path the code is *)
(* simulated with the callees' theorems: s2n_record_header_parse (which      *)
(* succeeds as its conditions are in the precondition, and gives the two     *)
(* version bytes), s2n_handshake_is_complete and one of the variants         *)
(* s2n_record_parse_stream_vb and s2n_record_parse_aead_vb (which give the   *)
(* tainted flag of in and the frame of the region of AWS-LC), or an error    *)
(* report. The version bytes and the tainted flag follow from the facts of   *)
(* the path (the frames of the callees are apart from the bytes); the        *)
(* existential of the clause about the region of AWS-LC is given its         *)
(* witness, the contents that the path has, at the end (S2N_RPV_EXT_TAC).    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_vb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECORD_PARSE_VB_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_parse"; "plt_tls_get_addr"];;

let S2N_RPV_EX = S2N_RECORD_PARSE_VB_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: zero extensions, non-NULL addresses and bounds in regions that    *)
(* are disjoint from (word 0,1) (as in s2n_record_parse_stream_proof.ml),    *)
(* the comparisons of bytes with constants, the test of the content type    *)
(* against 20 and 21, offsets, the halves of a 128-bit word, and the         *)
(* results of the callees (0 or -1, unchanged by their sign).                *)
(* ------------------------------------------------------------------------- *)

let S2N_RPV_ZXZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_RPV_VAL_ZX8 = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let S2N_RPV_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_RPV_NOWRAP = prove
 (`!(a:int64) n.
     nonoverlapping (a,n) (word 0,1) /\ 0 < n /\ n <= 2 EXP 64
     ==> val a + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2 EXP 64 - val(a:int64)`; `0`]) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64;
              VAL_WORD_0] THEN
  SUBGOAL_THEN `(2 EXP 64 - val(a:int64)) MOD 2 EXP 64 = 2 EXP 64 - val a`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(a:int64) + (2 EXP 64 - val a) = 2 EXP 64`
  SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RPV_VAL_OFFSET = prove
 (`!(a:int64) n i k.
     val a + n <= 2 EXP 64 /\ i + k <= n /\ 0 < k
     ==> val(word_add a (word i)) + k <= 2 EXP 64 /\
         val(word_add a (word i)) = val a + i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (a:int64) (word i)) = val a + i`
   (fun th -> REWRITE_TAC[th] THEN ASM_ARITH_TAC) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RPV_ZX8_EQ = prove
 (`!x:byte n.
     n < 256
     ==> ((val(word_sub (word_zx x:int32) (word n)) = 0 <=> x = word n) /\
          (word_sub (word_zx x:int32) (word n) = word 0 <=> x = word n) /\
          (word_zx x:int32 = word n <=> x = word n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; S2N_RPV_VAL_ZX8] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32; DIMINDEX_8] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n /\ n MOD 2 EXP 8 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `n < 256` THEN ARITH_TAC);;

let s2n_rpv_eqs n =
  CONJUNCTS(MP (SPEC (mk_small_numeral n) (SPEC `x:byte` S2N_RPV_ZX8_EQ))
               (EQT_ELIM(NUM_LT_CONV
                 (mk_binop `(<):num->num->bool` (mk_small_numeral n)
                           `256`))));;

(* The test of the content type t against 20 and 21 (unsigned (t - 20) mod  *)
(* 256 <= 1), in the form of the condition of the branch                    *)

let S2N_RPV_T2021 = prove
 (`!t:byte.
     ~((&(val(word_and (word_sub (word_zx t:int32) (word 20))
                       (word 255))):int) - &1 =
       &(val(word_sub (word_and (word_sub (word_zx t:int32) (word 20))
                                (word 255)) (word 1))) /\
       ~(word_and (word_sub (word_zx t:int32) (word 20)) (word 255) =
         word 1))
     <=> t = word 20 \/ t = word 21`,
  GEN_TAC THEN
  SUBGOAL_THEN `?n. n < 256 /\ t = word n:byte`
   (CHOOSE_THEN (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THENL
   [EXISTS_TAC `val(t:byte)` THEN REWRITE_TAC[WORD_VAL] THEN
    MP_TAC(ISPEC `t:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC DEPTH_CONV INT_RED_CONV THENC
           REWRITE_CONV[]));;

let S2N_RPV_ADD_ASSOC = prove
 (`!(p:int64) a b.
     word_add (word_add p (word a)) (word b) = word_add p (word(a + b))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_RPV_SUBWORD_JOIN = prove
 (`!h l:int64. word_subword (word_join h l:int128) (0,64):int64 = l /\
               word_subword (word_join h l:int128) (64,64):int64 = h`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_RPV_ASR = prove
 (`!r:int64. r = word 0 \/ r = word 0xffffffff
             ==> word_zx(word_ishr (word_zx r:int32) 31):int64 = r`,
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_RPV_AEAD_R = prove
 (`!conn tlsb seqp idata iwc ifl isv ivb seq t v len ct a k m actx
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option) ka kl r M.
     s2n_record_parse_aead_result_gcc13_O2 conn tlsb seqp idata iwc ifl isv
       ivb seq t v len ct a k m actx aeadv blkv cipv ko OPEN ka kl r M
     ==> r = word 0 \/ r = word 0xffffffff`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_aead_result_gcc13_O2] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN MESON_TAC[]);;

let S2N_RPV_STREAM_R = prove
 (`!pc conn tlsb seqp idata iwc ifl isv seq len ct mac ictx ikctx octx okctx
    mkey mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) (ko:num->K) m ka kl r M.
     s2n_record_parse_stream_result_gcc13_O2 pc conn tlsb seqp idata iwc ifl
       isv seq len ct mac ictx ikctx octx okctx mkey mds mdr H ko m ka kl r M
     ==> r = word 0 \/ r = word 0xffffffff`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_stream_result_gcc13_O2] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The keyed MAC state of the null cipher depends only on its 432 bytes:     *)
(* it is carried to the call of s2n_record_parse_stream frozen, as a         *)
(* fact about any state with those bytes (from                               *)
(* s2n_record_parse_stream_proof.ml).                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RPV_SUBREAD = prove
 (`!(a:int64) n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add a (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add a (word k),l)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_RPV_SUBREADS = prove
 (`!(a:int64) n k s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s'
     ==> (k + 8 <= n
          ==> read (memory :> bytes64(word_add a (word k))) s =
              read (memory :> bytes64(word_add a (word k))) s') /\
         (k + 4 <= n
          ==> read (memory :> bytes32(word_add a (word k))) s =
              read (memory :> bytes32(word_add a (word k))) s') /\
         (k + 2 <= n
          ==> read (memory :> bytes16(word_add a (word k))) s =
              read (memory :> bytes16(word_add a (word k))) s') /\
         (k + 1 <= n
          ==> read (memory :> bytes8(word_add a (word k))) s =
              read (memory :> bytes8(word_add a (word k))) s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC S2N_RPV_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RPV_FRAME_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  W(fun (asl,w) ->
    let sv = `s:armstate` in
    let reads = setify(find_terms (fun t ->
      match t with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const(c,_),_))),s) ->
          s = sv && mem c ["bytes8";"bytes16";"bytes32";"bytes64"]
      | _ -> false) w) in
    let eqth = hd(map snd asl) in
    let one t =
      let comp = rand(rand(rator t)) in
      let c = fst(dest_const(rator comp)) and a = rand comp in
      let st,k = match a with
          Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),n)) ->
            b, dest_small_numeral n
        | _ -> a, 0 in
      let a' = mk_binop `word_add:int64->int64->int64` st
                 (mk_comb(`word:num->int64`,mk_small_numeral k)) in
      let th = SPECL [st; `432`; mk_small_numeral k; sv; `s':armstate`]
                 S2N_RPV_SUBREADS in
      let th1 = MP th eqth in
      let idx = assoc c ["bytes64",0; "bytes32",1; "bytes16",2; "bytes8",3] in
      let th2 = el idx (CONJUNCTS th1) in
      let th3 = MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2)))) in
      if k = 0 then REWRITE_RULE[WORD_ADD_0] th3 else th3 in
    REWRITE_TAC(map one reads));;

let S2N_RPV_KEYED_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st,432)) s'
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s')`,
  S2N_RPV_FRAME_TAC);;

let S2N_RPV_KEYED_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key s0.
     s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       s0
     ==> !s. read (memory :> bytes(st,432)) s =
             read (memory :> bytes(st,432)) s0
             ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                   okctx alg key s`,
  MESON_TAC[S2N_RPV_KEYED_FRAME]);;

let s2n_rpv_hmac_pred tm =
  match strip_comb tm with
    (Const(("s2n_hmac_state_gcc13_O2"|"s2n_hmac_keyed_gcc13_O2"),_),l) ->
      (last l, el 5 l)
  | _ -> failwith "s2n_rpv_hmac_pred";;

let s2n_rpv_frozen tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_rpv_hmac_pred c); c;;

let s2n_rpv_freeze_count = ref 0;;

let S2N_RPV_FREEZE_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let th = snd(find (fun (_,th) ->
      try fst(s2n_rpv_hmac_pred(concl th)) = sv with Failure _ -> false)
      asl) in
    let st = snd(s2n_rpv_hmac_pred(concl th)) in
    let () = s2n_rpv_freeze_count := !s2n_rpv_freeze_count + 1 in
    let v = mk_var("fz"^string_of_int(!s2n_rpv_freeze_count),`:num`) in
    let reg = vsubst[st,`st:int64`; sv,`s:armstate`]
                `read (memory :> bytes(st:int64,432)) (s:armstate)` in
    let fth = MATCH_MP S2N_RPV_KEYED_FROZEN th in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
      can s2n_rpv_frozen (concl th')))) THEN
    UNDISCH_THEN (concl th) (K ALL_TAC) THEN
    ASSUME_TAC fth THEN ABBREV_TAC(mk_eq(v,reg)));;

let S2N_RPV_THAW_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) -> can s2n_rpv_frozen (concl th)) asl) in
    let st = snd(s2n_rpv_hmac_pred(s2n_rpv_frozen(concl fz))) in
    let reg = vsubst[st,`st:int64`; sv,`s:armstate`]
                `read (memory :> bytes(st:int64,432)) (s:armstate)` in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = reg) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers (from s2n_record_parse_stream_proof.ml): the value     *)
(* of a component in the current state, non-NULL addresses,                  *)
(* S2N_SUBROUTINE_SIM_TAC with the arguments named by the callee's           *)
(* variables, and S2N_RUN_TAC of common.ml with extra stops.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_rpv_value (asl,w) c =
  let l = mk_comb(c,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let s2n_rpv_pc (asl,w) = s2n_rpv_value (asl,w) `read PC`;;

let S2N_RPV_NONZERO_TAC a n offs =
  W(fun (asl,w) ->
    let tm = list_mk_icomb "nonoverlapping"
               [mk_pair(a,mk_small_numeral n); `(word 0:int64,1)`] in
    let th = snd(find (fun (_,th) -> concl th = tm) asl) in
    MAP_EVERY (fun i ->
      ASSUME_TAC(MATCH_MP S2N_RPV_NONZERO
        (CONJ th (EQT_ELIM(NUM_LT_CONV
          (mk_binop `(<):num->num->bool` (mk_small_numeral i)
                    (mk_small_numeral n)))))))
     offs);;

let S2N_RPV_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           MATCH_MP_TAC NONOVERLAPPING_MODULO_TRIVIAL THEN REWRITE_TAC[] THEN
           NO_TAC;
           REWRITE_TAC[NOT_LE; s2n_hmac_block_gcc13_O2; LENGTH_APPEND;
                       LENGTH; LENGTH_TLS_U16] THEN
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
           (S2N_VAL_ARITH_TAC ORELSE ARITH_TAC) THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_RPV_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_RPV_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_RPV_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_RPV_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (ASM_REWRITE_TAC[WORD_SUB_0; WORD_ADD_0] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_RPV_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_RPV_SIM_TAC: a precondition left")));;

let S2N_RPV_RUN_UNTIL_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RPV_RUN_UNTIL_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_RPV_RUN_UNTIL_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RPV_RUN_UNTIL_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RPV_RUN_UNTIL_TAC: TLS variable")
              | None -> failwith "S2N_RPV_RUN_UNTIL_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* The start: the hypotheses, non-NULL addresses and bounds, and the facts   *)
(* that decide the conditions of s2n_record_header_parse (the header        *)
(* parses).                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RPV_INTRO_TAC =
  REPEAT(W(fun (_,w) ->
    let v,_ = dest_forall w in
    if fst(dest_var v) = "stackpointer" then FAIL_TAC "sp" else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC 4528 THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4528):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

let S2N_RPV_HEADER_FACTS_TAC =
  SUBGOAL_THEN `~(val(hwc:int32) < val(hrc:int32) + 5)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if can (term_match [] `~(est:byte = word 0) ==> (q:bool)`) (concl th)
    then
      let e = lhand(concl th) and r = rand(concl th) in
      let a = lhand r and b = lhand(rand r) and c = rand(rand r) in
      STRIP_ASSUME_TAC(MP (ISPECL [e;a;b;c]
        (TAUT `!e a b c. (e ==> a /\ b /\ c)
                         ==> ~(e /\ ~(a /\ b)) /\ ~(e /\ ~c)`)) th)
    else failwith "S2N_RPV_HEADER_FACTS_TAC");;

let S2N_RPV_START_TAC =
  S2N_RPV_NONZERO_TAC `stackpointer:int64` 4528 [4520] THEN
  S2N_RPV_NONZERO_TAC `conn:int64` 4280 [0] THEN
  S2N_RPV_NONZERO_TAC `p:int64` 952 [0; 8; 24; 936; 944] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  SUBGOAL_THEN `val(stackpointer:int64) + 4528 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RPV_NOWRAP THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(conn:int64) + 4280 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RPV_NOWRAP THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add (stackpointer:int64) (word 4520)) + 6 <= 2 EXP 64`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`stackpointer:int64`; `4528`; `4520`; `6`]
      S2N_RPV_VAL_OFFSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  S2N_RPV_HEADER_FACTS_TAC;;

(* ------------------------------------------------------------------------- *)
(* The case splits: a case fact discharges the conditional hypotheses; on a  *)
(* path the case facts x = k are substituted, the parameters p replace the   *)
(* pointer they are (ip, cp or spp), and the addresses of the fields of the  *)
(* peer become offsets from p; the result predicate is reduced.             *)
(* ------------------------------------------------------------------------- *)

let S2N_RPV_COND_TAC th =
  let p = concl th in
  let np = if is_neg p then dest_neg p else mk_neg p in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun a ->
    is_imp(concl a) && lhand(concl a) = np))) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP th o check (fun a ->
    is_imp(concl a) && lhand(concl a) = p)));;

let S2N_RPV_CASE_TAC tm =
  ASM_CASES_TAC tm THEN
  POP_ASSUM(fun th -> S2N_RPV_COND_TAC th THEN ASSUME_TAC th);;

let S2N_RPV_ATOMS = ["c"; "apv"; "t"; "mode"];;

let S2N_RPV_SUBST_CASES_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_var(lhand c) &&
       mem (fst(dest_var(lhand c))) S2N_RPV_ATOMS && not(is_var(rand c))
    then SUBST_ALL_TAC th
    else if is_var c && fst(dest_var c) = "hc" then
      SUBST_ALL_TAC(EQT_INTRO th)
    else if is_neg c && is_var(dest_neg c) &&
            fst(dest_var(dest_neg c)) = "hc"
    then SUBST_ALL_TAC(EQF_INTRO th)
    else failwith "S2N_RPV_SUBST_CASES_TAC"));;

let s2n_rpv_negcases asl =
  mapfilter (fun (_,th) ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && is_var(lhand(dest_neg c)) &&
       mem (fst(dest_var(lhand(dest_neg c)))) S2N_RPV_ATOMS
    then th else failwith "") asl;;

let S2N_RPV_PARAMS_TAC =
  W(fun (asl,w) ->
    let negs = s2n_rpv_negcases asl in
    let conv = REWRITE_CONV[s2n_record_parse_params_gcc13_O2;
                            s2n_record_parse_peer_gcc13_O2] THENC
               DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV negs THENC
               DEPTH_CONV NUM_ADD_CONV in
    FIRST_X_ASSUM(fun th ->
      if can (find_term ((=) `s2n_record_parse_params_gcc13_O2`)) (concl th)
      then SUBST_ALL_TAC(CONV_RULE(LAND_CONV conv) th)
      else failwith "params") THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if can (find_term ((=) `s2n_record_parse_peer_gcc13_O2`)) (concl th)
      then SUBST_ALL_TAC(SYM(CONV_RULE(LAND_CONV conv) th))
      else failwith "peer")));;

let S2N_RPV_REDUCE_GOAL_TAC =
  W(fun (asl,w) ->
    REWRITE_TAC(s2n_record_parse_result_gcc13_O2 :: s2n_rpv_negcases asl)) THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* At s0: the 128-bit word of the pointers client and server, and the slot   *)
(* of the decrypt function of s2n_null_cipher in the form of the callee.     *)
(* ------------------------------------------------------------------------- *)

let S2N_RPV_INIT_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_RPV_Q0_TAC =
  W(fun (asl,w) ->
    let th0 = ISPECL [`memory`; `word_add conn (word 576):int64`;
                      `s0:armstate`]
      (CONJUNCT1(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT)) in
    let th1 = CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM WORD_ADD_ASSOC;
                                               GSYM WORD_ADD] THENC
                                  DEPTH_CONV NUM_ADD_CONV)) th0 in
    let l1 = `read (memory :> bytes64 (word_add conn (word 576))) s0`
    and l2 = `read (memory :> bytes64 (word_add conn (word 584))) s0` in
    let facts = filter (fun (_,th) -> let c = concl th in
      is_eq c && (lhand c = l1 || lhand c = l2)) asl in
    ASSUME_TAC(REWRITE_RULE (map snd facts) th1));;

let S2N_RPV_NULL_SLOT_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (word (pc + data_s2n_null_cipher))
                              (word s2n_cipher__io__stream__decrypt))) s0 =
    word (pc + s2n_stream_cipher_null_endecrypt)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The calls. The arguments of the callees that the case splits may have    *)
(* substituted (t, apv, c) are given as the reads of the current state that *)
(* hold them. After the call of s2n_record_parse_stream or                   *)
(* s2n_record_parse_aead, the result r0 (0 or -1) and the memory M0 at the  *)
(* return are abbreviated.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_rpv_lemmas =
  [S2N_RPV_T2021; VAL_EQ_0; WORD_SUB_0; INT_SUB_RZERO; S2N_RPV_ZXZX; COND_ID;
   WORD_SUB_EQ_0] @
  List.concat (map s2n_rpv_eqs [20; 21; 23; 34]);;

let s2n_rpv_sim th =
  S2N_RPV_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RPV_EX,
                  CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th);;

let s2n_rpv_env =
  ["pc",`pc:num`; "returnaddress",`read X30 s`; "stackpointer",`read SP s`;
   "tga",`tga:int64`; "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`;
   "ev",`ev:num`; "mmf",`mmf:int64`; "msf",`msf:int64`; "mdf",`mdf:int64`;
   "szf",`szf:int64`; "fnf",`fnf:int64`; "xff",`xff:int64`;
   "cpf",`cpf:int64`; "duf",`duf:int64`; "opf",`opf:int64`; "sk",`sk:num`;
   "ka",`ka:int64`; "kl",`kl:num`;
   "mdr",`mdr:num->int64->num->byte list->bool`; "ko",`ko:num->K`;
   "mds",`mds:num->int64`; "H",`H:num->byte list->byte list`;
   "HL",`HL:num->num`; "aeadv",`aeadv:num->int64->(num#byte list)option`;
   "blkv",`blkv:num->int64->num option`;
   "cipv",`cipv:num->int64->C option`;
   "OPEN",`OPEN:num->byte list->byte list->byte list->byte list->
               (byte list)option`;
   "conn",`conn:int64`; "m",`m:num`];;

let s2n_rpv_cur_t (asl,w) =
  let s = rand w in
  let th = snd(find (fun (_,th) ->
    let c = concl th in
    is_eq c && (match lhand c with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
          Comb(Const("bytelist",_),pr))),s') ->
          s' = s && rand pr = `5`
      | _ -> false)) asl) in
  rand(rator(rand(concl th)));;

let s2n_rpv_cur =
  ["t",`read (memory :> bytes8 (read X2 s)) s`;
   "apv",`read (memory :> bytes8 (word_add conn (word 163))) s`;
   "c",`read (memory :> bytes64 ra) s`];;

let S2N_RPV_HEADER_PARSE_CALL k =
  W(fun g ->
    s2n_rpv_sim S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     (["h",`read X1 s`; "bdata",`hdata:int64`; "bsize",`hsize:int32`;
       "rc",`hrc:int32`; "wc",`hwc:int32`; "t",s2n_rpv_cur_t g;
       "v",`v:int16`; "len",`len:int16`; "est",`est:byte`;
       "apv",`read (memory :> bytes8 (word_add conn (word 163))) s`;
       "fl",`rvr:byte`; "lrv",`lrv:byte`] @ s2n_rpv_env) k);;

let S2N_RPV_IS_COMPLETE_CALL k =
  s2n_rpv_sim S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ["conn",`conn:int64`; "fl",`hfl:int32`; "sm",`sm:int32`;
    "htype",`htype:int32`; "mn",`mn:int32`; "hs12",`hs12:num`;
    "sm12",`sm12:num`; "pc",`pc:num`; "returnaddress",`read X30 s`] k;;

let S2N_RPV_AFTER_CALL_TAC rth =
  W(fun (asl,w) ->
    let s = rand w in
    let x0 = mk_comb(`read X0`,s) and mem = mk_comb(`read memory`,s) in
    let res = snd(find (fun (_,th) ->
      let c = concl th in
      is_comb c && rand c = mem && rand(rator c) = x0) asl) in
    ASSUME_TAC(MATCH_MP rth res) THEN
    ABBREV_TAC(mk_eq(`r0:int64`,x0)) THEN
    ABBREV_TAC(mk_eq(`M0:int64->byte`,mem)));;

let S2N_RPV_STREAM_CALL k =
  S2N_RPV_THAW_TAC THEN
  s2n_rpv_sim S2N_RECORD_PARSE_STREAM_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["cs",`read X0 s`; "h",`read X2 s`; "ivp",`read X3 s`;
     "mac",`read X4 s`; "seqp",`read X5 s`; "key",`read X6 s`;
     "ra",`ra:int64`; "v",`v:int16`; "len",`len:int16`;
     "idata",`idata:int64`; "isize",`isize:int32`; "iwc",`iwc:int32`;
     "ifl",`ifl:byte`; "isv",`isv:int32`; "seq",`seq:byte list`;
     "ct",`ct:byte list`; "ictx",`ictx:int64`; "ikctx",`ikctx:int64`;
     "octx",`octx:int64`; "okctx",`okctx:int64`;
     "mkey",`mkey:byte list`] @ s2n_rpv_cur @ s2n_rpv_env) k THEN
  S2N_RPV_AFTER_CALL_TAC S2N_RPV_STREAM_R;;

let S2N_RPV_AEAD_CALL k =
  s2n_rpv_sim S2N_RECORD_PARSE_AEAD_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["cs",`read X0 s`; "h",`read X2 s`; "ivp",`read X3 s`;
     "mac",`read X4 s`; "seqp",`read X5 s`; "key",`read X6 s`;
     "ra",`ra:int64`; "flg",`flg:int32`; "decf",`decf:int64`;
     "v",`v:int16`; "len",`len:int16`; "idata",`idata:int64`;
     "isize",`isize:int32`; "iwc",`iwc:int32`; "ifl",`ifl:byte`;
     "isv",`isv:int32`; "ivb",`ivb:byte list`; "seq",`seq:byte list`;
     "actx",`actx:int64`; "a",`a:num`; "k",`k:byte list`;
     "ct",`ct:byte list`] @ s2n_rpv_cur @ s2n_rpv_env) k THEN
  S2N_RPV_AFTER_CALL_TAC S2N_RPV_AEAD_R;;

let s2n_rpv_subs =
  [layout "s2n_calculate_stacktrace",
   (fun k ->
      S2N_CALCULATE_STACKTRACE_TAC S2N_RPV_EX [`pc:num`; `read X30 s`] k);
   layout "s2n_record_header_parse", S2N_RPV_HEADER_PARSE_CALL;
   layout "s2n_handshake_is_complete", S2N_RPV_IS_COMPLETE_CALL;
   layout "s2n_record_parse_stream", S2N_RPV_STREAM_CALL;
   layout "s2n_record_parse_aead", S2N_RPV_AEAD_CALL];;

(* S2N_RUN_TAC with the calls, the branches decided by the lemmas and the    *)
(* case facts (failing when a branch is left undecided)                      *)

let S2N_RPV_DRIVE_TAC lemmas =
  let run = S2N_RPV_RUN_UNTIL_TAC (S2N_RPV_EX, s2n_rpv_subs) [] in
  let resolved (asl,w as g) =
    let pcv = s2n_rpv_pc g in
    if pcv = `returnaddress:int64` || not(is_cond pcv) then ALL_TAC g
    else (print_string "S2N_RPV_DRIVE_TAC: unresolved\n"; print_term pcv;
          print_newline(); FAIL_TAC "S2N_RPV_DRIVE_TAC: unresolved" g) in
  let rec drive n (asl,w as g) =
    if n = 0 then ALL_TAC g else
    let pcv = s2n_rpv_pc g in
    if pcv = `returnaddress:int64` || is_var pcv then ALL_TAC g
    else (S2N_PC_TAC lemmas THEN resolved THEN run THEN drive (n - 1)) g in
  run THEN drive 20;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the halves of the 128-bit word put back, the values   *)
(* of 16-bit and 32-bit variables abbreviated for the frame, and the result *)
(* of the callee for its sign.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RPV_Q0_SPLIT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let l = vsubst[s,`s:armstate`]
      `read (memory :> bytes128 (word_add (conn:int64) (word 576)))
            (s:armstate)` in
    match filter (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                 asl with
      (_,th)::_ ->
        let th1 = GEN_REWRITE_RULE I
          [CONJUNCT1(CONJUNCT2 READ_MEMORY_BYTESIZED_UNSPLIT)] th in
        let th2 = CONV_RULE(REWRITE_CONV[S2N_RPV_SUBWORD_JOIN;
                                         S2N_RPV_ADD_ASSOC] THENC
                            DEPTH_CONV NUM_ADD_CONV) th1 in
        STRIP_ASSUME_TAC th2
    | [] -> ALL_TAC);;

let S2N_RPV_R0_TAC =
  W(fun (asl,w) ->
    match filter (fun (_,th) ->
        concl th = `(r0:int64) = word 0 \/ r0 = word 0xffffffff`) asl with
      (_,th)::_ -> REWRITE_TAC[MATCH_MP S2N_RPV_ASR th]
    | [] -> ALL_TAC);;

let S2N_RPV_FINAL_TAC =
  S2N_RPV_Q0_SPLIT_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32` || ty = `:int16`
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
  ASM_REWRITE_TAC[] THEN S2N_RPV_R0_TAC THEN ASM_REWRITE_TAC[];;

(* The clause of the variant about the region of AWS-LC (an existential):   *)
(* the witness is the contents that the path has (the assumption about the   *)
(* region at the final state), and the frame is the callee's or reflexive.   *)

let S2N_RPV_EXT_TAC =
  REPEAT CONJ_TAC THEN
  TRY(W(fun (asl,w) ->
    if not(is_exists w) then FAIL_TAC "S2N_RPV_EXT_TAC" else
    let _,bod = dest_exists w in
    let c1 = fst(dest_conj bod) in
    let wit =
      if is_eq c1 && is_var(lhand c1) then lhand c1
      else
        let l = lhand c1 in
        rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                           lhand(concl th) = l) asl))) in
    EXISTS_TAC wit THEN
    ASM_REWRITE_TAC[S2N_HMAC_FRAME_REFL; AEAD_FRAME_REFL]));;

let S2N_RPV_END_TAC = S2N_RPV_FINAL_TAC THEN S2N_RPV_EXT_TAC;;

(* ------------------------------------------------------------------------- *)
(* A path, and the tree of the case splits.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RPV_LEAF_TAC =
  S2N_RPV_SUBST_CASES_TAC THEN S2N_RPV_PARAMS_TAC THEN
  S2N_RPV_REDUCE_GOAL_TAC THEN S2N_RPV_INIT_TAC THEN S2N_RPV_Q0_TAC THEN
  S2N_RPV_NULL_SLOT_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(REWRITE_CONV[S2N_RPV_ADD_ASSOC] THENC
                           DEPTH_CONV NUM_ADD_CONV)) THEN
  TRY S2N_RPV_FREEZE_TAC THEN
  ARM_STEPS_TAC S2N_RPV_EX (1--10) THEN S2N_RPV_HEADER_PARSE_CALL 11 THEN
  ARM_STEPS_TAC S2N_RPV_EX (12--17) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RPV_SUBWORD_JOIN]) THEN
  S2N_RPV_DRIVE_TAC s2n_rpv_lemmas THEN S2N_RPV_END_TAC;;

let S2N_RPV_MODE_TAC =
  S2N_RPV_CASE_TAC `mode:int32 = word 1` THEN S2N_RPV_LEAF_TAC;;

let S2N_RPV_HC_MODE_TAC = S2N_RPV_CASE_TAC `hc:bool` THEN S2N_RPV_MODE_TAC;;

let S2N_RPV_APV_TAC =
  S2N_RPV_CASE_TAC `apv:byte = word 34` THENL
   [S2N_RPV_CASE_TAC `t:byte = word 20` THENL
     [S2N_RPV_HC_MODE_TAC;
      S2N_RPV_CASE_TAC `t:byte = word 21` THENL
       [S2N_RPV_HC_MODE_TAC;
        S2N_RPV_CASE_TAC `t:byte = word 23` THEN S2N_RPV_MODE_TAC]];
    S2N_RPV_CASE_TAC `t:byte = word 23` THEN S2N_RPV_MODE_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RPV_INTRO_TAC THEN S2N_RPV_START_TAC THEN
  S2N_RPV_CASE_TAC `c = word(pc + data_s2n_null_cipher):int64` THEN
  S2N_RPV_APV_TAC);;
