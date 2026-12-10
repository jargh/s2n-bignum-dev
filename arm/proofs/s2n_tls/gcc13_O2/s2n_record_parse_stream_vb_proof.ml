(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_parse_stream_vb_spec.ml: the proof of  *)
(* s2n_record_parse_stream_proof.ml, whose lemmas and tactics are copied     *)
(* with the prefix S2N_RSV_, with the clause of the variant (the tainted     *)
(* flag of in and the frame of the region of AWS-LC, on every outcome)       *)
(* resolved at the end of each path. The code of the function, of the        *)
(* decrypt function of the null cipher (called through the function pointer  *)
(* of the cipher) and of s2n_hmac_update_u16 (proved here as the lemma       *)
(* S2N_RSV_UPDATE_U16) is simulated; the other callees are used through      *)
(* their theorems, specialized to the HMAC algorithm 0 and to the constant   *)
(* sizes of the calls. The contracts of AWS-LC's digest functions are first  *)
(* weakened to the stack bound 4032 (the MONO lemmas), so that all the stack *)
(* ranges of the callees are numerals. The predicate of the HMAC state is    *)
(* carried from call to call as a fact about the 432 bytes of the state      *)
(* (frozen and thawed), and the frames of AWS-LC's region are composed at    *)
(* the end. The paths split on the wrap-around of the sequence number, the   *)
(* size of the payload and whether the stuffer holds bytes after the record. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_stream_vb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_RECORD_PARSE_STREAM_VB_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_parse_stream";
    "s2n_stream_cipher_null_endecrypt"; "s2n_hmac_update_u16";
    "plt_tls_get_addr"];;

let S2N_RSV_EX = S2N_RECORD_PARSE_STREAM_VB_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: zero extensions (as in s2n_record_parse_aead_proof.ml), the       *)
(* mask of the length, the test of the protocol version against SSLv3,       *)
(* addresses in a region that is disjoint from (word 0,1), the arithmetic    *)
(* of the wipe, short byte lists, the frames of AWS-LC's region.             *)
(* ------------------------------------------------------------------------- *)

let S2N_RSV_ZXZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_RSV_ZX16 = prove
 (`!x:int16. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:int16) MOD 2 EXP 64 = val x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_RSV_VAL_ZX16 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN ARITH_TAC);;

let S2N_RSV_VAL_ZX8 = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC);;

let S2N_RSV_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_RSV_NOWRAP = prove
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

let S2N_RSV_AND16 = prove
 (`!len:int16. word_and (word_zx len:int32) (word 65535) = word_zx len`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[ARITH_RULE `65535 = 2 EXP 16 - 1`; VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[S2N_RSV_VAL_ZX16] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  ARITH_TAC);;

let S2N_RSV_SUBWORD16 = prove
 (`!len:int16. word_subword (word_zx len:int32) (0,16):int16 = len`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_RSV_APV30 = prove
 (`!apv:byte.
     (val(word_sub (word_zx apv:int32) (word 30)) = 0 <=> val apv = 30) /\
     (word_sub (word_zx apv:int32) (word 30) = word 0 <=> val apv = 30)`,
  GEN_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ; S2N_RSV_VAL_ZX8] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[]);;

let S2N_RSV_WIPE_ARITH = prove
 (`!len:int16 iwc:int32.
     val len <= val iwc
     ==> val(word_sub iwc (word_zx len):int32) = val iwc - val len /\
         MIN (val iwc - val len) (val iwc) = val iwc - val len /\
         val iwc - (val iwc - val len) = val len /\
         ~(val iwc < val(word_zx len:int32))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; S2N_RSV_VAL_ZX16] THEN
  ASM_REWRITE_TAC[NOT_LT] THEN
  REWRITE_TAC[ARITH_RULE `MIN a b = if a <= b then a else b`] THEN
  SUBGOAL_THEN `val(iwc:int32) - val(len:int16) <= val iwc`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_RSV_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let S2N_RSV_BYTELIST_1 = prove
 (`!(a:int64) x s.
     read (memory :> bytelist(a,1)) s = [x] <=>
     read (memory :> bytes8 a) s = x`,
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[LENGTH; num_of_bytelist; ARITH; MULT_CLAUSES; ADD_CLAUSES] THEN
  REWRITE_TAC[VAL_EQ]);;

let S2N_RSV_BYTELIST2 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,2)) s =
     [word_subword (read (memory :> bytes16 a) s) (0,8);
      word_subword (read (memory :> bytes16 a) s) (8,8)]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT] THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; BYTES8_ELEMENT; READ_ELEMENT] THEN
  REWRITE_TAC[CONS_11] THEN CONV_TAC WORD_BLAST);;

let S2N_RSV_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word_subword w (8,8); word_subword w (0,8)]`,
  GEN_TAC THEN
  REWRITE_TAC[tls_u16; tls_uint; ARITH_RULE `2 = SUC(SUC 0)`;
              bytelist_of_num; REVERSE; APPEND; CONS_11; word_subword] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1]);;

let S2N_RSV_FRAME_ICTX = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m' ictx octx.
     s2n_hmac_frame mdr ko m [ictx] m'
     ==> s2n_hmac_frame mdr ko m [ictx; octx] m'`,
  REWRITE_TAC[s2n_hmac_frame; MEM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The contracts of AWS-LC's digest functions for a stack bound sk imply     *)
(* those for any larger bound (the stack ranges are nested): the             *)
(* hypotheses are weakened to the bound 4032 at the start, so that the       *)
(* stack ranges of all the callees are numerals.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_RSV_SK_CONTAINED = prove
 (`!(sp:int64) sk sk'.
     sk <= sk' /\ sk' < 2 EXP 64
     ==> contained (word_sub sp (word sk),sk) (word_sub sp (word sk'),sk')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word sk)) (word_sub sp (word sk')):int64 =
    word(sk' - sk)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE `word_sub (word_sub x a) (word_sub x b):int64 =
                           word_sub b a`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(sk' - sk) MOD 2 EXP 64 = sk' - sk` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_RSV_SK_LEAF_TAC =
  let contained_tac =
    FIRST [MATCH_ACCEPT_TAC CONTAINED_REFL;
           MATCH_MP_TAC S2N_RSV_SK_CONTAINED THEN ASM_REWRITE_TAC[]] in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN contained_tac in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_RSV_SK_SUBSUMED_TAC =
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
      | _ -> S2N_RSV_SK_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RSV_MONO_TAC def =
  let stk sk = mk_pair(list_mk_icomb "word_sub"
                        [`stackpointer:int64`; mk_comb(`word:num->int64`,sk)],
                       sk) in
  let small = stk `sk:num` and big = stk `sk':num` in
  let sub_tac =
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC big THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RSV_SK_CONTAINED THEN ASM_REWRITE_TAC[];
      FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
             ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
             ASM_REWRITE_TAC[] THEN NO_TAC]] in
  let nov_tac (asl,w as g) =
    match w with
      Comb(Comb(Const("nonoverlapping",_),x),y) when x = small -> sub_tac g
    | Comb(Comb(Const("nonoverlapping",_),x),y) when y = small ->
        (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN sub_tac) g
    | _ -> ASM_REWRITE_TAC[] g in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[def] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC_ALL o check (is_forall o concl)) THEN
  REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN nov_tac; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC (rand(concl th))) THEN
  ASM_REWRITE_TAC[] THEN S2N_RSV_SK_SUBSUMED_TAC;;

let S2N_RSV_MD_MONO = prove
 (`!f ea el ev sk sk' ka kl (mdr:num->int64->num->byte list->bool) mds.
     sk <= sk' /\ sk' < 2 EXP 64
     ==> evp_md_ctx_md_contract f ea el ev sk ka kl mdr mds
         ==> evp_md_ctx_md_contract f ea el ev sk' ka kl mdr mds`,
  S2N_RSV_MONO_TAC evp_md_ctx_md_contract);;

let S2N_RSV_SIZE_MONO = prove
 (`!f ea el ev sk sk' ka kl (mdr:num->int64->num->byte list->bool) HL.
     sk <= sk' /\ sk' < 2 EXP 64
     ==> evp_md_ctx_size_contract f ea el ev sk ka kl mdr HL
         ==> evp_md_ctx_size_contract f ea el ev sk' ka kl mdr HL`,
  S2N_RSV_MONO_TAC evp_md_ctx_size_contract);;

let S2N_RSV_FINAL_MONO = prove
 (`!f ea el ev sk sk' ka kl (mdr:num->int64->num->byte list->bool)
    (ko:num->K) (H:num->byte list->byte list) HL.
     sk <= sk' /\ sk' < 2 EXP 64
     ==> evp_digestfinal_ex_contract f ea el ev sk ka kl mdr ko H HL
         ==> evp_digestfinal_ex_contract f ea el ev sk' ka kl mdr ko H HL`,
  S2N_RSV_MONO_TAC evp_digestfinal_ex_contract);;

let S2N_RSV_XOF_MONO = prove
 (`!f ea el ev sk sk' ka kl (mdr:num->int64->num->byte list->bool)
    (ko:num->K) (H:num->byte list->byte list) HL.
     sk <= sk' /\ sk' < 2 EXP 64
     ==> evp_digestfinalxof_contract f ea el ev sk ka kl mdr ko H HL
         ==> evp_digestfinalxof_contract f ea el ev sk' ka kl mdr ko H HL`,
  S2N_RSV_MONO_TAC evp_digestfinalxof_contract);;

let S2N_RSV_COPY_MONO = prove
 (`!f ea el ev sk sk' ka kl (mdr:num->int64->num->byte list->bool)
    (ko:num->K).
     sk <= sk' /\ sk' < 2 EXP 64
     ==> evp_md_ctx_copy_ex_contract f ea el ev sk ka kl mdr ko
         ==> evp_md_ctx_copy_ex_contract f ea el ev sk' ka kl mdr ko`,
  S2N_RSV_MONO_TAC evp_md_ctx_copy_ex_contract);;

let S2N_RSV_UPDATE_MONO = prove
 (`!f ea el ev sk sk' ka kl (mdr:num->int64->num->byte list->bool)
    (ko:num->K).
     sk <= sk' /\ sk' < 2 EXP 64
     ==> evp_digestupdate_contract f ea el ev sk ka kl mdr ko
         ==> evp_digestupdate_contract f ea el ev sk' ka kl mdr ko`,
  S2N_RSV_MONO_TAC evp_digestupdate_contract);;

(* ------------------------------------------------------------------------- *)
(* The predicates of an HMAC state depend only on its 432 bytes. Between     *)
(* the calls of the HMAC functions the predicate is frozen: the 432 bytes    *)
(* become an abbreviation fzN and the predicate a fact about any state       *)
(* with those bytes, which the simulation keeps; it is thawed (stated at     *)
(* the current state) before the next call.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RSV_SUBREAD = prove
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

let S2N_RSV_SUBREADS = prove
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
  MATCH_MP_TAC S2N_RSV_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RSV_FRAME_TAC =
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
                 S2N_RSV_SUBREADS in
      let th1 = MP th eqth in
      let idx = assoc c ["bytes64",0; "bytes32",1; "bytes16",2; "bytes8",3] in
      let th2 = el idx (CONJUNCTS th1) in
      let th3 = MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2)))) in
      if k = 0 then REWRITE_RULE[WORD_ADD_0] th3 else th3 in
    REWRITE_TAC(map one reads));;

let S2N_RSV_STATE_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key msg
    s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st,432)) s'
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s')`,
  S2N_RSV_FRAME_TAC);;

let S2N_RSV_KEYED_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st,432)) s'
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s')`,
  S2N_RSV_FRAME_TAC);;

let S2N_RSV_STATE_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key msg s0.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s0
     ==> !s. read (memory :> bytes(st,432)) s =
             read (memory :> bytes(st,432)) s0
             ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                   okctx alg key msg s`,
  MESON_TAC[S2N_RSV_STATE_FRAME]);;

let S2N_RSV_KEYED_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key s0.
     s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       s0
     ==> !s. read (memory :> bytes(st,432)) s =
             read (memory :> bytes(st,432)) s0
             ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                   okctx alg key s`,
  MESON_TAC[S2N_RSV_KEYED_FRAME]);;

let s2n_rsv_hmac_pred tm =
  match strip_comb tm with
    (Const(("s2n_hmac_state_gcc13_O2"|"s2n_hmac_keyed_gcc13_O2"),_),l) ->
      (last l, el 5 l)
  | _ -> failwith "s2n_rsv_hmac_pred";;

let s2n_rsv_frozen tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_rsv_hmac_pred c); c;;

let s2n_rsv_freeze_count = ref 0;;

let S2N_RSV_FREEZE_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let th = snd(find (fun (_,th) ->
      try fst(s2n_rsv_hmac_pred(concl th)) = sv with Failure _ -> false)
      asl) in
    let st = snd(s2n_rsv_hmac_pred(concl th)) in
    let () = s2n_rsv_freeze_count := !s2n_rsv_freeze_count + 1 in
    let v = mk_var("fz"^string_of_int(!s2n_rsv_freeze_count),`:num`) in
    let reg = vsubst[st,`st:int64`; sv,`s:armstate`]
                `read (memory :> bytes(st:int64,432)) (s:armstate)` in
    let fth = MATCH_MP (if fst(dest_const(fst(strip_comb(concl th)))) =
                           "s2n_hmac_state_gcc13_O2"
                        then S2N_RSV_STATE_FROZEN
                        else S2N_RSV_KEYED_FROZEN) th in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
      can s2n_rsv_frozen (concl th')))) THEN
    UNDISCH_THEN (concl th) (K ALL_TAC) THEN
    ASSUME_TAC fth THEN ABBREV_TAC(mk_eq(v,reg)));;

let S2N_RSV_THAW_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) -> can s2n_rsv_frozen (concl th)) asl) in
    let st = snd(s2n_rsv_hmac_pred(s2n_rsv_frozen(concl fz))) in
    let reg = vsubst[st,`st:int64`; sv,`s:armstate`]
                `read (memory :> bytes(st:int64,432)) (s:armstate)` in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = reg) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers (from s2n_record_parse_aead_proof.ml): the current     *)
(* state, the value of a component in it, non-NULL addresses in regions      *)
(* disjoint from (word 0,1), the facts read Wn s = v (also with the          *)
(* masks of the length removed), S2N_SUBROUTINE_SIM_TAC with the             *)
(* arguments named by the callee's variables (whose side conditions may      *)
(* also be empty regions or arithmetic), and S2N_RUN_TAC of common.ml        *)
(* with extra stops.                                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_rsv_state_num w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_rsv_state_num";;

let s2n_rsv_value (asl,w) c =
  let l = mk_comb(c,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let s2n_rsv_pc (asl,w) = s2n_rsv_value (asl,w) `read PC`;;

let S2N_RSV_NONZERO_TAC a n offs =
  W(fun (asl,w) ->
    let tm = list_mk_icomb "nonoverlapping"
               [mk_pair(a,mk_small_numeral n); `(word 0:int64,1)`] in
    let th = snd(find (fun (_,th) -> concl th = tm) asl) in
    MAP_EVERY (fun i ->
      ASSUME_TAC(MATCH_MP S2N_RSV_NONZERO
        (CONJ th (EQT_ELIM(NUM_LT_CONV
          (mk_binop `(<):num->num->bool` (mk_small_numeral i)
                    (mk_small_numeral n)))))))
     offs);;

let S2N_RSV_WFACT0_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64;
                                                S2N_RSV_ZX16] THENC
                                   TRY_CONV WORD_REDUCE_CONV)) wth));;

let S2N_RSV_WFACT_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64;
                                                S2N_RSV_ZX16; WORD_SUB_0;
                                                S2N_RSV_ZXZX;
                                                S2N_RSV_AND16] THENC
                                   TRY_CONV WORD_REDUCE_CONV)) wth));;

let S2N_RSV_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_RSV_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_RSV_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_RSV_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_RSV_SIM_TAC: subth vars do not match ilist0" in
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
              print_string "S2N_RSV_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_RSV_SIM_TAC: a precondition left")));;

let s2n_rsv_sim th =
  S2N_RSV_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RSV_EX,
                   CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th);;

let s2n_rsv_env =
  ["pc",`pc:num`; "returnaddress",`read X30 s`; "stackpointer",`read SP s`;
   "tga",`tga:int64`; "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`;
   "ev",`ev:num`; "msf",`msf:int64`; "mdf",`mdf:int64`; "szf",`szf:int64`;
   "fnf",`fnf:int64`; "xff",`xff:int64`; "cpf",`cpf:int64`; "duf",`duf:int64`;
   "sk",`4032`; "ka",`ka:int64`; "kl",`kl:num`;
   "mdr",`mdr:num->int64->num->byte list->bool`; "ko",`ko:num->K`;
   "mds",`mds:num->int64`; "H",`H:num->byte list->byte list`;
   "HL",`HL:num->num`;
   "ictx",`ictx:int64`; "ikctx",`ikctx:int64`; "octx",`octx:int64`;
   "okctx",`okctx:int64`; "key",`mkey:byte list`; "st",`mac:int64`];;

let S2N_RSV_RUN_UNTIL_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RSV_RUN_UNTIL_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_RSV_RUN_UNTIL_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RSV_RUN_UNTIL_TAC: no decoding" in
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
                           failwith "S2N_RSV_RUN_UNTIL_TAC: TLS variable")
              | None -> failwith "S2N_RSV_RUN_UNTIL_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic on numerals and words that leaves the terms 2 EXP n alone      *)
(* (as in s2n_record_parse_aead_proof.ml), and the callee theorems           *)
(* specialized to the arguments of the calls (the HMAC algorithm 0).         *)
(* ------------------------------------------------------------------------- *)

let S2N_RSV_REDUCE_CONV =
  let has_exp t = can (find_term (fun x -> match x with
      Const("EXP",_) -> true | _ -> false)) t in
  let conv t = if has_exp t then failwith "S2N_RSV_REDUCE_CONV"
               else (WORD_RED_CONV ORELSEC NUM_RED_CONV) t in
  REWRITE_CONV[MAX; MIN] THENC DEPTH_CONV conv THENC REWRITE_CONV[];;

let S2N_RSV_RAW_READ =
  let th = SPECL [`word_add conn (word 1712):int64`;
                  `word_zx(len:int16):int32`;
                  `idata:int64`; `word 0:int32`; `iwc:int32`; `ifl:byte`]
             S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`conn:int64`; `len:int16`; `idata:int64`; `iwc:int32`; `ifl:byte`]
   (REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; LE_0;
                 S2N_RSV_VAL_ZX16] th);;

let S2N_RSV_DIGEST_SIZE =
  let th = SPECL [`word 0:int32`]
             S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  CONV_RULE(REWRITE_CONV[s2n_hmac_digest_sizes_gcc13_O2] THENC
            S2N_RSV_REDUCE_CONV THENC REWRITE_CONV[EL; HD]) th;;

let S2N_RSV_UPDATE0 size =
  let th = SPEC_ALL S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = INST [`0`,`alg:num`; size,`size:int32`] th in
  let th2 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (CONV_RULE S2N_RSV_REDUCE_CONV th1) in
  let cond = mk_neg(mk_binop `(<=):num->num->bool` `2 EXP 64`
     (mk_binop `(+):num->num->num`
       (mk_binop `(+):num->num->num` `s2n_hmac_block_gcc13_O2 0`
          `LENGTH(msg:byte list)`)
       (rhs(concl(S2N_RSV_REDUCE_CONV (mk_comb(`val:int32->num`,size))))))) in
  let cond = rand(concl(REWRITE_CONV[GSYM ADD_ASSOC] cond)) in
  let th3 = REWRITE_RULE[ASSUME cond] th2 in
  GEN_ALL(REWRITE_RULE[IMP_IMP] (DISCH cond th3));;

let S2N_RSV_UPDATE_8 = S2N_RSV_UPDATE0 `word 8:int32`;;

let S2N_RSV_UPDATE_1 = S2N_RSV_UPDATE0 `word 1:int32`;;

let S2N_RSV_UPDATE_LEN =
  REWRITE_RULE[S2N_RSV_VAL_ZX16] (S2N_RSV_UPDATE0 `word_zx(len:int16):int32`);;

let S2N_RSV_DIGEST0 =
  let th = SPEC_ALL S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = INST [`0`,`alg:num`; `word 0:int32`,`size:int32`] th in
  GEN_ALL(CONV_RULE(REWRITE_CONV[s2n_hash_digest_sizes_gcc13_O2] THENC
    S2N_RSV_REDUCE_CONV THENC REWRITE_CONV[EL; HD]) th1);;

let S2N_RSV_VERIFY0 =
  let th = SPECL [`a:int64`; `b:int64`; `word 0:int32`; `[]:byte list`;
                  `[]:byte list`]
             S2N_HMAC_DIGEST_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`a:int64`; `b:int64`]
   (REWRITE_RULE[S2N_RSV_BYTELIST_0] (CONV_RULE S2N_RSV_REDUCE_CONV th));;

let S2N_RSV_INCREMENT =
  let th = SPECL [`blob:int64`; `data:int64`; `word 8:int32`;
                  `l:byte list`]
             S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`blob:int64`; `data:int64`; `l:byte list`]
   (REWRITE_RULE[ARITH_RULE `!x. 2 EXP 64 <= x + 1 <=> ~(x + 1 < 2 EXP 64)`]
     (REWRITE_RULE[ARITH_RULE `256 EXP 8 = 2 EXP 64`]
       (CONV_RULE S2N_RSV_REDUCE_CONV th)));;

let S2N_RSV_WIPE_N =
  let th = SPECL [`stuffer:int64`; `n:int32`; `bdata:int64`; `size:int32`;
                  `word 0:int32`; `wc:int32`]
             S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `n:int32`; `bdata:int64`; `size:int32`; `wc:int32`]
   (REWRITE_RULE[VAL_WORD_0; ARITH_RULE `!x. MIN 0 x = 0`] th);;

(* ------------------------------------------------------------------------- *)
(* s2n_hmac_update_u16(state, u), which has no theorem of its own: it        *)
(* stores the 16-bit u in network byte order on its stack and calls          *)
(* s2n_hmac_update for those 2 bytes; stated for the stack bound 4032        *)
(* of the digest contracts.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RSV_UPDATE2 =
  let th = SPECL [`st:int64`; `data:int64`; `word 2:int32`]
             S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`st:int64`; `data:int64`] (CONV_RULE S2N_RSV_REDUCE_CONV th);;

let S2N_RSV_UPDATE_U16_STMT =
 `!st u ictx ikctx octx okctx alg key msg mds (H:num->byte list->byte list)
   m pc returnaddress stackpointer tga mdf duf ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev 4032 ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev 4032 ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word 4160),4160))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(st = word 0) /\
     ALL (nonoverlapping (st,432))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 4160),4160; tlsb,libs2n_tls_size;
          ea,el; ka,kl; word 0,1] /\
     s2n_hmac_block_gcc13_O2 alg + LENGTH msg + 2 < 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_update_u16) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read (W1 :> bottom_16) s = u /\
               s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                 okctx alg key msg s /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ((read X0 s = word 0 /\
                 ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx
                        octx okctx alg key (APPEND msg (tls_u16 u)) s /\
                      s2n_hmac_frame mdr ko m [ictx] m') \/
                (~(alg = 0) /\
                 read X0 s = word 0xffffffff /\
                 read (memory :> bytes32
                        (word_add tlsb (word tls_s2n_errno))) s =
                 word S2N_ERR_HASH_UPDATE_FAILED)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4160),4160);
                      memory :> bytes(word_add st (word 8),4);
                      memory :> bytes(word_add st (word 32),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_RSV_UPDATE_U16_TAC =
  MAP_EVERY X_GEN_TAC [`st:int64`; `u:int16`; `ictx:int64`; `ikctx:int64`;
    `octx:int64`; `okctx:int64`; `alg:num`; `key:byte list`; `msg:byte list`;
    `mds:num->int64`; `H:num->byte list->byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 4160 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mdf:int64`;
    `duf:int64`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4160):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(2 EXP 64 <= s2n_hmac_block_gcc13_O2 alg + LENGTH(msg:byte list) + 2)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_LE]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP S2N_RSV_NONZERO
   (CONJ (ASSUME `nonoverlapping (stackpointer:int64,4160) (word 0,1)`)
         (ARITH_RULE `4152 < 4160`))) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `u:int16 = word_zx(x1:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read (W1 :> bottom_16) s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                    DIMINDEX_16] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  S2N_RSV_FREEZE_TAC THEN
  ARM_STEPS_TAC S2N_RSV_EX (1--7) THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add stackpointer (word 4152),2)) s7 =
    tls_u16 (word_zx(x1:int64))`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RSV_BYTELIST2; S2N_RSV_TLS_U16] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONS_11] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  S2N_RSV_THAW_TAC THEN S2N_RSV_WFACT0_TAC 2 THEN
  S2N_RSV_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RSV_EX,
                   S2N_RSV_UPDATE2)
   ["st",`st:int64`; "data",`word_add stackpointer (word 4152):int64`;
    "d",`tls_u16 (word_zx(x1:int64))`; "ictx",`ictx:int64`;
    "ikctx",`ikctx:int64`; "octx",`octx:int64`; "okctx",`okctx:int64`;
    "alg",`alg:num`; "key",`key:byte list`; "msg",`msg:byte list`;
    "mds",`mds:num->int64`; "H",`H:num->byte list->byte list`;
    "m",`m:num`; "pc",`pc:num`; "returnaddress",`read X30 s`;
    "stackpointer",`read SP s`; "tga",`tga:int64`; "mdf",`mdf:int64`;
    "duf",`duf:int64`; "sk",`4032`; "ka",`ka:int64`; "kl",`kl:num`;
    "mdr",`mdr:num->int64->num->byte list->bool`; "ko",`ko:num->K`;
    "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`; "ev",`ev:num`] 8 THEN
  TRY S2N_RSV_FREEZE_TAC THEN
  ARM_STEPS_TAC S2N_RSV_EX (9--10) THEN
  TRY S2N_RSV_THAW_TAC THEN
  S2N_FINAL_TAC THEN
  TRY(DISJ1_TAC THEN EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN NO_TAC);;

let S2N_RSV_UPDATE_U16 =
  prove(S2N_RSV_UPDATE_U16_STMT, S2N_RSV_UPDATE_U16_TAC);;

(* ------------------------------------------------------------------------- *)
(* The calls, keyed by the entry addresses of the callees: the HMAC          *)
(* state is thawed before and frozen after the calls of the HMAC             *)
(* functions; the case splits on the outcomes that depend on data (the       *)
(* wrap-around of the sequence number, the size of the payload, a wipe       *)
(* of no bytes) are made before the calls.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RSV_CS = S2N_CALCULATE_STACKTRACE_TAC S2N_RSV_EX;;

(* The message absorbed so far by the frozen HMAC state                      *)

let s2n_rsv_msg asl =
  let fz = snd(find (fun (_,th) -> can s2n_rsv_frozen (concl th)) asl) in
  el 12 (snd(strip_comb(s2n_rsv_frozen(concl fz))));;

let s2n_rsv_ka = `read (memory :> bytes(ka,kl)) s`;;

let S2N_RSV_RAW_READ_CALL k =
  S2N_RSV_WFACT0_TAC 1 THEN
  s2n_rsv_sim S2N_RSV_RAW_READ
   (["conn",`conn:int64`; "len",`len:int16`; "idata",`idata:int64`;
     "iwc",`iwc:int32`; "ifl",`ifl:byte`] @ s2n_rsv_env) k;;

let S2N_RSV_DIGEST_SIZE_CALL k =
  S2N_RSV_WFACT0_TAC 0 THEN
  s2n_rsv_sim S2N_RSV_DIGEST_SIZE (["out",`read X1 s`] @ s2n_rsv_env) k;;

let S2N_RSV_RESET_CALL k =
  S2N_RSV_THAW_TAC THEN
  s2n_rsv_sim S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["st",`read X0 s`; "alg",`0`; "m",s2n_rsv_ka] @ s2n_rsv_env) k THEN
  S2N_RSV_FREEZE_TAC;;

(* The updates with the sequence number (8 bytes), the content type (1 byte) *)
(* and the payload (len bytes, after a case split on its size)               *)

let S2N_RSV_UPDATE_CALL k =
  S2N_RSV_THAW_TAC THEN S2N_RSV_WFACT_TAC 2 THEN
  W(fun (asl,w) ->
    let s = rand w in
    let x2 = s2n_rsv_value (asl,w) `read X2` in
    let msg = s2n_rsv_msg asl in
    let env = ["st",`mac:int64`; "data",`read X1 s`; "alg",`0`; "msg",msg;
               "m",s2n_rsv_ka] @ s2n_rsv_env in
    if x2 = `word 8:int64` then
      s2n_rsv_sim S2N_RSV_UPDATE_8 (("d",`seq:byte list`)::env) k
    else if x2 = `word 1:int64` then
      SUBGOAL_THEN
       (vsubst[s,`s:armstate`]
         `read (memory :> bytelist(h:int64,1)) (s:armstate) = [t:byte]`)
      ASSUME_TAC THENL [ASM_REWRITE_TAC[S2N_RSV_BYTELIST_1]; ALL_TAC] THEN
      s2n_rsv_sim S2N_RSV_UPDATE_1 (("d",`[t:byte]`)::env) k
    else
      ASM_CASES_TAC `17535 < val(len:int16)` THEN
      s2n_rsv_sim S2N_RSV_UPDATE_LEN
       (("d",`ct:byte list`)::("len",`len:int16`)::env) k) THEN
  TRY S2N_RSV_FREEZE_TAC;;

(* The updates with the version v and the length len (2 bytes each)          *)

let S2N_RSV_U16_CALL k =
  S2N_RSV_THAW_TAC THEN
  W(fun (asl,w) ->
    let s = rand w in
    let x1 = s2n_rsv_value (asl,w) `read X1` in
    let u = if can (find_term (fun t -> t = `v:int16`)) x1 then `v:int16`
            else `len:int16` in
    let msg = s2n_rsv_msg asl in
    SUBGOAL_THEN
     (mk_eq(vsubst[s,`s:armstate`] `read (W1 :> bottom_16) (s:armstate)`,u))
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[WORD_SUB_0; S2N_RSV_ZXZX; S2N_RSV_ZX16; S2N_RSV_AND16;
                  S2N_RSV_SUBWORD16];
      ALL_TAC] THEN
    s2n_rsv_sim S2N_RSV_UPDATE_U16
     (["st",`mac:int64`; "u",u; "alg",`0`; "msg",msg; "m",s2n_rsv_ka] @
      s2n_rsv_env) k) THEN
  TRY S2N_RSV_FREEZE_TAC;;

let S2N_RSV_INC_CALL k =
  ASM_CASES_TAC `tls_num (seq:byte list) + 1 < 2 EXP 64` THEN
  s2n_rsv_sim S2N_RSV_INCREMENT
   (["blob",`read X0 s`; "data",`seqp:int64`; "l",`seq:byte list`] @
    s2n_rsv_env) k;;

let S2N_RSV_DIGEST_CALL k =
  S2N_RSV_THAW_TAC THEN S2N_RSV_WFACT_TAC 2 THEN
  W(fun (asl,w) ->
    s2n_rsv_sim S2N_RSV_DIGEST0
     (["st",`mac:int64`; "out",`read X1 s`; "alg",`0`;
       "msg",s2n_rsv_msg asl; "m",s2n_rsv_ka] @ s2n_rsv_env) k) THEN
  TRY S2N_RSV_FREEZE_TAC;;

let S2N_RSV_VERIFY_CALL k =
  S2N_RSV_WFACT_TAC 2 THEN
  s2n_rsv_sim S2N_RSV_VERIFY0
   (["a",`read X0 s`; "b",`read X1 s`] @ s2n_rsv_env) k;;

let S2N_RSV_REREAD_CALL k =
  s2n_rsv_sim S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["stuffer",`read X0 s`] @ s2n_rsv_env) k;;

(* The count of bytes after the payload (with the arithmetic of the wipe)    *)

let S2N_RSV_SUB_OVERFLOW_CALL k =
  MP_TAC(SPECL [`len:int16`; `iwc:int32`] S2N_RSV_WIPE_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  S2N_RSV_WFACT_TAC 0 THEN S2N_RSV_WFACT_TAC 1 THEN
  W(fun g ->
    s2n_rsv_sim S2N_SUB_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     (["a",s2n_rsv_value g `read W0`; "b",s2n_rsv_value g `read W1`;
       "out",`read X2 s`] @ s2n_rsv_env) k);;

(* The wipe, after a case split on whether the count is 0 (with the minimum  *)
(* of the callee in the form of its instance, and val iwc - 0 = val len for  *)
(* the count 0, as the rewriting produces them)                              *)

let S2N_RSV_WIPE_N_CALL k =
  W(fun (asl,w) -> let s = rand w in
    SUBGOAL_THEN (vsubst[s,`s:armstate`]
      `read W1 (s:armstate) = word_sub (iwc:int32) (word_zx(len:int16))`)
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_SUB_0; S2N_RSV_ZXZX];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `MIN (val(word_sub (iwc:int32) (word_zx(len:int16)))) (val iwc) =
    val iwc - val len` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `val(iwc:int32) - val(len:int16) = 0` THENL
   [SUBGOAL_THEN `val(iwc:int32) - 0 = val(len:int16)` ASSUME_TAC THENL
     [UNDISCH_TAC `val(iwc:int32) - val(len:int16) = 0` THEN
      UNDISCH_TAC `val(len:int16) <= val(iwc:int32)` THEN ARITH_TAC;
      ALL_TAC];
    ALL_TAC] THEN
  s2n_rsv_sim S2N_RSV_WIPE_N
   (["stuffer",`read X0 s`;
     "n",`word_sub (iwc:int32) (word_zx(len:int16))`;
     "bdata",`idata:int64`; "size",`isize:int32`; "wc",`iwc:int32`] @
    s2n_rsv_env) k;;

let s2n_rsv_subs extra =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_RSV_CS [`pc:num`; `read X30 s`] k);
   layout "s2n_stuffer_raw_read", S2N_RSV_RAW_READ_CALL;
   layout "s2n_hmac_digest_size_fn", S2N_RSV_DIGEST_SIZE_CALL] @ extra;;

let S2N_RSV_RUN_TAC extra stops =
  S2N_RSV_RUN_UNTIL_TAC (S2N_RSV_EX, s2n_rsv_subs extra) stops;;

let s2n_rsv_lemmas =
  [VAL_EQ_0; WORD_SUB_0; INT_SUB_RZERO; S2N_RSV_ZXZX; COND_ID];;

let S2N_RSV_DRIVE_TAC lemmas extra stops =
  let run = S2N_RSV_RUN_TAC extra stops in
  let pc_off t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let rec drive n (asl,w as g) =
    if n = 0 then ALL_TAC g else
    let pcv = s2n_rsv_pc g in
    if pcv = `returnaddress:int64` || is_var pcv ||
       (match pc_off pcv with Some m -> mem m stops | None -> false)
    then ALL_TAC g
    else (S2N_PC_TAC lemmas THEN run THEN drive (n - 1)) g in
  run THEN drive 20;;

let s2n_rsv_all_subs =
  [layout "s2n_hmac_reset", S2N_RSV_RESET_CALL;
   layout "s2n_hmac_update", S2N_RSV_UPDATE_CALL;
   layout "s2n_hmac_update_u16", S2N_RSV_U16_CALL;
   layout "s2n_increment_sequence_number", S2N_RSV_INC_CALL;
   layout "s2n_hmac_digest", S2N_RSV_DIGEST_CALL;
   layout "s2n_hmac_digest_verify", S2N_RSV_VERIFY_CALL;
   layout "s2n_stuffer_reread", S2N_RSV_REREAD_CALL;
   layout "s2n_sub_overflow", S2N_RSV_SUB_OVERFLOW_CALL;
   layout "s2n_stuffer_wipe_n", S2N_RSV_WIPE_N_CALL];;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the result predicate expanded at the state, the values *)
(* of 16-bit and 32-bit variables abbreviated for the frame (CONTAINED_TAC   *)
(* ignores the facts about val), the last contents of AWS-LC's region as the *)
(* witness, the frames of the calls composed from the first contents m, and  *)
(* the keyed HMAC state from its frozen predicate.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RSV_FRAME_CHAIN_TAC =
  W(fun (asl,w) ->
    let mdr,ko,start,qs,stop =
      match strip_comb w with
        Const("s2n_hmac_frame",_),[a;b;c;d;e] -> a,b,c,d,e
      | _ -> failwith "S2N_RSV_FRAME_CHAIN_TAC" in
    let ictx,octx =
      match dest_list qs with
        [x;y] -> x,y
      | _ -> failwith "S2N_RSV_FRAME_CHAIN_TAC" in
    let frames = mapfilter (fun (_,th) ->
      match strip_comb(concl th) with
        Const("s2n_hmac_frame",_),[_;_;a;_;_] -> a,th
      | _ -> failwith "frame") asl in
    let lift th =
      match strip_comb(concl th) with
        _,[_;_;a;ps;b] ->
          if ps = qs then th
          else MP (SPECL [mdr;ko;a;b;ictx;octx] S2N_RSV_FRAME_ICTX) th
      | _ -> failwith "S2N_RSV_FRAME_CHAIN_TAC" in
    let rec chain th =
      let b = rand(concl th) in
      if b = stop then th else
      chain (MATCH_MP S2N_HMAC_FRAME_TRANS
               (CONJ th (lift(assoc b frames)))) in
    ACCEPT_TAC(chain(lift(assoc start frames))));;

let S2N_RSV_KEYED_TAC =
  W(fun (asl,w) ->
    let fz = snd(find (fun (_,th) -> can s2n_rsv_frozen (concl th)) asl) in
    X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SPEC `s:armstate` fz) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[]);;

let S2N_RSV_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[s2n_record_parse_stream_result_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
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
  ASM_REWRITE_TAC[S2N_RSV_BYTELIST_0; REPLICATE];;

let S2N_RSV_WITNESS_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Const("?",_),Abs(v,bod)) ->
        let l = lhand(hd(conjuncts bod)) in
        if not(vfree_in v l) && not(is_comb l && is_const(rator l) &&
                                    fst(dest_const(rator l)) = "read")
        then EXISTS_TAC l
        else
          let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                           lhand(concl th) = l) asl) in
          EXISTS_TAC(rhs(concl th))
    | _ -> ALL_TAC);;

let S2N_RSV_END_TAC =
  S2N_RSV_FINAL_TAC THEN REPEAT CONJ_TAC THEN S2N_RSV_WITNESS_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; MATCH_ACCEPT_TAC S2N_HMAC_FRAME_REFL;
         S2N_RSV_FRAME_CHAIN_TAC; S2N_RSV_KEYED_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RSV_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`cs:int64`; `conn:int64`; `h:int64`; `ivp:int64`; `mac:int64`;
    `seqp:int64`; `key:int64`; `ra:int64`; `c:int64`; `t:byte`; `v:int16`;
    `len:int16`; `idata:int64`; `isize:int32`; `iwc:int32`; `ifl:byte`;
    `apv:byte`; `isv:int32`; `seq:byte list`; `ct:byte list`;
    `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `mkey:byte list`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 4400 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `msf:int64`; `mdf:int64`;
    `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`; `duf:int64`;
    `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `sk <= 4032 /\ 4032 < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MAP_EVERY (fun mono ->
    FIRST_X_ASSUM(fun th ->
      ASSUME_TAC(MATCH_MP (MATCH_MP mono
        (CONJ (ASSUME `sk <= 4032`) (ASSUME `4032 < 2 EXP 64`))) th)))
   [S2N_RSV_MD_MONO; S2N_RSV_SIZE_MONO; S2N_RSV_FINAL_MONO;
    S2N_RSV_XOF_MONO; S2N_RSV_COPY_MONO; S2N_RSV_UPDATE_MONO] THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4400):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC];;

(* Non-NULL addresses and bounds before the simulation                       *)

let S2N_RSV_START_TAC =
  S2N_RSV_NONZERO_TAC `stackpointer:int64` 4400
   [4288; 4283; 4312; 4336; 4284] THEN
  S2N_RSV_NONZERO_TAC `conn:int64` 4280 [1712] THEN
  S2N_RSV_NONZERO_TAC `mac:int64` 432 [0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  SUBGOAL_THEN `~(val(iwc:int32) < val(len:int16))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `val(len:int16) < 65536` ASSUME_TAC THENL
   [MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(stackpointer:int64) + 4400 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RSV_NOWRAP THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

(* At s0: the sequence number as a number, the algorithm 0 of the state, and *)
(* the frozen predicate of the keyed state                                   *)

let S2N_RSV_S0_TAC =
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] o
    check (fun th ->
      concl th = `read (memory :> bytelist(seqp,8)) s0 = seq`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes32 mac) s0 = word 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can s2n_rsv_hmac_pred (concl th))) THEN
    REWRITE_TAC[s2n_hmac_keyed_gcc13_O2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  S2N_RSV_FREEZE_TAC;;

let S2N_RSV_INIT_TAC =
   ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
   ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
   ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
   ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
   ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
   ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
   ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
   ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
   ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
   ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
   ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
   ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_RECORD_PARSE_STREAM_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_PARSE_STREAM_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RSV_INTRO_TAC THEN S2N_RSV_START_TAC THEN S2N_RSV_INIT_TAC THEN
  S2N_RSV_S0_TAC THEN
  S2N_RSV_DRIVE_TAC (S2N_RSV_APV30::s2n_rsv_lemmas) s2n_rsv_all_subs [] THEN
  S2N_RSV_END_TAC);;
