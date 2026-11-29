(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_evp_hash_digest_spec.ml: the call of          *)
(* s2n_hash_digest_size (through a corollary of its theorem for this case),  *)
(* the comparison of the size with s2n's length of the digests, and then the *)
(* calls of EVP_MD_CTX_md, EVP_DigestFinalXOF or EVP_MD_CTX_size and         *)
(* EVP_DigestFinal_ex through the PLT, with their contracts, and the cases   *)
(* of their results, with the error reports (two of which join the code of   *)
(* a third). The stack region has the symbolic size sk + 64, handled as in   *)
(* s2n_evp_hash_reset_proof.ml (the frame tactics are copies of those        *)
(* there, with a contained tactic for more forms of the addresses); the      *)
(* AWS-LC functions are called 16 bytes above the bottom of the region, and  *)
(* the facts about their window there are derived with the lemmas below.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EVP_HASH_DIGEST_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_evp_hash_digest"; "s2n_hash_digest_size_fn"; "plt_tls_get_addr";
    "plt_EVP_MD_CTX_md"; "plt_EVP_MD_CTX_size"; "plt_EVP_DigestFinal_ex";
    "plt_EVP_DigestFinalXOF"];;

(* ------------------------------------------------------------------------- *)
(* Small facts: the algorithm as a 32-bit word, the stack addresses that are *)
(* not NULL, the lengths of s2n's table of digest sizes, and the comparison  *)
(* of the length from the table (a byte) with the 32-bit size.               *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_DIGEST_VAL_ALG = prove
 (`!alg. alg <= 8 ==> val(word alg:int32) = alg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `alg <= 8` THEN ARITH_TAC);;

let S2N_EVP_HASH_DIGEST_ZX64 = prove
 (`!y:int32. val(word_zx y:int64) = val y`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

(* ~(word_add sp (word k) = word 0) for a 16-byte aligned sp and a numeral   *)
(* k that is not a multiple of 16                                            *)

let S2N_EVP_HASH_DIGEST_SP_NZ k =
  let n = mk_numeral(power_num (Num.num_of_int 2) (Num.num_of_int 64) -/
                     Num.num_of_int k) in
  let kt = mk_small_numeral k in
  let tm = mk_forall(`sp:int64`, mk_imp(`aligned 16 (sp:int64)`,
    mk_neg(mk_eq(mk_comb(mk_comb(`word_add:int64->int64->int64`,
                                 `sp:int64`),
                         mk_comb(`word:num->int64`,kt)), `word 0:int64`)))) in
  prove(tm,
    GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_eq(`sp:int64`,mk_comb(`word:num->int64`,n)))
     SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM (mk_abs(`x:int64`,
        mk_comb(mk_comb(`word_sub:int64->int64->int64`,`x:int64`),
                mk_comb(`word:num->int64`,kt))))) THEN
      REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int64 = x`] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      rator(concl th) = `aligned 16:int64->bool`)) THEN
    REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let S2N_EVP_HASH_DIGEST_SIZES_LE = prove
 (`!alg. alg <= 8 ==> EL alg s2n_hash_digest_sizes_gcc13_O2 <= 64`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `i <= 8 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/
               i = 6 \/ i = 7 \/ i = 8`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_EVP_HASH_DIGEST_CMP = prove
 (`!n x2. n <= 64
          ==> (val(word_sub
                    (word_zx(word_zx(word_zx(word n:byte):int32):int64):int32)
                    (word_zx(word_zx(word_zx(x2:int64):int32):int64):int32)) =
               0 <=>
               val(word_zx x2:int32) = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32] THEN
  SUBGOAL_THEN `(n MOD 2 EXP 8) MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [SUBGOAL_THEN `n MOD 2 EXP 8 = n` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n <= 64` THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n <= 64` THEN ARITH_TAC;
    MESON_TAC[]]);;

(* HI after CMP of the digest length (val a = h) with the zero-extended size *)

let S2N_EVP_HASH_DIGEST_HI = prove
 (`!(a:int64) b h. val a = h
                   ==> (val b <= h /\ ~(val(word_sub a b) = 0) <=> val b < h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_hash_digest_size, with a byte of the frame (not NULL) as  *)
(* its output and an algorithm of at most 8: the theorem of                  *)
(* s2n_hash_digest_size_spec.ml for that case, with its frame and            *)
(* postcondition reduced.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_DIGEST_DS =
  let th0 = S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th0)) in
  let th = SPEC_ALL th0 in
  let a1 = `~(out:int64 = word 0)` and a2 = `~(8 < val(alg:int32))` in
  GENL vs (REWRITE_RULE[IMP_IMP]
   (DISCH a1 (DISCH a2 (REWRITE_RULE[ASSUME a1; ASSUME a2] th))));;

let S2N_EVP_HASH_DIGEST_DS_TAC =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_EVP_HASH_DIGEST_GCC13_O2_EXEC,
    S2N_EVP_HASH_DIGEST_DS)
   [`word alg:int32`; `read X1 s`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

(* ------------------------------------------------------------------------- *)
(* The stack below the frame: the AWS-LC functions are called with the stack *)
(* pointer 16 bytes above the bottom of the frames (where                    *)
(* s2n_hash_digest_size has its frame), so their window of sk bytes is at    *)
(* word_sub (word_add stackpointer (word 16)) (word sk). Facts about it and  *)
(* about parts of regions, from those about the stack region of the          *)
(* statement.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_DIGEST_STACK_BOUND = prove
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

let S2N_EVP_HASH_DIGEST_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_EVP_HASH_DIGEST_WINDOW = prove
 (`!(sp:int64) sk j k b l.
     j <= k /\ nonoverlapping (word_sub sp (word sk),sk + k) (b,l)
     ==> nonoverlapping (word_sub (word_add sp (word j)) (word sk),sk) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk + k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word_sub (word_add sp (word j)) (word sk))
               (word_sub sp (word sk)):int64 = word j`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`j:num`; `j:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_EVP_HASH_DIGEST_INSIDE = prove
 (`!(sp:int64) sk i l k.
     i + l <= k
     ==> contained (word_add sp (word i),l) (word_sub sp (word sk),sk + k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add sp (word i)) (word_sub sp (word sk)):int64 =
    word(sk + i)`] THEN
  MP_TAC(REWRITE_RULE[LE_REFL]
   (ISPECL [`sk + i:num`; `sk + i:num`]
           (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
  ASM_ARITH_TAC);;

let S2N_EVP_HASH_DIGEST_SLOT = prove
 (`!(sp:int64) sk j i l k.
     sk + k <= 2 EXP 64 /\ j <= i /\ i + l <= k
     ==> nonoverlapping (word_add sp (word i),l)
                        (word_sub (word_add sp (word j)) (word sk),sk)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_add sp (word j):int64,k - j)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN
     `word_sub (word_add sp (word i)) (word_add sp (word j)):int64 =
      word(i - j)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`i - j:num`; `i - j:num`]
             (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC ALLOC_STACK_DISJOINT THEN ASM_ARITH_TAC]);;

(* The flip of a nonoverlapping fact, and the facts that the call of         *)
(* EVP_DigestFinal_ex needs: the output for HL alg bytes (at most n) and the *)
(* size slot of the frame, at stackpointer + 60, apart from the window and   *)
(* from each other, and not NULL.                                            *)

let S2N_EVP_HASH_DIGEST_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;
let S2N_EVP_HASH_DIGEST_FINAL_FACTS_TAC =
  SUBGOAL_THEN `HL(alg:num) <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `~(n < HL(alg:num))` THEN ARITH_TAC; ALL_TAC] THEN
  (* the output for HL alg bytes, from the facts for n bytes *)
  ASSUM_LIST(fun ths ->
    let sub th = MATCH_MP S2N_EVP_HASH_DIGEST_SUBREGION
                   (CONJ th (ASSUME `HL(alg:num) <= n`)) in
    let outn t = (match t with
        Comb(Comb(Const("nonoverlapping",_),Comb(Comb(Const(",",_),a),l)),_)
          -> a = `out:int64` && l = `n:num`
      | _ -> false) in
    let ths1 = mapfilter
      (fun th -> if outn (concl th) then sub th else fail()) ths in
    let ths2 = mapfilter (fun th ->
        let th' = S2N_EVP_HASH_DIGEST_FLIP th in
        if outn (concl th') then sub th' else fail()) ths in
    MAP_EVERY ASSUME_TAC (ths1 @ ths2)) THEN
  (* the slot of the size in the frame *)
  MP_TAC(ISPECL [`stackpointer:int64`; `sk:num`; `60`; `4`; `64`]
          S2N_EVP_HASH_DIGEST_INSIDE) THEN
  REWRITE_TAC[ARITH_RULE `60 + 4 <= 64`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`word_add stackpointer (word 60):int64,4`;
                 `out:int64,n:num`;
                 `word_sub stackpointer (word sk):int64,sk + 64`]
          CONTAINED_NONOVERLAPPING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> ACCEPT_TAC(S2N_EVP_HASH_DIGEST_FLIP th))];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP S2N_EVP_HASH_DIGEST_SUBREGION
     (CONJ (S2N_EVP_HASH_DIGEST_FLIP th) (ASSUME `HL(alg:num) <= n`)))) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `16`; `60`; `4`; `64`]
          S2N_EVP_HASH_DIGEST_SLOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC `stackpointer:int64` (S2N_EVP_HASH_DIGEST_SP_NZ 60)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_DIGEST_CONTAINED_TAC =
  let skv = `sk:num` in
  let rec off t =
    match t with
      Comb(Comb(Const("word_add",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b1 <> None && b2 <> None then failwith "off" else
        ((if b1 = None then b2 else b1), c1 + c2, e1 + e2)
    | Comb(Comb(Const("word_sub",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b2 <> None then failwith "off" else (b1, c1 - c2, e1 - e2)
    | Comb(Const("word",_),n) ->
        if is_numeral n then (None, dest_small_numeral n, 0)
        else if n = skv then (None, 0, 1)
        else (match n with
                Comb(Comb(Const("+",_),x),y) when x = skv && is_numeral y ->
                  (None, dest_small_numeral y, 1)
              | _ -> failwith "off")
    | Var(_,_) -> (Some t, 0, 0)
    | _ -> failwith "off" in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let (ba,ca,ea) = off a and (bb,cb,eb) = off b in
        if ba <> bb then failwith "S2N_EVP_HASH_DIGEST_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_EVP_HASH_DIGEST_CONTAINED_TAC" else
        let t = if e = 0 then mk_small_numeral c
                else mk_binop `(+):num->num->num` skv (mk_small_numeral c) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(`word:num->int64`,t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_EVP_HASH_DIGEST_CONTAINED_TAC");;

let S2N_EVP_HASH_DIGEST_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_EVP_HASH_DIGEST_CONTAINED_TAC in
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

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stacks of the callees (ALLOC_CONTAINED_TAC).             *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_DIGEST_SUBSUMED_TAC =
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
      | _ -> S2N_EVP_HASH_DIGEST_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EVP_HASH_DIGEST_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EVP_HASH_DIGEST_SUBSUMED_TAC;;

(* The end of a path: the postcondition, with its existentials, and the      *)
(* frame.                                                                    *)

let S2N_EVP_HASH_DIGEST_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_EVP_HASH_DIGEST_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

(* Facts about the window of the AWS-LC functions at stackpointer + 16, from *)
(* those about the stack region                                              *)

let S2N_EVP_HASH_DIGEST_WINDOW_TAC =
  let th = REWRITE_RULE[ARITH_RULE `16 <= 64`]
    (SPECL [`stackpointer:int64`; `sk:num`; `16`; `64`]
       S2N_EVP_HASH_DIGEST_WINDOW) in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun t -> try ASSUME_TAC(MATCH_MP th t) with Failure _ ->
                          ALL_TAC) ths);;

let S2N_EVP_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EVP_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EVP_HASH_DIGEST_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let result_tac =
    ASM_CASES_TAC `word_zx(r:int64):int32 = word 1` THENL
     [FIRST_X_ASSUM(fun th ->
        FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP th) THEN ASSUME_TAC th);
      ALL_TAC] in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `out:int64`; `size:int32`; `alg:num`; `ctx:int64`;
    `bs:byte list`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mdc,rest = CONJ_PAIR rest in
    let szc,rest = CONJ_PAIR rest in
    let fnc,rest = CONJ_PAIR rest in
    let xfc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "md" (REWRITE_RULE[evp_md_ctx_md_contract] mdc) THEN
    LABEL_TAC "size" (REWRITE_RULE[evp_md_ctx_size_contract] szc) THEN
    LABEL_TAC "final" (REWRITE_RULE[evp_digestfinal_ex_contract] fnc) THEN
    LABEL_TAC "xof" (REWRITE_RULE[evp_digestfinalxof_contract] xfc) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  SUBGOAL_THEN `word alg:int32 = word 0 <=> alg = 0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32] THEN
    MATCH_MP_TAC(MESON[] `x = y ==> (x = 0 <=> y = 0)`) THEN
    MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `alg <= 8` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word alg:int32 = word 8 <=> alg = 8` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `alg MOD 4294967296 = alg` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `alg <= 8` THEN ARITH_TAC;
      REFL_TAC];
    ALL_TAC] THEN
  (* The stack: its parts, its bound, and the window of the AWS-LC calls *)
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 64):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_EVP_HASH_DIGEST_WINDOW_TAC THEN
  SUBGOAL_THEN `sk + 64 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_EVP_HASH_DIGEST_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `16`; `16`; `48`; `64`]
          S2N_EVP_HASH_DIGEST_SLOT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_add stackpointer (word 16):int64)`
   ASSUME_TAC THENL
   [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `size:int32` `x2:int64` THEN
  (* The call of s2n_hash_digest_size with the byte at stackpointer + 59 *)
  ARM_STEPS_TAC ex (1--10) THEN
  SUBGOAL_THEN `read W0 s10 = word alg:int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]; ALL_TAC] THEN
  MP_TAC(SPEC `stackpointer:int64` (S2N_EVP_HASH_DIGEST_SP_NZ 59)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(8 < val(word alg:int32))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_EVP_HASH_DIGEST_VAL_ALG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  S2N_EVP_HASH_DIGEST_DS_TAC 11 THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
    `read (memory :> bytes8 (word_add stackpointer (word 59))) s11`)) THEN
  ASM_SIMP_TAC[S2N_EVP_HASH_DIGEST_VAL_ALG] THEN DISCH_TAC THEN
  MP_TAC(SPEC `alg:num` S2N_EVP_HASH_DIGEST_SIZES_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = EL alg s2n_hash_digest_sizes_gcc13_O2` THEN DISCH_TAC THEN
  (* The size against s2n's length of the digests *)
  ARM_STEPS_TAC ex (12--16) THEN
  ASM_CASES_TAC `val(word_zx(x2:int64):int32) = n` THEN
  S2N_PC_TAC[MATCH_MP S2N_EVP_HASH_DIGEST_CMP (ASSUME `n <= 64`)] THENL
   [ALL_TAC;
    S2N_ERROR_REPORT_TAC (ex,cs) 17 THEN
    ARM_STEPS_TAC ex (45--49) THEN S2N_EVP_HASH_DIGEST_END_TAC] THEN
  (* No algorithm *)
  ARM_STEPS_TAC ex (17--18) THEN ASM_CASES_TAC `alg = 0` THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] THENL
   [ARM_STEPS_TAC ex (19--22) THEN S2N_EVP_HASH_DIGEST_END_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(alg = 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= alg` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(alg = 0)`] THEN ARITH_TAC; ALL_TAC] THEN
  S2N_EVP_HASH_DIGEST_WINDOW_TAC THEN
  (* The call of EVP_MD_CTX_md, and its result NULL or not *)
  ARM_STEPS_TAC ex (19--20) THEN S2N_PLT_TAC ex 20 THEN
  S2N_CALL_TAC "md" ex
   [`ctx:int64`; `alg:num`; `bs:byte list`; `m:num`; `read SP s`;
    `read X30 s`] 25 THEN
  ARM_STEPS_TAC ex [26] THEN
  ASM_CASES_TAC `mds(alg:num):int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THENL
   [S2N_ERROR_REPORT_TAC (ex,cs) 27 THEN
    ARM_STEPS_TAC ex (55--59) THEN S2N_EVP_HASH_DIGEST_END_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (27--30) THEN ASM_CASES_TAC `alg = 8` THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THENL
   [(* The XOF: EVP_DigestFinalXOF *)
    ARM_STEPS_TAC ex (31--33) THEN S2N_PLT_TAC ex 33 THEN
    ASSUME_TAC(ISPEC `word_zx(x2:int64):int32` S2N_EVP_HASH_DIGEST_ZX64) THEN
    SUBGOAL_THEN `(mdr:num->int64->num->byte list->bool) m ctx 8 bs`
     ASSUME_TAC THENL
     [UNDISCH_TAC `(mdr:num->int64->num->byte list->bool) m ctx alg bs` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    S2N_CALL_TAC "xof" ex
     [`ctx:int64`; `out:int64`; `word_zx(word_zx(x2:int64):int32):int64`;
      `bs:byte list`; `m:num`; `read SP s`; `read X30 s`] 38 THEN
    result_tac THEN
    ARM_STEPS_TAC ex (39--40) THEN S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THENL
     [ARM_STEPS_TAC ex (41--44) THEN
      ASM_CASES_TAC `n = (HL:num->num) 8` THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `n = (HL:num->num) 8`)) THEN
        S2N_EVP_HASH_DIGEST_END_TAC;
        S2N_EVP_HASH_DIGEST_END_TAC];
      S2N_ERROR_REPORT_TAC (ex,cs) 41 THEN
      ARM_STEPS_TAC ex (69--73) THEN S2N_EVP_HASH_DIGEST_END_TAC];
    ALL_TAC] THEN
  (* The length of the digest from EVP_MD_CTX_size, against the size *)
  SUBGOAL_THEN `alg <= 7` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`alg <= 8`; `~(alg = 8)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex [31] THEN S2N_PLT_TAC ex 31 THEN
  S2N_CALL_TAC "size" ex
   [`ctx:int64`; `alg:num`; `bs:byte list`; `m:num`; `read SP s`;
    `read X30 s`] 36 THEN
  ABBREV_TAC `hl = read X0 s36` THEN
  ARM_STEPS_TAC ex (37--39) THEN
  FIRST_ASSUM(fun th -> if concl th = `val(hl:int64) = HL(alg:num)` then
    ASSUME_TAC(MATCH_MP S2N_EVP_HASH_DIGEST_HI th) else NO_TAC) THEN
  ASSUME_TAC(ISPEC `word_zx(x2:int64):int32` S2N_EVP_HASH_DIGEST_ZX64) THEN
  ASM_CASES_TAC `n < (HL:num->num) alg` THEN S2N_PC_TAC[] THENL
   [S2N_JOINED_ERROR_REPORT_TAC (ex,cs) 40 THEN
    ARM_STEPS_TAC ex (69--73) THEN S2N_EVP_HASH_DIGEST_END_TAC;
    ALL_TAC] THEN
  (* EVP_DigestFinal_ex *)
  ARM_STEPS_TAC ex (40--42) THEN S2N_EVP_HASH_DIGEST_FINAL_FACTS_TAC THEN
  ARM_STEPS_TAC ex [43] THEN S2N_PLT_TAC ex 43 THEN
  S2N_CALL_TAC "final" ex
   [`ctx:int64`; `out:int64`; `read X2 s`; `alg:num`; `bs:byte list`;
    `m:num`; `read SP s`; `read X30 s`] 48 THEN
  result_tac THEN
  ARM_STEPS_TAC ex (49--50) THEN S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THENL
   [ARM_STEPS_TAC ex (51--54) THEN S2N_EVP_HASH_DIGEST_END_TAC;
    S2N_JOINED_ERROR_REPORT_TAC (ex,cs) 51 THEN
    ARM_STEPS_TAC ex (80--84) THEN S2N_EVP_HASH_DIGEST_END_TAC]);;
