(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_hashes_new_spec.ml. The two error   *)
(* reports (NULL hp, and a pointer already at hp) do not touch the           *)
(* allocator. Otherwise the call of s2n_realloc is a call through the heap   *)
(* (utils/alloc_call.ml, with the helpers of                                 *)
(* s2n_handshake_hashes_free_proof.ml), and everything after it only writes  *)
(* outside the owned regions or inside the new block (p,496), so that the    *)
(* snapshot of the allocator taken after s2n_realloc lasts until the end.    *)
(*                                                                           *)
(* The final s2n_free is on the blob of the frame after it has been cleared  *)
(* (or, if s2n_realloc failed, left empty), so it frees nothing; but the     *)
(* theorem of s2n_free has the owned regions and the thread-local block in   *)
(* its frame, which would lose the contents of the new block and the error   *)
(* code. The proof uses instead S2N_HHNEW_FREE_ZERO, proved here from the    *)
(* code of s2n_free and its callees for an empty blob, whose frame is the    *)
(* blob and 64 bytes of stack.                                               *)
(*                                                                           *)
(* The sixteen calls of s2n_hash_new and s2n_hash_init, with their 23 exits, *)
(* are the lemma S2N_HHNEW_STATES (from the first call to the label join4    *)
(* before s2n_free), used as one big step. The hash states are carried       *)
(* frozen, as in s2n_conn_update_handshake_hashes_proof.ml: one memory fact  *)
(* of the 40 bytes of each state's fields, and its predicate as a pure fact, *)
(* moved to the new contents of AWS-LC's region after each call on another   *)
(* context. Each new context differs from the earlier ones, which have their *)
(* initial relations at the time (S2N_HHNEW_NEWCTX_TAC), and was new at the  *)
(* start (S2N_HHNEW_BACK_TAC); at the end the representation is stated for   *)
(* any state with the same 496 bytes of the block.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_hashes_new"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Zero bytes, and the fields of a blob.                                     *)
(* ------------------------------------------------------------------------- *)


let S2N_HHNEW_ZERO_SUB = prove
 (`!(a:int64) n k m s.
     read (memory :> bytes(a,n)) s = 0 /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `k:num`; `read memory s`]
                READ_BYTES_DIV) THEN
  ASM_REWRITE_TAC[DIV_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`word_add a (word k):int64`; `n - k:num`; `m:num`;
                 `read memory s`] READ_BYTES_MOD) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[MOD_0] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; MESON_TAC[]]);;

let S2N_HHNEW_ZERO_WORDS = prove
 (`(!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s = word 0)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HHNEW_ZERO_SUB) THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_HHNEW_WORD64_ZERO = prove
 (`!(a:int64) s. read (memory :> bytes64 a) s = word 0 <=>
                 read (memory :> bytes(a,8)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
           READ_BYTES_BOUND]);;

let S2N_HHNEW_WORD32_ZERO = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s = word 0 <=>
                 read (memory :> bytes(a,4)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`;
           READ_BYTES_BOUND]);;

let S2N_HHNEW_BYTES64_OF_32 = prove
 (`!(a:int64) s.
     read (memory :> bytes32 a) s = word 0 /\
     read (memory :> bytes32(word_add a (word 4))) s = word 0
     ==> read (memory :> bytes64 a) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HHNEW_WORD64_ZERO; S2N_HHNEW_WORD32_ZERO] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV)
   [ARITH_RULE `8 = 4 + 4`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN SIMP_TAC[] THEN ARITH_TAC);;

let S2N_HHNEW_SPLIT64 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s = word 0
     ==> read (memory :> bytes32 a) s = word 0 /\
         read (memory :> bytes32(word_add a (word 4))) s = word 0 /\
         read (memory :> bytes8 a) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HHNEW_WORD64_ZERO] THEN DISCH_TAC THEN
  let w32 = CONJUNCT1(CONJUNCT2 S2N_HHNEW_ZERO_WORDS)
  and w8 = CONJUNCT2(CONJUNCT2 S2N_HHNEW_ZERO_WORDS) in
  MP_TAC(SPECL [`a:int64`; `8`; `0`; `s:armstate`] w32) THEN
  MP_TAC(SPECL [`a:int64`; `8`; `4`; `s:armstate`] w32) THEN
  MP_TAC(SPECL [`a:int64`; `8`; `0`; `s:armstate`] w8) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_HHNEW_SP_POP = prove
 (`!(x:int64) k. word_add (word_sub x (word k)) (word k) = x`,
  CONV_TAC WORD_RULE);;


(* ------------------------------------------------------------------------- *)
(* s2n_free(b) for a blob with no memory (data NULL, size, allocated and     *)
(* the growable flag 0), from the code of s2n_free, s2n_blob_zero,           *)
(* s2n_free_without_wipe and s2n_blob_validate: the result is 0, and         *)
(* only the blob (rewritten with zeros) and 64 bytes of stack change.        *)
(* ------------------------------------------------------------------------- *)


let S2N_HHNEW_FREE_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_free"; "s2n_blob_zero"; "s2n_free_without_wipe";
    "s2n_blob_validate"];;


let S2N_HHNEW_FREE_ZERO = prove
 (`!b pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(b = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [b,24; word pc,libs2n_size; word(pc + data_initialized),1] /\
     nonoverlapping (b,24) (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = word 0 /\
               read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
               read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
               read (memory :> bytes8(word_add b (word 16))) s = word 0 /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(word_sub stackpointer (word 64),64)])`,
  MAP_EVERY X_GEN_TAC [`b:int64`; `pc:num`; `returnaddress:int64`;
                       `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`word_add b (word 8):int64`; `s0:armstate`]
               S2N_HHNEW_BYTES64_OF_32) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV NUM_ADD_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC S2N_HHNEW_FREE_EXEC (1--15) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HHNEW_SP_POP]) THEN
  ARM_STEPS_TAC S2N_HHNEW_FREE_EXEC (16--29) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_HHNEW_FREE_EXEC (30--44) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HHNEW_SP_POP]) THEN
  ARM_STEPS_TAC S2N_HHNEW_FREE_EXEC (45--49) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HHNEW_SP_POP]) THEN
  S2N_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Frames, stack windows, calls of functions in the image and runs (as in    *)
(* s2n_conn_update_handshake_hashes_proof.ml and                             *)
(* s2n_handshake_hashes_free_proof.ml, whose helpers these are copies        *)
(* of, with STEP_TAC a copy of S2N_RUN_TAC of common.ml that stops when      *)
(* the goal is no longer one of the simulation).                             *)
(* ------------------------------------------------------------------------- *)


let S2N_HHNEW_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HHNEW_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HHNEW_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HHNEW_CONTAINED_TAC");;

let S2N_HHNEW_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HHNEW_CONTAINED_TAC in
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

let S2N_HHNEW_SUBSUMED_TAC =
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
      | _ -> S2N_HHNEW_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HHNEW_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HHNEW_SUBSUMED_TAC;;

(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), its stack window put in the form word_sub (word_add             *)
(* stackpointer (word j)) (word sk) or word_sub stackpointer (word sk).      *)

let S2N_HHNEW_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HHNEW_STACK_NORM_CONV =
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

let S2N_HHNEW_STACK_BOUND = prove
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

(* Steps with S2N_RUN_TAC, resolving the branches that it stops at           *)

let S2N_HHNEW_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_HHNEW_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_HHNEW_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_HHNEW_PC_COND g then
          (S2N_HHNEW_PC_TAC ths THEN
           (fun g' -> if S2N_HHNEW_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;

let S2N_HHNEW_REDUCE_CONV =
  let val_word tm =
    match tm with
      Comb(Const("val",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Const("word_zx",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Comb(Const("=",_),Comb(Const("word",_),m)),Comb(Const("word",_),n))
        when is_numeral m && is_numeral n -> WORD_REDUCE_CONV tm
    | _ -> failwith "val_word" in
  DEPTH_CONV(val_word ORELSEC NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
             NUM_LE_CONV ORELSEC NUM_SUB_CONV ORELSEC NUM_MULT_CONV ORELSEC
             NUM_ADD_CONV);;

let S2N_HHNEW_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_HHNEW_REDUCE_CONV th1) in
  GENL rest th2;;

let S2N_HHNEW_WFACT_TAC n =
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
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64] THENC
                                   TRY_CONV WORD_REDUCE_CONV)) wth));;

(* S2N_SUBROUTINE_SIM_TAC with the arguments by the names of the callee's    *)
(* variables, the sums of offsets in the theorem gathered (for stack         *)
(* windows word_sub (word_add stackpointer (word k)) (word sk)), reporting   *)
(* the conditions that it cannot prove.                                      *)

let S2N_HHNEW_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_HHNEW_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_HHNEW_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_HHNEW_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_HHNEW_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                       DEPTH_CONV NUM_ADD_CONV)) THEN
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
           (W(fun (_,w) ->
              print_string "S2N_HHNEW_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_HHNEW_SIM_TAC: a precondition left")));;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_HHNEW_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* Sub-reads of a range of memory, and hash states carried frozen: the 40    *)
(* bytes of the fields of the state at st as one memory fact, and the        *)
(* state's predicate as the pure fact !s. read (memory :> bytes(st,40)) s =  *)
(* v ==> s2n_hash_state_gcc13_O2 ... s (as in                                *)
(* s2n_conn_update_handshake_hashes_proof.ml).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HHNEW_SUBREAD = prove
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

let S2N_HHNEW_SUBREADS = prove
 (`!(a:int64) n k s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s'
     ==> (k + 8 <= n
          ==> read (memory :> bytes64(word_add a (word k))) s =
              read (memory :> bytes64(word_add a (word k))) s') /\
         (k + 4 <= n
          ==> read (memory :> bytes32(word_add a (word k))) s =
              read (memory :> bytes32(word_add a (word k))) s') /\
         (k + 1 <= n
          ==> read (memory :> bytes8(word_add a (word k))) s =
              read (memory :> bytes8(word_add a (word k))) s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC S2N_HHNEW_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_HHNEW_STATE_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs
    s s'.
     read (memory :> bytes(st,40)) s = read (memory :> bytes(st,40)) s'
     ==> (s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s <=>
          s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[WORD_ADD_0]
     (SPECL [`st:int64`; `40`; mk_small_numeral k; `s:armstate`;
             `s':armstate`] S2N_HHNEW_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

let S2N_HHNEW_STATE_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' p st
    ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     evp_md_ctx_frame mdr ko m p m' /\ ~(ctx = p)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_MESON_TAC[EVP_MD_CTX_FRAME_OTHER]);;

let S2N_HHNEW_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s0.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s0
     ==> !s. read (memory :> bytes(st,40)) s =
             read (memory :> bytes(st,40)) s0
             ==> s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s`,
  MESON_TAC[S2N_HHNEW_STATE_FRAME]);;

let S2N_HHNEW_STATE_LIVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s
     ==> ~(ctx = word 0) /\ mdr m ctx 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

let s2n_hhnew_state_args tm =
  match strip_comb tm with
    (Const("s2n_hash_state_gcc13_O2",_),l) when length l = 10 -> l
  | _ -> failwith "s2n_hhnew_state_args";;

let s2n_hhnew_frozen_state tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_hhnew_state_args c); c;;

let s2n_hhnew_region st =
  mk_icomb(mk_icomb(`(:>):(armstate,int64->byte)component->
                      (int64->byte,num)component->(armstate,num)component`,
                    `memory`),
           mk_icomb(`bytes:int64#num->(int64->byte,num)component`,
                    mk_pair(st,`40`)));;

let s2n_hhnew_freeze_count = ref 0;;

(* Freeze the predicates about the current state of the states at the        *)
(* addresses sts (with the initial relations of their contexts as separate   *)
(* facts), dropping any frozen predicate there, and drop the other           *)
(* predicates about the current state.                                       *)

let S2N_HHNEW_FREEZE_TAC sts =
  W(fun (asl,w) ->
    let sv = rand w in
    let cur = filter (fun th -> can s2n_hhnew_state_args (concl th) &&
                                rand(concl th) = sv) (map snd asl) in
    let tofreeze = filter (fun th ->
      mem (el 4 (s2n_hhnew_state_args(concl th))) sts) cur in
    let one th =
      let st = el 4 (s2n_hhnew_state_args(concl th)) in
      let () = s2n_hhnew_freeze_count := !s2n_hhnew_freeze_count + 1 in
      let v = mk_var("fz"^string_of_int(!s2n_hhnew_freeze_count),`:num`) in
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
        can s2n_hhnew_frozen_state (concl th') &&
        el 4 (s2n_hhnew_state_args
               (s2n_hhnew_frozen_state(concl th'))) = st))) THEN
      ASSUME_TAC(MATCH_MP S2N_HHNEW_FROZEN th) THEN
      STRIP_ASSUME_TAC(MATCH_MP S2N_HHNEW_STATE_LIVE th) THEN
      ABBREV_TAC(mk_eq(v,list_mk_icomb "read" [s2n_hhnew_region st; sv])) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_hhnew_state_args (concl th) && rand(concl th) = sv))) THEN
    MAP_EVERY one tofreeze);;

(* The predicate of the frozen state at st at the current state              *)

let S2N_HHNEW_THAW_TAC st =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) ->
      can s2n_hhnew_frozen_state (concl th) &&
      el 4 (s2n_hhnew_state_args(s2n_hhnew_frozen_state(concl th))) = st)
      asl) in
    let lhs0 = list_mk_icomb "read" [s2n_hhnew_region st; sv] in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = lhs0) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* Move the frozen predicates through the frames evp_md_ctx_frame mdr ko m p *)
(* m' of the assumptions, for the states whose contexts are not p.           *)

let s2n_hhnew_ne neqs q p =
  try find (fun th -> dest_neg(concl th) = mk_eq(q,p)) neqs
  with Failure _ ->
    CONV_RULE(RAND_CONV SYM_CONV)
     (find (fun th -> dest_neg(concl th) = mk_eq(p,q)) neqs);;

let S2N_HHNEW_MOVE_TAC =
  let rule fr ne fz =
    let s,bod = dest_forall(concl fz) in
    let a,_ = dest_imp bod in
    GEN s (DISCH a (MATCH_MP S2N_HHNEW_STATE_MOVE
      (CONJ (MP (SPEC s fz) (ASSUME a)) (CONJ fr ne)))) in
  let rec tac g =
    let asl,_ = g in
    let ths = map snd asl in
    let frames = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false) ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let try_one fz =
      let args = s2n_hhnew_state_args(s2n_hhnew_frozen_state(concl fz)) in
      let m = el 3 args and c = el 5 args in
      tryfind (fun fr ->
        let [_;_;m0;p;m1] = snd(strip_comb(concl fr)) in
        if m0 <> m || m1 = m0 then failwith "m"
        else (fz, rule fr (s2n_hhnew_ne neqs c p) fz)) frames in
    match mapfilter (fun th -> if can s2n_hhnew_frozen_state (concl th)
                               then try_one th else failwith "x") ths with
      [] -> ALL_TAC g
    | (old,nw)::_ ->
        (FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl old)) THEN
         ASSUME_TAC nw THEN tac) g in
  tac;;

(* Addresses inside a region that does not contain 0 are not NULL            *)

let S2N_HHNEW_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The cases of a conditional assumption: rewritten by its condition (or     *)
(* the negation) if that is an assumption, otherwise split.                  *)

let S2N_HHNEW_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        W(fun (asl,w) ->
          if exists (fun (_,a) -> concl a = c || concl a = mk_neg c) asl
          then STRIP_ASSUME_TAC(REWRITE_RULE(map snd asl) th)
          else
            ASM_CASES_TAC c THEN
            FIRST_ASSUM(fun cth ->
              if concl cth = c || concl cth = mk_neg c then
                STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
              else NO_TAC))
    | _ -> NO_TAC);;

(* The frames of the calls on single contexts as frames of the eight         *)
(* contexts of the hashes ps, composed from m0 on.                           *)

let S2N_HHNEW_HHFRAME_TAC m0 ps =
  let memth p = EQT_ELIM(REWRITE_CONV[MEM; s2n_handshake_hashes_ctxs_gcc13_O2]
                  (mk_icomb(mk_icomb(`MEM:int64->int64 list->bool`,p),ps))) in
  W(fun (asl,w) ->
    let ths = map snd asl in
    let evps = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;m;p;m']) -> m <> m' | _ -> false)
      ths in
    let hhs = mapfilter (fun th ->
      let [_;_;_;p;_] = snd(strip_comb(concl th)) in
      MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_EVP (CONJ th (memth p))) evps in
    let refl = ISPECL [`mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                       m0; ps] S2N_HANDSHAKE_HASHES_FRAME_REFL in
    let ends th = let l = snd(strip_comb(concl th)) in (el 2 l, el 4 l) in
    let rec close acc =
      let news = List.concat (map (fun a -> mapfilter (fun b ->
        let (x,y) = ends a and (y',z) = ends b in
        if y = y' && x = m0 &&
           not(exists (fun c -> ends c = (x,z)) acc)
        then MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_TRANS (CONJ a b)
        else failwith "close") acc) acc) in
      if news = [] then acc else close (acc @ news) in
    MAP_EVERY ASSUME_TAC (close (refl::hhs)));;

(* S2N_RUN_TAC of common.ml, stopping (rather than failing) when the goal is *)
(* no longer an eventually goal (after the handler of the last step).        *)

let S2N_HHNEW_STEP_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),Var(sn,_))
        when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_HHNEW_STEP_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_HHNEW_STEP_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_HHNEW_STEP_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      match (try Some(state_number w + 1) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_HHNEW_STEP_TAC: unknown TLS variable")
              | None -> failwith "S2N_HHNEW_STEP_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* The theorems of s2n_hash_new and s2n_hash_init for the stack pointer      *)
(* stackpointer + 160 of the calls, s2n_hash_init for the algorithm a.       *)

let S2N_HHNEW_HN_TH =
  S2N_HHNEW_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_HHNEW_STACK_NORM_CONV)
     (S2N_HHNEW_REBASE 160 S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_HHNEW_HI_TH a =
  S2N_HHNEW_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_HHNEW_STACK_NORM_CONV)
     (S2N_HHNEW_REBASE 160
       (S2N_HHNEW_SPEC_RULE ["alg", mk_comb(`word:num->int32`,
                                            mk_small_numeral a)]
         S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)));;

let S2N_HHNEW_HI_THS = map (fun a -> a,S2N_HHNEW_HI_TH a) (0--7);;

(* The initial relations at the contents m' after a call on the context r    *)
(* that is new at m (no relation held there): the contexts q with mdr m q 0  *)
(* [] are not r, and keep their initial relations at m'; the old facts are   *)
(* dropped.                                                                  *)

let S2N_HHNEW_NE = prove
 (`!(mdr:num->int64->num->byte list->bool) m q r.
     mdr m q 0 [] /\ (!a bs. ~mdr m r a bs) ==> ~(q = r)`,
  MESON_TAC[]);;

let S2N_HHNEW_NEWCTX_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_rel0 th =
      match strip_comb(concl th) with
        (Var("mdr",_),[_;_;a;bs]) -> a = `0` && bs = `[]:byte list`
      | _ -> false in
    let is_new th =
      match concl th with
        Comb(Const("!",_),Abs(a,Comb(Const("!",_),Abs(bs,Comb(Const("~",_),
          r))))) -> (match strip_comb r with
                       (Var("mdr",_),[_;_;a';bs']) -> a' = a && bs' = bs
                     | _ -> false)
      | _ -> false in
    let news = filter is_new ths in
    let rels = filter is_rel0 ths in
    let neqs = List.concat (map (fun nth ->
      let t = dest_neg(snd(dest_forall(snd(dest_forall(concl nth))))) in
      let _,l = strip_comb t in
      let m = el 0 l and r = el 1 l in
      mapfilter (fun rth ->
        let _,l = strip_comb(concl rth) in
        if el 0 l = m && el 1 l <> r then
          MATCH_MP S2N_HHNEW_NE (CONJ rth nth)
        else failwith "neq") rels) news) in
    let neqs' = filter (fun th ->
      not(exists (fun t -> concl t = concl th) ths)) neqs in
    MAP_EVERY ASSUME_TAC neqs');;

(* The initial relations moved through the frames of the assumptions         *)
(* (EVP_MD_CTX_FRAME_OTHER), the old ones dropped.                           *)

let S2N_HHNEW_RELS_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_frame th =
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;m;_;m']) -> m <> m'
      | _ -> false
    and is_rel0 th =
      match strip_comb(concl th) with
        (Var("mdr",_),[_;_;a;bs]) -> a = `0` && bs = `[]:byte list`
      | _ -> false in
    let frames = filter is_frame ths and rels = filter is_rel0 ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let one fr r =
      let [_;_;m;p;m'] = snd(strip_comb(concl fr)) in
      let [mm;q;_;_] = snd(strip_comb(concl r)) in
      if mm <> m then failwith "one" else
      (r,MATCH_MP EVP_MD_CTX_FRAME_OTHER
           (CONJ fr (CONJ (s2n_hhnew_ne neqs q p) r))) in
    let moved = List.concat
      (map (fun fr -> mapfilter (fun r -> one fr r) rels) frames) in
    let olds = map fst moved and news = map snd moved in
    let news' = filter (fun th ->
      not(exists (fun t -> concl t = concl th) ths)) news in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      exists (fun ot -> concl ot = concl th) olds))) THEN
    MAP_EVERY ASSUME_TAC news');;

(* A call of s2n_hash_new on the state at the address in X0, then the case   *)
(* of a NULL context; for a new context, the relations moved, the frozen     *)
(* states moved and the new state frozen.                                    *)

let S2N_HHNEW_HN_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  W(fun (asl,w) ->
    let sv = rand w in
    let st = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = list_mk_icomb "read" [`X0`; sv]) asl))) in
    S2N_HHNEW_SIM_TAC (lth, ex, S2N_HHNEW_HN_TH)
     ["st", st; "mds", `mds:num->int64`;
      "m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "nwf", `nwf:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k THEN
    S2N_HHNEW_COND_TAC THEN
    (fun (asl,w as g) ->
       if exists (fun (_,th) -> can s2n_hhnew_state_args (concl th)) asl
       then (S2N_HHNEW_NEWCTX_TAC THEN S2N_HHNEW_RELS_TAC THEN
             S2N_HHNEW_MOVE_TAC THEN S2N_HHNEW_FREEZE_TAC [st]) g
       else ALL_TAC g));;

(* A call of s2n_hash_init on the state at the address in X0 with the        *)
(* algorithm in W1: its predicate thawed (the implementation and context     *)
(* kept as facts), the cases of the result, and for success the frozen       *)
(* states moved and the state frozen again.                                  *)

let S2N_HHNEW_HI_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  W(fun (asl,w) ->
    let sv = rand w in
    let st = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = list_mk_icomb "read" [`X0`; sv]) asl))) in
    let x1 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = list_mk_icomb "read" [`X1`; sv]) asl))) in
    let a = dest_small_numeral(rand x1) in
    let fz = snd(find (fun (_,th) ->
      can s2n_hhnew_frozen_state (concl th) &&
      el 4 (s2n_hhnew_state_args(s2n_hhnew_frozen_state(concl th))) = st)
      asl) in
    let ctxa = el 5 (s2n_hhnew_state_args(s2n_hhnew_frozen_state(concl fz))) in
    let keep_tac =
      FIRST_ASSUM(fun th ->
        if can s2n_hhnew_state_args (concl th) &&
           el 4 (s2n_hhnew_state_args(concl th)) = st &&
           rand(concl th) = sv
        then let c = CONJUNCTS(REWRITE_RULE[s2n_hash_state_gcc13_O2] th) in
             let news = filter (fun t -> not(exists (fun (_,a) ->
                          concl a = concl t) asl))
                          [el 0 c; S2N_HHNEW_ADDR_RULE (el 4 c)] in
             MAP_EVERY ASSUME_TAC news THEN
             STRIP_ASSUME_TAC(MATCH_MP S2N_HHNEW_STATE_LIVE th)
        else NO_TAC) in
    S2N_HHNEW_THAW_TAC st THEN keep_tac THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_hhnew_state_args (concl th) && rand(concl th) = sv))) THEN
    S2N_HHNEW_WFACT_TAC 1 THEN
    S2N_HHNEW_SIM_TAC (lth, ex, assoc a S2N_HHNEW_HI_THS)
     ["st", st; "ctx", ctxa; "mds", `mds:num->int64`;
      "m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "dif", `dif:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k THEN
    REPEAT S2N_HHNEW_COND_TAC THEN
    (fun (asl,w as g) ->
       if exists (fun (_,th) -> can s2n_hhnew_state_args (concl th)) asl
       then (S2N_HHNEW_MOVE_TAC THEN S2N_HHNEW_FREEZE_TAC [st]) g
       else ALL_TAC g));;

let S2N_HHNEW_NEW_BACK = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m1 p m2 q.
     evp_md_ctx_frame mdr ko m1 p m2 /\ ~(q = p) /\
     (!a bs. ~mdr m2 q a bs)
     ==> (!a bs. ~mdr m1 q a bs)`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

(* The contexts new at the start: !a bs. ~mdr m q a bs moved back through    *)
(* the frames of the calls on other contexts.                                *)

let S2N_HHNEW_BACK_TAC =
  let is_new tm =
    match tm with
      Comb(Const("!",_),Abs(a,Comb(Const("!",_),Abs(bs,Comb(Const("~",_),
        r))))) -> (match strip_comb r with
                     (Var("mdr",_),[_;_;a';bs']) -> a' = a && bs' = bs
                   | _ -> false)
    | _ -> false in
  let new_args th =
    let t = dest_neg(snd(dest_forall(snd(dest_forall(concl th))))) in
    let _,l = strip_comb t in el 0 l,el 1 l in
  let rec tac g =
    let asl,_ = g in
    let ths = map snd asl in
    let frames = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;m1;_;m2]) -> m1 <> m2
      | _ -> false) ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let news = filter (fun th -> is_new(concl th)) ths in
    let cands = List.concat (map (fun nth ->
      let m2,q = new_args nth in
      mapfilter (fun fr ->
        let [_;_;m1;p;m2'] = snd(strip_comb(concl fr)) in
        if m2' <> m2 then failwith "m2" else
        let th = MATCH_MP S2N_HHNEW_NEW_BACK
                   (CONJ fr (CONJ (s2n_hhnew_ne neqs q p) nth)) in
        if exists (fun t -> aconv (concl t) (concl th)) ths
        then failwith "old" else th) frames) news) in
    match cands with
      [] -> ALL_TAC g
    | th::_ -> (ASSUME_TAC th THEN tac) g in
  tac;;

let S2N_HHNEW_LE7 = ARITH_RULE
 `i <= 7 <=> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/
             i = 7`;;

(* The success case at the end: the eight contexts by the addresses of their *)
(* states, the representation for any state with the bytes of the block,     *)
(* the contexts new at m, and the frames composed from m.                    *)

let S2N_HHNEW_SUCC_TAC =
  W(fun (asl,w) ->
    let sv = rand(lhand(lhand(snd(strip_exists(lhand w))))) in
    let fzs = filter (fun th -> can s2n_hhnew_frozen_state (concl th))
                     (map snd asl) in
    let ctx_at k =
      let st = if k = 0 then `p:int64`
               else mk_comb(mk_comb(`word_add:int64->int64->int64`,`p:int64`),
                            mk_comb(`word:num->int64`,mk_small_numeral k)) in
      let th = find (fun th ->
        el 4 (s2n_hhnew_state_args(s2n_hhnew_frozen_state(concl th))) = st)
        fzs in
      el 5 (s2n_hhnew_state_args(s2n_hhnew_frozen_state(concl th))) in
    let offs = [440; 0; 56; 112; 168; 224; 280; 336] in
    let cs = map ctx_at offs in
    let mfin = el 3 (s2n_hhnew_state_args(s2n_hhnew_frozen_state
                                            (concl(hd fzs)))) in
    let iv = `i:num` in
    let ctxf = mk_abs(iv,
      itlist (fun (j,c) e ->
        mk_cond(mk_eq(iv,mk_small_numeral j),c,e))
       (zip (0--6) (butlast cs)) (last cs)) in
    let pvt = list_mk_icomb "read"
      [`memory :> bytes(p:int64,496)`; sv] in
    let sp = mk_var("s'",`:armstate`) in
    let bytes_eq = mk_eq(list_mk_icomb "read"
      [`memory :> bytes(p:int64,496)`; sp],pvt) in
    let sub_tac k =
      MP_TAC(SPECL [`p:int64`; `496`; mk_small_numeral k;
                    mk_small_numeral(if k = 392 then 48 else 40); sp; sv]
                   S2N_HHNEW_SUBREAD) THEN
      ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
      REWRITE_TAC[] THEN DISCH_TAC in
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [ctxf; mfin; pvt] THEN
    REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
    S2N_HHNEW_HHFRAME_TAC `m:num` (mk_list(cs,`:int64`)) THEN
    S2N_HHNEW_BACK_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC sp THEN DISCH_TAC THEN
      MAP_EVERY sub_tac (392::offs) THEN
      REPEAT(FIRST_X_ASSUM(fun th ->
        if can s2n_hhnew_frozen_state (concl th)
        then MP_TAC(SPEC sp th) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
        else NO_TAC)) THEN
      ASM_REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
                      s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
                      WORD_ADD_0] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      FIRST_ASSUM(fun th -> ACCEPT_TAC th ORELSE
        ACCEPT_TAC(ONCE_REWRITE_RULE[EQ_SYM_EQ] th));
      REWRITE_TAC[S2N_HHNEW_LE7] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HHNEW_STATES_STMT =
 `!hp p x21v mds m pc stackpointer tga nwf dif sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word sk),sk + 240))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; p,496; hp,8] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (p,496))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl; hp,8] /\
     ALL (nonoverlapping (hp,8))
         [word pc,libs2n_size; tlsb,libs2n_tls_size; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x685f4) /\
               read SP s = word_add stackpointer (word 160) /\
               read X19 s = hp /\ read X21 s = p /\
               read (memory :> bytes64 hp) s = p /\
               read (memory :> bytes64(word_add stackpointer (word 192))) s =
               x21v /\
               read (memory :> bytes(p,496)) s = 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = word(pc + s2n_handshake_hashes_new_join4) /\
               read X21 s = x21v /\
               ((read X19 s = word 0 /\
                 ?ctx m' pv.
                   read (memory :> bytes(p,496)) s = pv /\
                   read (memory :> bytes(ka,kl)) s = m' /\
                   (!s'. read (memory :> bytes(p,496)) s' = pv
                     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' p ctx
                           (\a. []) 0 T s' /\
                         read (memory :> bytes(word_add p
                           (word s2n_handshake_hashes__transcript_hash_digest),
                           48)) s' = 0) /\
                   (!i a bs. i <= 7 ==> ~mdr m (ctx i) a bs) /\
                   s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                     (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m') \/
                (read X19 s = word 0xffffffff /\
                 (read (memory :> bytes32
                         (word_add tlsb (word tls_s2n_errno))) s =
                  word S2N_ERR_NULL \/
                  read (memory :> bytes32
                         (word_add tlsb (word tls_s2n_errno))) s =
                  word S2N_ERR_HASH_INVALID_ALGORITHM \/
                  read (memory :> bytes32
                         (word_add tlsb (word tls_s2n_errno))) s =
                  word S2N_ERR_HASH_INIT_FAILED))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X21; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),
                                      sk + 160);
                      memory :> bytes(p,496);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HHNEW_END_TAC k =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_HHNEW_FRAME_TAC THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         S2N_HHNEW_SUCC_TAC];;

let S2N_HHNEW_STATES = prove
 (S2N_HHNEW_STATES_STMT,
  let ex = S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_EXEC in
  let run = S2N_HHNEW_STEP_TAC (ex,
    [layout "s2n_hash_new", S2N_HHNEW_HN_TAC ex;
     layout "s2n_hash_init", S2N_HHNEW_HI_TAC ex;
     layout "s2n_handshake_hashes_new_join4", S2N_HHNEW_END_TAC]) in
  MAP_EVERY X_GEN_TAC
   [`hp:int64`; `p:int64`; `x21v:int64`; `mds:num->int64`; `m:num`;
    `pc:num`; `stackpointer:int64`; `tga:int64`; `nwf:int64`; `dif:int64`;
    `sk:num`; `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`p:int64`; `496`; mk_small_numeral k] S2N_HHNEW_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC])
   [0; 56; 112; 168; 224; 280; 336; 440] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `240`; `word pc:int64`;
                `libs2n_size:num`] S2N_HHNEW_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  MP_TAC(SPECL [`p:int64`; `496`; `392`; `48`; `s0:armstate`]
               S2N_HHNEW_ZERO_SUB) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `read (memory :> bytes(p:int64,496)) s0 = 0`)) THEN
  S2N_HHNEW_RUN_TAC run []);;

let S2N_HHNEW_FRAME_SPLIT_CONV =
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

let S2N_HHNEW_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_HHNEW_FRAME_SPLIT_CONV tm in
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

let S2N_HHNEW_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_HHNEW_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_HHNEW_SNAPSHOT_TAC sv =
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

let S2N_HHNEW_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* ------------------------------------------------------------------------- *)
(* Keeping the snapshot of the allocator across the frees of the states,     *)
(* which write ranges inside the live block of the hashes (not a block that  *)
(* the snapshot records): ALLOC_SNAPSHOT_FRAME_TAC and                       *)
(* ALLOC_SNAPSHOT_UPDATE_TAC of utils/alloc_call.ml, with a write to a range *)
(* inside a live block (b,n), MEM (b,n) (live h) being an assumption, taken  *)
(* as a write to the whole block.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HHNEW_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg))
  and assigns c =
    mk_icomb(`ASSIGNS:(armstate,num)component->armstate->armstate->bool`,
             c) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let th1 = INSTANTIATE (term_match [] pat snap) th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let hh = rand(rator(rator(rator snap))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let lv = rand(rator(rator(concl model_th))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let live_blocks = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("MEM",_),bn),Comb(lv',h')) when lv' = lv && h' = hh ->
          bn
      | _ -> failwith "live") asl in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let block_tac rg =
      FIRST (map (fun bn ->
        MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
        EXISTS_TAC (assigns(bytes_comp bn)) THEN
        REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
          MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
          REWRITE_TAC[GSYM contained] THEN ALLOC_CONTAINED_TAC;
          MATCH_MP_TAC mem_th THEN DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN
          NO_TAC]) live_blocks) in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               ((if c = bytes_comp rg
                 then MATCH_MP_TAC mem_th THEN mem_side_tac
                 else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                      EXISTS_TAC (assigns(bytes_comp rg)) THEN
                      REWRITE_TAC[ETA_AX] THEN
                      CONJ_TAC THENL
                       [SUBSUMED_ASSIGNS_TAC;
                        MATCH_MP_TAC mem_th THEN mem_side_tac]) ORELSE
                block_tac rg) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_HHNEW_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_HHNEW_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_HHNEW_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_HHNEW_SUB_TAC (execth,subth) =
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
    S2N_HHNEW_IDEMPOT_TAC THEN
    S2N_HHNEW_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_HHNEW_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_HHNEW_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_HHNEW_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;




(* The frame at the end: the frame of the steps since the snapshot subsumed  *)
(* by the frame of the statement, with the stack ranges contained in its     *)
(* stack region (S2N_HHNEW_CONTAINED_TAC) and the ranges in owned regions.   *)

let S2N_HHNEW_ALLOC_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_HHNEW_CONTAINED_TAC) in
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

let S2N_HHNEW_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_HHNEW_ALLOC_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HHNEW_ALLOC_FINAL_TAC sv =
  S2N_HHNEW_IDEMPOT_TAC THEN
  S2N_HHNEW_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = S2N_HHNEW_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_HHNEW_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_HHNEW_READ_BYTES_0 = prove
 (`!(a:int64) s. read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

(* s2n_realloc for the empty blob in the frame and the size 496              *)

let S2N_HHNEW_REALLOC_TH =
  S2N_HHNEW_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_HHNEW_STACK_NORM_CONV)
     (REWRITE_RULE[BIT_WORD_0; S2N_HHNEW_READ_BYTES_0]
       (S2N_HHNEW_SPEC_RULE
         ["n", `word 496:int32`; "data", `word 0:int64`;
          "size", `word 0:int32`; "allocated", `word 0:int32`;
          "g", `word 0:byte`; "v", `0`;
          "b", `word_add stackpointer (word 216):int64`;
          "stackpointer", `word_add stackpointer (word 160):int64`]
         S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)));;

(* The 32-bit and 8-bit fields of the 64-bit zero words of the current       *)
(* state                                                                     *)

let S2N_HHNEW_SPLIT_TAC =
  let addrs = [`word_add stackpointer (word 224):int64`;
               `word_add stackpointer (word 232):int64`] in
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes64",_),a))),s)),z)
          when s = sv && z = `word 0:int64` && mem a addrs ->
          S2N_HHNEW_ADDR_RULE(MATCH_MP S2N_HHNEW_SPLIT64 th)
      | _ -> failwith "split") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

let S2N_HHNEW_REALLOC_TAC ex k =
  S2N_HHNEW_WFACT_TAC 1 THEN S2N_HHNEW_SPLIT_TAC THEN
  S2N_HHNEW_SUB_TAC (ex,S2N_HHNEW_REALLOC_TH)
   [`h:H`; `cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`;
    `read X30 s`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k THEN
  RULE_ASSUM_TAC S2N_HHNEW_ADDR_RULE;;

(* s2n_free of the empty blob in the frame (S2N_HHNEW_FREE_ZERO)             *)

let S2N_HHNEW_FREE_TAC ex k =
  S2N_HHNEW_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
                     S2N_HHNEW_FREE_ZERO)
   ["b", `word_add stackpointer (word 216):int64`; "pc", `pc:num`;
    "returnaddress", `read X30 s`; "stackpointer", `read SP s`] k;;

(* s2n_blob_zero for the blob of the new block (p, 496)                      *)

let S2N_HHNEW_BZ_TH =
  REWRITE_RULE[]
   (CONV_RULE S2N_HHNEW_REDUCE_CONV
     (REWRITE_RULE[ARITH_RULE `MAX 496 496 = 496`]
       (S2N_HHNEW_SPEC_RULE
         ["size", `word 496:int32`; "allocated", `word 496:int32`]
         S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)));;

let S2N_HHNEW_BZ_TAC ex k =
  S2N_HHNEW_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_HHNEW_BZ_TH)
   ["b", `word_add stackpointer (word 216):int64`; "data", `p:int64`;
    "pc", `pc:num`; "returnaddress", `read X30 s`;
    "stackpointer", `read SP s`; "tga", `tga:int64`; "msf", `msf:int64`;
    "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
    "ev", `ev:num`] k;;

(* The states lemma as a big step at its first instruction                   *)

let S2N_HHNEW_STATES_TAC ex k =
  let lth = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (SPECL [`hp:int64`; `p:int64`; `x21_init:int64`; `mds:num->int64`;
           `m:num`; `pc:num`; `stackpointer:int64`; `tga:int64`;
           `nwf:int64`; `dif:int64`; `sk:num`; `ka:int64`; `kl:num`;
           `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
           `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] S2N_HHNEW_STATES) in
  MP_TAC lth THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex ("s"^string_of_int k);;

(* The end of the path through the states lemma that succeeded: the          *)
(* representation at the final state from the bytes of the block, and the    *)
(* contexts and the contents of AWS-LC's region of the lemma as witnesses.   *)

let S2N_HHNEW_SUCC_END_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let rth = find (fun th ->
      match concl th with
        Comb(Const("!",_),Abs(s,Comb(Comb(Const("==>",_),a),_))) ->
          (match a with
             Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),_)),_) ->
               c = `memory :> bytes(p:int64,496)`
           | _ -> false)
      | _ -> false) ths in
    let pv = rand(lhand(snd(dest_imp(snd(dest_forall(concl rth))))))
    in ignore pv;
    let pvv = rand(lhand(snd(dest_forall(concl rth)))) in
    let bth = find (fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),s)),v) ->
          c = `memory :> bytes(p:int64,496)` && v = pvv && is_var s
      | _ -> false) ths in
    let sv = rand(lhand(concl bth)) in
    let fth = find (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;_;_;_]) -> true
      | _ -> false) ths in
    let [_;_;_;cl;mm] = snd(strip_comb(concl fth)) in
    let cv = rand cl in
    STRIP_ASSUME_TAC(MP (SPEC sv rth) bth) THEN
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [cv; mm] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The paths of the function. S2N_HHNEW_RUN steps with the error reports,    *)
(* s2n_realloc, s2n_free (of the empty blob) and the handlers extra.         *)
(* ------------------------------------------------------------------------- *)

let S2N_HHNEW_RUN extra =
  let ex = S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_EXEC in
  S2N_HHNEW_RUN_TAC (S2N_HHNEW_STEP_TAC (ex,
     [layout "s2n_calculate_stacktrace",
      (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k);
      layout "s2n_realloc", S2N_HHNEW_REALLOC_TAC ex;
      layout "s2n_free",
      (fun k -> S2N_HHNEW_SPLIT_TAC THEN S2N_HHNEW_FREE_TAC ex k)] @
     extra))
   [VAL_EQ_0];;

(* The start of a path: the stack region in parts, the preserved registers,  *)
(* the initial snapshot of the allocator; for the paths through s2n_realloc, *)
(* that no live block is at 0 and that the blob is not at 0; for the path    *)
(* with a new block, what the model says about it.                           *)

let S2N_HHNEW_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 240):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 240 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HHNEW_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_HHNEW_SNAPSHOT_TAC `s0:armstate`;;

let S2N_HHNEW_REALLOC_PREP_TAC =
  S2N_HHNEW_PREP_TAC THEN
  SUBGOAL_THEN `FILTER (\(q,m). ~(q = word 0))
                  ((live:H->(int64#num)list) h) = live h` ASSUME_TAC THENL
   [MATCH_MP_TAC FILTER_ALL THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `240`; `216`] S2N_HHNEW_NONZERO) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [NONOVERLAPPING_TAC; ARITH_TAC];
                  DISCH_TAC];;

let S2N_HHNEW_BLOCK_PREP_TAC =
  S2N_HHNEW_REALLOC_PREP_TAC THEN
  ALLOC_RESULT_TAC `(alloc:H->num->int64#H) h 496 = (p:int64,h1:H)` THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `p:int64 = word 0`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(p:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (p:int64,496) ((live:H->(int64#num)list) h1)`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC `EX (contained (p:int64,496)) regions`;;

(* The end of a path: the snapshot of the allocator kept, the frame, and the *)
(* postcondition.                                                            *)

let S2N_HHNEW_FINAL_TAC =
  W(fun (asl,w) -> S2N_HHNEW_ALLOC_FINAL_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

let S2N_HHNEW_MAIN_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`hp:int64`; `v0:int64`; `h:H`; `cont:int64#num->num`; `p:int64`;
    `h1:H`; `mds:num->int64`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 240 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `nwf:int64`;
    `dif:int64`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC mc THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* ------------------------------------------------------------------------- *)
(* The proof. With WORD_FORALL_OFFSET_TAC the stack pointer at the entry is  *)
(* stackpointer + 240, and the callees are called with stackpointer + 160.   *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_EXEC in
  S2N_HHNEW_MAIN_SETUP_TAC THEN
  (* A NULL pointer to the hashes: the error report *)
  ASM_CASES_TAC `hp:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    S2N_HHNEW_PREP_TAC THEN S2N_HHNEW_RUN [] THEN S2N_HHNEW_FINAL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(hp:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(hp:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(hp:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* Hashes already at hp: the error report *)
  ASM_CASES_TAC `v0:int64 = word 0` THENL
   [ALL_TAC;
    REWRITE_TAC[ASSUME `~(v0:int64 = word 0)`] THEN
    S2N_HHNEW_PREP_TAC THEN S2N_HHNEW_RUN [] THEN S2N_HHNEW_FINAL_TAC] THEN
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [(* The allocation fails *)
    REWRITE_TAC[ASSUME `v0:int64 = word 0`; ASSUME `p:int64 = word 0`] THEN
    S2N_HHNEW_REALLOC_PREP_TAC THEN S2N_HHNEW_RUN [] THEN
    S2N_HHNEW_FINAL_TAC;
    (* The new block, its states and the free of the empty blob *)
    REWRITE_TAC[ASSUME `v0:int64 = word 0`; ASSUME `~(p:int64 = word 0)`] THEN
    S2N_HHNEW_BLOCK_PREP_TAC THEN
    S2N_HHNEW_RUN
     [layout "s2n_blob_zero", S2N_HHNEW_BZ_TAC ex;
      0x685f4, S2N_HHNEW_STATES_TAC ex] THEN
    S2N_HHNEW_FINAL_TAC THEN TRY S2N_HHNEW_SUCC_END_TAC]);;
