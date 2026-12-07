(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_write_cert_verify_signature_spec.ml.    *)
(* Before the simulation the facts of the statement are reduced (the room in *)
(* the stuffer, the digest sizes as HL, HL ha <= 64). At the initial state   *)
(* the writable data of the library becomes one fact about its bytes dv,     *)
(* from which the callees' preconditions about its slots are discharged, and *)
(* the handshake hashes a fact for any state with the same 496 bytes at hs   *)
(* and any contents of AWS-LC's region that keeps the relations of their     *)
(* contexts (s2n_wcv_keep). s2n_pkey_init_hash is used through a corollary   *)
(* with one frame for all the signature algorithms. The content              *)
(* (s2n_tls13_generate_unsigned_cert_verify_content), the signing            *)
(* (s2n_async_pkey_sign) and s2n_stuffer_free go through the heap with the   *)
(* tactics of utils/alloc_call.ml (copies of the helpers of                  *)
(* s2n_tls13_generate_unsigned_cert_verify_content_proof.ml); the other      *)
(* callees are calls of functions of the image. At the end the frames of     *)
(* AWS-LC's region compose to an evp_sign_frame at NULL and the workspace's  *)
(* context. The twelve paths: the data of the stuffer is NULL; s2n_hash_new, *)
(* s2n_hash_init (two ways), s2n_pkey_init_hash, the content (two ways),     *)
(* s2n_hash_update (three ways) or the signing fails; or the signature is    *)
(* written.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_write_cert_verify_signature_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_write_cert_verify_signature"];;

(* ------------------------------------------------------------------------- *)
(* Memory that two states agree on: a range inside a range, the words of     *)
(* memory as numbers of bytes, a range of the writable data of the library.  *)
(* ------------------------------------------------------------------------- *)

let S2N_WCV_SUBBYTES = prove
 (`!(a:int64) n k l (s:armstate) s'.
     k + l <= n /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(word_add a (word k),l)) s' =
         read (memory :> bytes(word_add a (word k),l)) s`,
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_WCV_READ_WORDS = prove
 (`!(x:int64) s.
     read (memory :> bytes64 x) s = word(read (memory :> bytes(x,8)) s) /\
     read (memory :> bytes32 x) s = word(read (memory :> bytes(x,4)) s) /\
     read (memory :> bytes16 x) s = word(read (memory :> bytes(x,2)) s) /\
     read (memory :> bytes8 x) s = word(read (memory :> bytes(x,1)) s)`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read]);;

let S2N_WCV_DATA_BYTES = prove
 (`!pc n l (s:armstate) s'.
     1016080 <= n /\ n + l <= 1016080 + 205832 /\
     read (memory :> bytes(word(pc + 1016080),205832)) s' =
     read (memory :> bytes(word(pc + 1016080),205832)) s
     ==> read (memory :> bytes(word(pc + n),l)) s' =
         read (memory :> bytes(word(pc + n),l)) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word(pc + n):int64 =
                word_add (word(pc + 1016080)) (word(n - 1016080))`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_WCV_SUBBYTES THEN EXISTS_TAC `205832` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes in another state and another contents of AWS-LC's    *)
(* region: the same 496 bytes at hs, and the relations of the eight          *)
(* contexts kept (s2n_wcv_keep).                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_keep = new_definition
 `s2n_wcv_keep (mdr:num->int64->num->byte list->bool) (l:int64 list)
     (m:num) (m':num) <=>
    !q a bs. MEM q l /\ mdr m q a bs ==> mdr m' q a bs`;;

let S2N_WCV_HS_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' st c a r bs
    (s:armstate) s'.
     s2n_hash_state_gcc13_O2 pc mds mdr m st c a r bs s /\
     read (memory :> bytes(st,56)) s' = read (memory :> bytes(st,56)) s /\
     (!x y. mdr m c x y ==> mdr m' c x y)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st c a r bs s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  ONCE_REWRITE_TAC[S2N_WCV_READ_WORDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 56
          ==> read (memory :> bytes(word_add st (word k),l)) s' =
              read (memory :> bytes(word_add st (word k),l)) s`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_WCV_SUBBYTES THEN
    EXISTS_TAC `56` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(st,8)) s' = read (memory :> bytes(st,8)) s`
   ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL WORD_ADD_0))] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) then
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (MP (SPECL [`8`; `4`] th) (ARITH_RULE `8 + 4 <= 56`))) THEN
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (MP (SPECL [`12`; `1`] th) (ARITH_RULE `12 + 1 <= 56`))) THEN
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (MP (SPECL [`16`; `8`] th) (ARITH_RULE `16 + 8 <= 56`))) THEN
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (MP (SPECL [`32`; `8`] th) (ARITH_RULE `32 + 8 <= 56`)))
    else NO_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;

let S2N_WCV_HH_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' hs ctx bss wa wr
    (s:armstate) s'.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
     read (memory :> bytes(hs,496)) s' = read (memory :> bytes(hs,496)) s /\
     s2n_wcv_keep mdr (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m m'
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx bss wa wr s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2; s2n_wcv_keep;
              s2n_handshake_hashes_ctxs_gcc13_O2; MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!k. k + 56 <= 496
        ==> read (memory :> bytes(word_add hs (word k),56)) s' =
            read (memory :> bytes(word_add hs (word k),56)) s`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_WCV_SUBBYTES THEN
    EXISTS_TAC `496` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_WCV_HS_FRAME THEN
  EXISTS_TAC `m:num` THEN EXISTS_TAC `s:armstate` THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN CONV_TAC NUM_REDUCE_CONV;
     REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[]]));;

let S2N_WCV_KEEP_REFL = prove
 (`!(mdr:num->int64->num->byte list->bool) l m. s2n_wcv_keep mdr l m m`,
  REWRITE_TAC[s2n_wcv_keep] THEN MESON_TAC[]);;

let S2N_WCV_KEEP_EVP = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) l m m1 m2 p.
     s2n_wcv_keep mdr l m m1 /\ evp_md_ctx_frame mdr ko m1 p m2 /\
     ~MEM p l
     ==> s2n_wcv_keep mdr l m m2`,
  REWRITE_TAC[s2n_wcv_keep; evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_WCV_KEEP_SIGN = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) l m m1 m2 p q.
     s2n_wcv_keep mdr l m m1 /\ evp_sign_frame pkv scv mdr ko m1 p q m2 /\
     ~MEM (word 0) l /\ ~MEM q l
     ==> s2n_wcv_keep mdr l m m2`,
  REWRITE_TAC[s2n_wcv_keep; evp_sign_frame] THEN MESON_TAC[]);;

(* The contexts of the handshake hashes are not NULL and have the initial    *)
(* relation; a new context is none of them                                   *)

let S2N_WCV_HH_CTXS = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> ALL (\q. mdr m q 0 []) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) /\
         ~MEM (word 0) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2; s2n_hash_state_gcc13_O2;
              s2n_handshake_hashes_ctxs_gcc13_O2; ALL; MEM] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_WCV_FRESH_NOTMEM = prove
 (`!(mdr:num->int64->num->byte list->bool) m r l.
     (!a bs. ~mdr m r a bs) /\ ALL (\q. mdr m q 0 []) l
     ==> ~MEM r l`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The composed frame of the signing group at NULL and the workspace's       *)
(* context, back along the frames of the calls.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_WCV_SF_EVP = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 c0 p.
     evp_sign_frame pkv scv mdr ko m (word 0) c0 m1 /\
     evp_md_ctx_frame mdr (\m. pkv m,scv m,ko m) m1 p m2 /\
     (p = word 0 \/ !a bs. ~mdr m p a bs)
     ==> evp_sign_frame pkv scv mdr ko m (word 0) c0 m2`,
  REWRITE_TAC[evp_sign_frame; evp_md_ctx_frame; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  MESON_TAC[]);;

let S2N_WCV_SF_HFRAME = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 c0.
     evp_sign_frame pkv scv mdr ko m (word 0) c0 m1 /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr (\m. pkv m,scv m,ko m) m1
       [word 0; c0] m2
     ==> evp_sign_frame pkv scv mdr ko m (word 0) c0 m2`,
  REWRITE_TAC[evp_sign_frame; s2n_handshake_hashes_frame_gcc13_O2; MEM;
              PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  MESON_TAC[]);;

let S2N_WCV_SF_SIGN = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 c0 q.
     evp_sign_frame pkv scv mdr ko m (word 0) c0 m1 /\
     evp_sign_frame pkv scv mdr ko m1 (word 0) q m2 /\
     (q = word 0 \/ !a bs. ~mdr m q a bs)
     ==> evp_sign_frame pkv scv mdr ko m (word 0) c0 m2`,
  REWRITE_TAC[evp_sign_frame] THEN MESON_TAC[]);;

let S2N_WCV_APPEND = prove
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

let S2N_WCV_WU_INSIDE = prove
 (`!(sp:int64) sk.
     sk + 2832 <= 2 EXP 64
     ==> contained (word_sub sp (word 176),176)
                   (word_sub sp (word(sk + 2832)),sk + 2832)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub sp (word 176)) (word_sub sp (word(sk + 2832))):int64 =
    word(sk + 2656)`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + 2656) MOD 2 EXP 64 = sk + 2656` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `sk + 2832 <= 2 EXP 64` THEN
    ARITH_TAC;
    ARITH_TAC]);;

let S2N_WCV_WREGS_TAC sv =
  let regs = [`X0`,`W0`; `X1`,`W1`; `X2`,`W2`; `X3`,`W3`] in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    try
      let l,r = dest_eq c in
      let rc,s = dest_comb l in
      if s <> sv then fail() else
      let x = rand rc in
      let w = assoc x regs in
      let t =
        match r with
          Comb(Const("word_zx",_),t) when type_of t = `:int32` -> t
        | Comb(Const("word",_),n) when is_numeral n ->
            mk_comb(`word:num->int32`,n)
        | _ -> fail() in
      let t = rhs(concl(REWRITE_CONV[WORD_ZX_ZX_32_64] t)) in
      let goal = mk_eq(list_mk_comb(`read:(armstate,int32)component->
                                     armstate->int32`,[w;sv]),t) in
      SUBGOAL_THEN goal ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        REWRITE_TAC[th; WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC]
    with Failure _ -> ALL_TAC) ths);;

let S2N_WCV_BYTES8_ZERO = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s = word 0
     ==> read (memory :> bytes(a,8)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `read memory s`] READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT]);;

let S2N_WCV_ZERO40 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s = word 0 /\
     read (memory :> bytes64(word_add a (word 8))) s = word 0 /\
     read (memory :> bytes64(word_add a (word 16))) s = word 0 /\
     read (memory :> bytes64(word_add a (word 24))) s = word 0 /\
     read (memory :> bytes64(word_add a (word 32))) s = word 0
     ==> read (memory :> bytes(a,40)) s = 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o
    REWRITE_RULE[READ_COMPONENT_COMPOSE] o MATCH_MP S2N_WCV_BYTES8_ZERO)
    (CONJUNCTS th)) THEN
  REWRITE_TAC[ARITH_RULE `40 = 8 + 8 + 8 + 8 + 8`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]);;

let S2N_WCV_CONTENT_SIZE = prove
 (`!n. n <= 64
       ==> word_sub (word(98 + n)) (word 0):int32 = word(98 + n) /\
           val(word(98 + n):int32) = 98 + n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_SUB_0] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `n <= 64` THEN ARITH_TAC);;

let S2N_WCV_SPLIT_TAC sv =
  let about th = vfree_in sv (concl th) in
  let rec tac (asl,w as g) =
    let has t = exists (fun (_,th) -> aconv (concl th) t) asl in
    let neg t = if is_neg t then dest_neg t else mk_neg t in
    (FIRST
      [FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC o
         check (fun th -> is_exists(concl th) && about th)) THEN tac;
       FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
         check (fun th -> is_disj(concl th) && about th)) THEN tac;
       FIRST_X_ASSUM(fun th ->
         let c = concl th in
         if not(about th) then NO_TAC else
         if is_cond c then
           let p,_ = dest_cond c in
           DISJ_CASES_THEN (fun cth ->
             ASSUME_TAC cth THEN STRIP_ASSUME_TAC(REWRITE_RULE[cth] th))
            (SPEC p EXCLUDED_MIDDLE)
         else if is_imp c then
           let p = lhand c in
           let q = if is_neg p then dest_neg p else p in
           if has p then STRIP_ASSUME_TAC(MP th (ASSUME p))
           else if has (neg p) then ALL_TAC
           else DISJ_CASES_THEN (fun cth ->
                  ASSUME_TAC cth THEN
                  (if concl cth = p then STRIP_ASSUME_TAC(MP th cth)
                   else ALL_TAC))
                 (SPEC q EXCLUDED_MIDDLE)
         else NO_TAC) THEN tac;
       ALL_TAC]) g in
  tac;;

let S2N_WCV_SUBWORD_ZX = prove
 (`!x:int16. word_subword (word_zx (word_zx x:int64):int32) (0,16) = x /\
             word_subword (word_zx x:int32) (0,16) = x`,
  GEN_TAC THEN CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_WCV_U16_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (vsubst [s,`s:armstate`]
                   `read (W1 :> bottom_16) s = iana`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
      REWRITE_TAC[S2N_WCV_SUBWORD_ZX] THEN NO_TAC;
      ALL_TAC]);;

let S2N_WCV_LIVE_HEAD = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s p n l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ live h = CONS (p,n) l
     ==> ~(p = word 0) /\ EX (contained (p,n)) regions /\
         ALL (\(q,m). ~(q = p)) l /\ ALL (nonoverlapping (p,n)) l /\
         live(free h p) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> match strip_comb(concl th) with
      Const("allocator_model",_),_ ->
        let cs = CONJUNCTS(REWRITE_RULE[allocator_model] th) in
        MP_TAC(SPECL [`h:H`; `s:armstate`] (hd cs)) THEN
        MP_TAC(SPECL [`h:H`; `s:armstate`; `p:int64`] (last cs))
    | _ -> NO_TAC) THEN
  ASM_REWRITE_TAC[MEM] THEN
  ANTS_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `n:num` THEN REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ALL; PAIRWISE] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FILTER] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ALL (\(q:int64,m:num). ~(q = p)) l` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\(q:int64,n:num). ~(p = q)) l` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FILTER_ALL THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let S2N_WCV_CONT_ALL = prove
 (`!(s:armstate) p n c cont l.
     ALL (\(q,m). ~(q = p)) l
     ==> (ALL (\b. read (memory :> bytes b) s =
                   (if b = (p,n) then c else cont b)) l <=>
          ALL (\b. read (memory :> bytes b) s = cont b) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:int64`; `m:num`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:int64`; `m:num`]) THEN
  ASM_SIMP_TAC[]);;

let S2N_WCV_JOIN = prove
 (`!(a:int64) n u v s.
     read (memory :> bytelist(a,2)) s = u /\
     read (memory :> bytes(word_add a (word 2),2 + n)) s = num_of_bytelist v /\
     LENGTH v = 2 + n
     ==> read (memory :> bytelist(a,4 + n)) s = APPEND u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `4 + n = 2 + 2 + n`] THEN
  ONCE_REWRITE_TAC[S2N_WCV_APPEND] THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_WCV_ADD2 = prove
 (`!(a:int64) (w:int32).
     word_add (word_add a (word(val w))) (word 2) =
     word_add a (word(val w + 2))`,
  REWRITE_TAC[WORD_ADD; GSYM WORD_ADD_ASSOC]);;

let S2N_WCV_CURSORS = prove
 (`!(wc:int32) (hwm:int32) (bsize:int32) n.
     val wc + 2 <= val bsize
     ==> word((val wc + 2) + 2 + n):int32 = word(val wc + 4 + n) /\
         word(MAX (val(word(MAX (val hwm) (val wc + 2)):int32))
                  ((val wc + 2) + 2 + n)):int32 =
         word(MAX (val hwm) (val wc + 4 + n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `(a + 2) + 2 + n = a + 4 + n`] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32) =
                MAX (val hwm) (val wc + 2)` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `val(wc:int32) + 2 <= val(bsize:int32)` THEN
    REWRITE_TAC[MAX] THEN ARITH_TAC;
    REWRITE_TAC[MAX] THEN ARITH_TAC]);;

let S2N_WCV_HL_BOUND = prove
 (`!a. a <= 8 ==> EL a s2n_hash_digest_sizes_gcc13_O2 <= 64`,
  REWRITE_TAC[ARITH_RULE `a <= 8 <=> a < 9`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_WCV_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let is_wty ty = can (fun ty -> fst(dest_type ty) = "word") ty &&
                        fst(dest_type ty) = "word" in
        let fvs = filter (fun v -> is_wty(type_of v) || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v ->
                   (if type_of v = `:num` then `0`
                    else mk_comb(mk_const("word",
                                   [hd(snd(dest_type(type_of v))),`:N`]),
                                 `0`)),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num` &&
            not(can (find_term (fun t -> match t with
                  Const("read",_) -> true | _ -> false)) c)))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_WCV_CONTAINED_TAC");;

let S2N_WCV_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_WCV_CONTAINED_TAC ORELSE
     (MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC
      [`word_sub stackpointer (word(sk + 2832)):int64`; `sk + 2832`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_WCV_WU_INSIDE THEN
        UNDISCH_TAC `(sk + 2832) + 144 <= 2 EXP 64` THEN ARITH_TAC;
        S2N_WCV_CONTAINED_TAC])) in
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

let S2N_WCV_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_WCV_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_WCV_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_WCV_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_WCV_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

let S2N_WCV_FRAME_SPLIT_CONV =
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

let S2N_WCV_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_WCV_FRAME_SPLIT_CONV tm in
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

let S2N_WCV_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_WCV_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_WCV_STACK_BOUND = prove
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

let S2N_WCV_STACK_NORM_CONV =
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

let S2N_WCV_SNAPSHOT_TAC sv =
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

let S2N_WCV_HSIDE_TAC =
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
   (CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

let S2N_WCV_SUB_TAC (execth,subth) =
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
    S2N_WCV_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_WCV_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_WCV_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_WCV_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_WCV_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let s2n_wcv_fact (asl,w) tm tac = TAC_PROOF((asl,tm),tac);;

let s2n_wcv_value c s (asl,w) =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                         asl)))
  with Failure _ -> failwith("s2n_wcv_value: no value of "^string_of_term l);;

let S2N_WCV_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

let S2N_WCV_INST_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = mapfilter (fun v ->
    let n,ty = dest_var v in
    snd(find (fun (n',t) -> n' = n && type_of t = ty) ilist),v) vs in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  rest,INST inst (SPEC_ALL th);;

let s2n_wcv_alist k' l =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  map (fun (n,t) -> n,vsubst [sv,`s:armstate`] t) l;;

let S2N_WCV_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN
    REPEAT(W(fun (_,w) -> if is_imp w && not(is_neg w) then DISCH_TAC
                          else NO_TAC) ORELSE CONJ_TAC) THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_WCV_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_WCV_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_WCV_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_WCV_SIM_TAC: subth vars do not match ilist0" in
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
           (REWRITE_TAC[WORD_ADD] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_WCV_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_WCV_SIM_TAC: a precondition left")));;

let S2N_WCV_NZ = prove
 (`!(hs:int64) n k. ~(hs = word 0) /\ val hs + n <= 2 EXP 64 /\ k < n
                    ==> ~(word_add hs (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(hs:int64) + k) MOD 2 EXP 64 = val hs + k`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_WCV_SLOT_NZ = prove
 (`!(sp:int64) i k.
     i < k /\ nonoverlapping (sp,k) (word 0,1)
     ==> ~(word_add sp (word i) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word_add sp (word i):int64,1) (word 0,1)`
   MP_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(sp:int64,k:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word i)) sp:int64 =
                             word i`] THEN
      MP_TAC(REWRITE_RULE[LE_REFL]
       (ISPECL [`i:num`; `i:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
      ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ONCE_REWRITE_TAC[TAUT `(p ==> ~q) <=> (q ==> ~p)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo;
                VAL_WORD_0; NOT_FORALL_THM; NOT_IMP] THEN
    MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
    REWRITE_TAC[ADD_CLAUSES; CONG_REFL] THEN ARITH_TAC]);;

let S2N_WCV_IMAGE_NZ = prove
 (`!pc n. pc + 846976 <= 2 EXP 64 /\ 0 < n /\ n < 846976
          ==> ~(word_add (word pc) (word n):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `pc MOD 2 EXP 64 = pc /\ n MOD 2 EXP 64 = n`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(pc + n) MOD 2 EXP 64 = pc + n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_WCV_ASSIGNS_IN_BLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks
     ==> !a k. EX (contained (a,k)) (live h) /\
               ALL (nonoverlapping (a,k)) blocks
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  ASM_MESON_TAC[EX_CONTAINED_NONOVERLAPPING; NONOVERLAPPING_SYM]);;

let S2N_WCV_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_WCV_ASSIGNS_IN_BLOCK
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let inst = term_match [] pat snap in
    let th1 = INSTANTIATE inst th0 and th1' = INSTANTIATE inst th0' in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_th' = MATCH_MP th1' (CONJ model_th blocks_th) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_side_tac' =
      CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[EX] THEN NO_TAC) ORELSE
       ALL_NONOVERLAPPING_TAC) in
    let mem_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      (MATCH_MP_TAC mem_th' THEN mem_side_tac') in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_WCV_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_WCV_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_WCV_FINAL_STATE_TAC sv =
  S2N_WCV_IDEMPOT_TAC THEN
  S2N_WCV_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_WCV_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let s2n_wcv_pcv (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhand(concl th) = pct) asl)));;

let s2n_wcv_is_frame name tm =
  match strip_comb tm with
    Const(n,_),args when n = name -> true
  | _ -> false;;

(* ------------------------------------------------------------------------- *)
(* s2n_pkey_init_hash with one frame and one postcondition for all the       *)
(* signature algorithms: the hash state has absorbed the prefix of ML-DSA    *)
(* (226) or nothing, and the contents of AWS-LC's region changed in a frame  *)
(* at the context of the state (for other algorithms, they do not change).   *)
(* The contract of s2n_mldsa_init_mu_hash is assumed only for ML-DSA, as in  *)
(* the theorem: val sig_alg = 226 ==> contract.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_WCV_IH_COR = prove
 (`!pkey sig_alg st epk k ctx alg mds (mup:num->num->byte list) m pc
    returnaddress stackpointer tga msf grf mdf duf szf fnf xff rsf dif sk ka
    kl (pkv:num->int64->num option) (mdr:num->int64->num->byte list->bool)
    (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     (val sig_alg = 226
      ==> s2n_mldsa_init_mu_hash_contract_gcc13_O2 pc mds mup tga msf grf mdf
            duf szf fnf xff rsf dif sk ka kl pkv mdr ko tlsb ea el ev) /\
     (val sig_alg = 226
      ==> ALL (nonoverlapping (word_sub stackpointer (word(sk + 2832)),
                               sk + 2832))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          ALL (nonoverlapping (tlsb,libs2n_tls_size))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el; ka,kl] /\
          ALL (nonoverlapping (ka,kl))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el] /\
          ALL (nonoverlapping (st,56))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               word_sub stackpointer (word(sk + 2832)),sk + 2832;
               tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          nonoverlapping (pkey,8)
            (word_sub stackpointer (word(sk + 2832)),sk + 2832) /\
          ~(st = word 0) /\ ~(pkey = word 0) /\ ~(epk = word 0) /\
          pkv m epk = SOME k)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_pkey_init_hash) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pkey /\ read W1 s = sig_alg /\ read X2 s = st /\
               read (memory :> bytes64 pkey) s = epk /\
               s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg T [] s /\
               s2n_mldsa_init_mu_hash_env_gcc13_O2 pc mds msf grf mdf duf szf
                 fnf xff rsf dif s /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
               tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m ctx m' /\
                    (read X0 s = word 0 /\
                     s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg T
                       (if val sig_alg = 226 then mup alg k else []) s \/
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes64 st) s =
                     word(pc + data_s2n_evp_hash) /\
                     read (memory :> bytes64(word_add st (word 32))) s =
                     ctx /\
                     mdr m' ctx 0 []))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                        (word(sk + 2832)),sk + 2832);
                      memory :> bytes(word_add st (word 8),16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_PKEY_INIT_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  (* for ML-DSA (226) the corollary is the theorem itself *)
  ASM_CASES_TAC `val(sig_alg:int32) = 226` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun eth ->
    match snd(strip_comb(concl eth)) with
      [_;p;q;c] ->
        MP_TAC(ISPECL [`arm`; p; q; c;
          `\s. s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg T [] s /\
               read (memory :> bytes(ka,kl)) s = m`]
          ENSURES_FRAME_INVARIANT) THEN
        REWRITE_TAC[eth]
    | _ -> failwith "S2N_WCV_IH_COR") THEN
  ANTS_TAC THENL
     [REPEAT GEN_TAC THEN BETA_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN
      SUBGOAL_THEN
       `!s s':armstate.
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X0]) s s'
          ==> read memory s' = read memory s`
       ASSUME_TAC
      THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MAYCHANGE;
                    SEQ_ID] THEN
        REWRITE_TAC[GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
        CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM] THEN
        REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        CONV_TAC(LAND_CONV(DEPTH_CONV
          COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN
        REFL_TAC;
        DISCH_THEN(fun f -> FIRST_X_ASSUM(fun th ->
          REWRITE_TAC[READ_COMPONENT_COMPOSE; s2n_hash_state_gcc13_O2;
                      MATCH_MP th f]))];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(lhand(rator(concl th)))) THEN
    CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
                    ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the writable data of the library at the initial state as     *)
(* facts for any state with the same bytes there (dv at s0): the callees'    *)
(* preconditions about the slots are then discharged by rewriting, and the   *)
(* simulation carries one fact about the region instead of one per slot.     *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_data_lo = 1016080 and s2n_wcv_data_hi = 1016080 + 205832;;

let s2n_wcv_data_range tm =
  match tm with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
      Comb(Comb(Const(":>",_),Const("memory",_)),c)),Var("s0",_))),_) ->
      let addr_len =
        match c with
          Comb(Const(f,_),a)
            when mem f ["bytes8";"bytes16";"bytes32";"bytes64"] ->
              Some(a,assoc f ["bytes8",1;"bytes16",2;"bytes32",4;"bytes64",8])
        | Comb(Const("bytes",_),Comb(Comb(Const(",",_),a),l))
            when is_numeral l -> Some(a,dest_small_numeral l)
        | _ -> None in
      (match addr_len with
         Some(Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n)),l)
           when is_numeral n ->
           let k = dest_small_numeral n in
           k >= s2n_wcv_data_lo && k + l <= s2n_wcv_data_hi &&
           not(k = s2n_wcv_data_lo && l = s2n_wcv_data_hi - s2n_wcv_data_lo)
       | _ -> false)
  | _ -> false;;

let S2N_WCV_DATA_CARRY_TAC =
  let dtm = `read (memory :> bytes(word(pc + 1016080),205832)) s0` in
  ABBREV_TAC(mk_eq(`dv:num`,dtm)) THEN
  W(fun (asl,w) ->
    let dth = snd(find (fun (_,th) -> concl th = mk_eq(dtm,`dv:num`)) asl) in
    let facts = filter (fun (_,th) -> s2n_wcv_data_range(concl th)) asl in
    let carry th =
      let l,v = dest_eq(concl th) in
      let c = rator l in
      let s = `s:armstate` in
      let hyp = vsubst [s,`s0:armstate`] (mk_eq(dtm,`dv:num`)) in
      let gl = mk_forall(s,mk_imp(hyp,mk_eq(mk_comb(c,s),v))) in
      TAC_PROOF((asl,gl),
        X_GEN_TAC s THEN DISCH_TAC THEN
        SUBGOAL_THEN (mk_eq(mk_comb(c,s),l)) SUBST1_TAC THENL
         [ONCE_REWRITE_TAC[S2N_WCV_READ_WORDS] THEN
          W(fun (_,w) -> match lhs w with
              Comb(Const("word",_),_) -> AP_TERM_TAC
            | _ -> ALL_TAC) THEN
          MATCH_MP_TAC S2N_WCV_DATA_BYTES THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
          ACCEPT_TAC th]) in
    let carries = map (carry o snd) facts in
    MAP_EVERY ASSUME_TAC carries THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (s2n_wcv_data_range o concl))));;

(* ------------------------------------------------------------------------- *)
(* The preparation of the goal: the statement as assumptions, the stack      *)
(* region split into the frame and the window of the callees, small facts.   *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_bigstack =
  `word_sub stackpointer (word(sk + 2832)):int64,(sk + 2832) + 144`
and s2n_wcv_tailstack =
  `word_sub (word_add stackpointer (word 144)) (word(sk + 2832)):int64`;;

let S2N_WCV_PRE_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `scheme:int64`; `iana:int16`; `halg:int32`;
    `sig_alg:int32`; `mode:int32`; `cak:int64`; `pkey:int64`; `epk:int64`;
    `k:num`; `config:int64`; `cfw:int32`; `bdata:int64`; `bsize:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `hs:int64`; `sec:int64`;
    `cs:int64`; `prf:int32`; `ha:num`; `ms:(byte list)list`;
    `ctx:num->int64`; `bss:num->byte list`; `wa:num`; `wr:bool`;
    `fips:byte`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `SIGN:evp_sign_ctx->byte list->num->byte list`;
    `dps:num->int32#int32`; `mup:num->num->byte list`; `m:num`; `h:H`;
    `cont:int64#num->num`; `p1:int64`; `h1:H`; `p2:int64`; `h2:H`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `msf:int64`; `mmf:int64`; `tga:int64`; `nwf:int64`; `dif:int64`;
    `rsf:int64`; `grf:int64`; `mdf:int64`; `duf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `cpf:int64`; `fcf:int64`; `psf:int64`;
    `cnf:int64`; `cff:int64`; `sif:int64`; `sgf:int64`; `smf:int64`;
    `spf:int64`; `slf:int64`; `mpf:int64`; `dsf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `pkv:num->int64->num option`; `ksz:num->int32`;
    `scv:num->int64->evp_sign_ctx option`; `mpc:num->int64->int64`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 2976 = (sk + 2832) + 144`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 7 th [] in
    MAP_EVERY ASSUME_TAC fs THEN
    S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN STRIP_ASSUME_TAC rest) THEN
  RULE_ASSUM_TAC(fun th -> match concl th with
      Comb(Comb(Const("nonoverlapping",_),_),r) when S2N_WCV_IS_STACK r ->
        ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
    | _ -> th) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 144):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 2832) + 144 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_WCV_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> can (find_term (fun t ->
     t = s2n_wcv_bigstack || t = s2n_wcv_tailstack)) (concl th)))) THEN
  MAP_EVERY (fun i ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral i; `144`]
                 S2N_WCV_SLOT_NZ) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC];
                    DISCH_TAC])
   [48; 88] THEN
  MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`;
                `s2n_connection__handshake__io:num`] S2N_WCV_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

(* The preserved registers and the initial state                             *)

let S2N_WCV_INIT_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0";;

(* The initial state: the snapshot of the heap, the numerals of the          *)
(* addresses, the writable data as dv, the handshake hashes as hsb (the 496  *)
(* bytes at hs) with the fact that gives them for any state with those bytes *)
(* and any contents of AWS-LC's region that keeps the relations of their     *)
(* contexts, and the facts about those contexts.                             *)

let S2N_WCV_S0_TAC =
  S2N_WCV_SNAPSHOT_TAC `s0:armstate` THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
                 REWRITE_RULE[WORD_ADD_0]) THEN
  S2N_WCV_DATA_CARRY_TAC THEN
  ABBREV_TAC `hsb = read (memory :> bytes(hs,496)) s0` THEN
  FIRST_ASSUM(fun hh -> match strip_comb(concl hh) with
      Const("s2n_handshake_hashes_gcc13_O2",_),_ ->
        STRIP_ASSUME_TAC(MATCH_MP S2N_WCV_HH_CTXS hh) THEN
        W(fun (asl,w) ->
          let tm =
           `!s m'. read (memory :> bytes(hs,496)) s = hsb /\
                   s2n_wcv_keep mdr (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)
                     m m'
                   ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx bss
                         wa wr s` in
          ASSUME_TAC(TAC_PROOF((asl,tm),
            REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_WCV_HH_FRAME THEN
            MAP_EVERY EXISTS_TAC [`m:num`; `s0:armstate`] THEN
            ASM_REWRITE_TAC[])))
    | _ -> NO_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> match strip_comb(concl th) with
      Const("s2n_handshake_hashes_gcc13_O2",_),_ -> true | _ -> false));;

(* ------------------------------------------------------------------------- *)
(* A callee's precondition with the facts about the writable data replaced   *)
(* by the one fact that it has the bytes dv, from which the carried facts    *)
(* give them back.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_dv_tm =
  `read (memory :> bytes(word(pc + 1016080),205832)) s = dv`;;

let s2n_wcv_is_data_carry tm =
  match tm with
    Comb(Const("!",_),Abs(s,bod))
      when is_imp bod && type_of s = `:armstate` ->
      lhand bod = vsubst [s,`s:armstate`] s2n_wcv_dv_tm
  | _ -> false;;

let s2n_wcv_is_data_conj s tm =
  is_eq tm && s2n_wcv_data_range (vsubst [`s0:armstate`,s] tm);;

let S2N_WCV_DATA_PRE_RULE asl th =
  let cths = map snd (filter (fun (_,th) -> s2n_wcv_is_data_carry(concl th))
                             asl) in
  let ant,ens =
    if is_imp(concl th) then let a,e = dest_imp(concl th) in Some a,e
    else None,concl th in
  match strip_comb ens with
    Const("ensures",_),[step;p;q;c] ->
      let s,pb = dest_abs p in
      let cs = conjuncts pb in
      let keep = filter (fun t -> not(s2n_wcv_is_data_conj s t)) cs in
      if length keep = length cs then th else
      let dvc = vsubst [s,`s:armstate`] s2n_wcv_dv_tm in
      let p' = mk_abs(s,list_mk_conj(keep @ [dvc])) in
      let x = mk_var("x",`:armstate`) in
      let imp = mk_forall(x,mk_imp(mk_comb(p',x),mk_comb(p,x))) in
      let ith = TAC_PROOF((asl,imp),
        GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC cths) in
      let rule e = MATCH_MP ENSURES_PRECONDITION_THM (CONJ ith e) in
      (match ant with
         Some a -> DISCH a (rule (UNDISCH th))
       | None -> rule th)
  | _ -> th;;

(* ------------------------------------------------------------------------- *)
(* Small facts for the frees: the hash table not NULL, the context of the    *)
(* hash state not that of the workspace.                                     *)
(* ------------------------------------------------------------------------- *)

(* The address pc + k is not NULL for k not a multiple of 4096 (the table    *)
(* data_s2n_evp_hash), as in s2n_hash_free_proof.ml                          *)

let S2N_WCV_PC_NZ k =
  let n = mk_numeral(power_num (Num.num_of_int 2) (Num.num_of_int 64) -/
                     Num.num_of_int k) in
  let kt = mk_small_numeral k in
  let tm = mk_imp(`aligned 4096 (word pc:int64)`,
    mk_neg(mk_eq(mk_comb(`word:num->int64`,
                         mk_binop `(+):num->num->num` `pc:num` kt),
                 `word 0:int64`))) in
  prove(tm,
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_eq(`word pc:int64`,mk_comb(`word:num->int64`,n)))
     ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[WORD_ADD] THEN
      DISCH_THEN(MP_TAC o AP_TERM (mk_abs(`x:int64`,
        mk_comb(mk_comb(`word_sub:int64->int64->int64`,`x:int64`),
                mk_comb(`word:num->int64`,kt))))) THEN
      REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int64 = x`] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      rator(concl th) = `aligned 4096:int64->bool`)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let S2N_WCV_EVP_HASH_NZ = S2N_WCV_PC_NZ 1017680;;

(* The context of the hash state is not that of the workspace                *)

let S2N_WCV_NOTCTX0_TAC =
  FIRST_ASSUM(fun th -> match concl th with
      Comb(Const("~",_),Comb(Comb(Const("MEM",_),r),
        Comb(Const("s2n_handshake_hashes_ctxs_gcc13_O2",_),_))) ->
        ASSUME_TAC(CONJUNCT1(REWRITE_RULE
          [s2n_handshake_hashes_ctxs_gcc13_O2; MEM; DE_MORGAN_THM] th))
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The keys of the signing group along the frames: pkv, the frames of AWS-   *)
(* LC's region for the relations, a new context in the frame.                *)
(* ------------------------------------------------------------------------- *)

let S2N_WCV_PKV_EVP = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m1 p m2.
     evp_md_ctx_frame mdr (\m. pkv m,scv m,ko m) m1 p m2
     ==> pkv m2 = pkv m1`,
  REWRITE_TAC[evp_md_ctx_frame; PAIR_EQ] THEN SIMP_TAC[]);;

let S2N_WCV_PKV_HFRAME = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m1 ps m2.
     s2n_handshake_hashes_frame_gcc13_O2 mdr (\m. pkv m,scv m,ko m) m1 ps m2
     ==> pkv m2 = pkv m1`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; PAIR_EQ] THEN SIMP_TAC[]);;

let S2N_WCV_PKV_SIGN = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m1 p q m2.
     evp_sign_frame pkv scv mdr ko m1 p q m2 ==> pkv m2 = pkv m1`,
  REWRITE_TAC[evp_sign_frame] THEN SIMP_TAC[]);;

let S2N_WCV_REL_HFRAME = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m1 ps m2 q a bs.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 ps m2 /\ ~MEM q ps /\
     mdr m1 q a bs
     ==> mdr m2 q a bs`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2] THEN MESON_TAC[]);;

(* The frames of AWS-LC's region into the contents mb                        *)

let s2n_wcv_frames_into mb asl =
  filter (fun (_,th) -> let c = concl th in
    (s2n_wcv_is_frame "evp_md_ctx_frame" c ||
     s2n_wcv_is_frame "s2n_handshake_hashes_frame_gcc13_O2" c ||
     s2n_wcv_is_frame "evp_sign_frame" c) && rand c = mb) asl;;

let s2n_wcv_frame_source th =
  let f,args = strip_comb(concl th) in
  match f with
    Const("evp_sign_frame",_) -> el 4 args
  | _ -> el 2 args;;

(* pkv mN = pkv m, back along the frames                                     *)

let rec S2N_WCV_PKV_TAC (asl,w as g) =
  let l,r = dest_eq w in
  let mn = rand l and m0 = rand r in
  if mn = m0 then REFL_TAC g else
  let fth = snd(hd(s2n_wcv_frames_into mn asl)) in
  let ma = s2n_wcv_frame_source fth in
  let eth = tryfind (fun lem -> MATCH_MP lem fth)
              [S2N_WCV_PKV_EVP; S2N_WCV_PKV_HFRAME; S2N_WCV_PKV_SIGN] in
  (GEN_REWRITE_TAC LAND_CONV [eth] THEN
   (fun (asl,w) -> S2N_WCV_PKV_TAC (asl,mk_eq(mk_comb(rator l,ma),r)))) g;;

let S2N_WCV_PKV_FACT_TAC sv =
  W(fun (asl,w) ->
    let mc = s2n_wcv_value `read (memory :> bytes(ka:int64,kl:num))` sv
              (asl,w) in
    if mc = `m:num` then ALL_TAC else
    let tm = mk_eq(mk_comb(`pkv:num->int64->num option`,mc),
                   `(pkv:num->int64->num option) m`) in
    if exists (fun (_,th) -> concl th = tm) asl then ALL_TAC else
    ASSUME_TAC(TAC_PROOF((asl,tm),S2N_WCV_PKV_TAC)));;

(* s2n_wcv_keep for the contexts of the handshake hashes from mA to mN,      *)
(* back along the frames of calls that work on other contexts                *)

let rec S2N_WCV_KEEP_TAC (asl,w as g) =
  let args = snd(strip_comb w) in
  let ma = el 2 args and mn = el 3 args in
  if ma = mn then MATCH_ACCEPT_TAC S2N_WCV_KEEP_REFL g else
  let fth = snd(hd(s2n_wcv_frames_into mn asl)) in
  let mb = s2n_wcv_frame_source fth in
  let notmem tm = (ASM_REWRITE_TAC[] THEN NO_TAC) in
  if s2n_wcv_is_frame "evp_md_ctx_frame" (concl fth) then
    let kty = snd(dest_fun_ty(type_of(rand(rator(rator(rator(concl fth)))))))
    in
    (MATCH_MP_TAC (INST_TYPE [kty,`:K`] S2N_WCV_KEEP_EVP) THEN
     MAP_EVERY EXISTS_TAC [rand(rator(rator(rator(concl fth)))); mb;
                           rand(rator(concl fth))] THEN
     CONJ_TAC THENL [S2N_WCV_KEEP_TAC; CONJ_TAC THENL
       [ACCEPT_TAC fth; notmem ()]]) g
  else
    let fargs = snd(strip_comb(concl fth)) in
    (MATCH_MP_TAC S2N_WCV_KEEP_SIGN THEN
     MAP_EVERY EXISTS_TAC
      [el 0 fargs; el 1 fargs; el 3 fargs; el 4 fargs; el 5 fargs;
       el 6 fargs] THEN
     CONJ_TAC THENL [S2N_WCV_KEEP_TAC; CONJ_TAC THENL
       [ACCEPT_TAC fth; CONJ_TAC THEN notmem ()]]) g;;

(* mdr mN c 0 [] for the context c of the hash state, from the last fact     *)
(* of the relation, along frames of several contexts that do not include c   *)

let rec S2N_WCV_CREL_TAC (asl,w as g) =
  if exists (fun (_,th) -> concl th = w) asl then FIRST_ASSUM ACCEPT_TAC g else
  let args = snd(strip_comb w) in
  let mn = hd args in
  let fth = snd(find (fun (_,th) ->
    s2n_wcv_is_frame "s2n_handshake_hashes_frame_gcc13_O2" (concl th) &&
    rand(concl th) = mn) asl) in
  let mb = s2n_wcv_frame_source fth in
  let kty = snd(dest_fun_ty(type_of(rand(rator(rator(rator(concl fth))))))) in
  (MATCH_MP_TAC (INST_TYPE [kty,`:K`] S2N_WCV_REL_HFRAME) THEN
   MAP_EVERY EXISTS_TAC [rand(rator(rator(rator(concl fth))));
                         mb; rand(rator(concl fth))] THEN
   CONJ_TAC THENL [ACCEPT_TAC fth;
                   CONJ_TAC THENL [ASM_REWRITE_TAC[MEM] THEN NO_TAC;
                                   S2N_WCV_CREL_TAC]]) g;;

(* ------------------------------------------------------------------------- *)
(* The handlers of the calls. The hash state is at stackpointer + 88 (its    *)
(* context at + 120), the stuffer of the content at stackpointer + 48.       *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_tuple =
  `\m:num. (pkv:num->int64->num option) m,
           (scv:num->int64->evp_sign_ctx option) m,(ko:num->K) m`;;

let S2N_WCV_GROUP_RULE =
  INST_TYPE [`:(int64->num option)#(int64->evp_sign_ctx option)#K`,`:K`];;

let s2n_wcv_common =
  ["pc",`pc:num`; "returnaddress",`read X30 s`; "stackpointer",`read SP s`;
   "tga",`tga:int64`; "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`;
   "ev",`ev:num`; "sk",`sk:num`; "ka",`ka:int64`; "kl",`kl:num`;
   "mdr",`mdr:num->int64->num->byte list->bool`; "mds",`mds:num->int64`;
   "m",`read (memory :> bytes(ka:int64,kl:num)) s`;
   "H",`H:num->byte list->byte list`; "HL",`HL:num->num`;
   "pkv",`pkv:num->int64->num option`; "ksz",`ksz:num->int32`;
   "scv",`scv:num->int64->evp_sign_ctx option`;
   "mpc",`mpc:num->int64->int64`;
   "SIGN",`SIGN:evp_sign_ctx->byte list->num->byte list`;
   "dps",`dps:num->int32#int32`; "mup",`mup:num->num->byte list`;
   "regions",`regions:(int64#num)list`; "align",`align:num`;
   "heap_repr",`heap_repr:H->armstate->bool`;
   "live",`live:H->(int64#num)list`; "alloc",`alloc:H->num->int64#H`;
   "free",`free:H->int64->H`; "fm",`fm:int64`; "ff",`ff:int64`;
   "msf",`msf:int64`; "mmf",`mmf:int64`; "nwf",`nwf:int64`;
   "dif",`dif:int64`; "rsf",`rsf:int64`; "grf",`grf:int64`;
   "mdf",`mdf:int64`; "duf",`duf:int64`; "szf",`szf:int64`;
   "fnf",`fnf:int64`; "xff",`xff:int64`; "cpf",`cpf:int64`;
   "fcf",`fcf:int64`; "psf",`psf:int64`; "cnf",`cnf:int64`;
   "cff",`cff:int64`; "sif",`sif:int64`; "sgf",`sgf:int64`;
   "smf",`smf:int64`; "spf",`spf:int64`; "slf",`slf:int64`;
   "mpf",`mpf:int64`; "dsf",`dsf:int64`; "conn",`conn:int64`;
   "pkey",`pkey:int64`; "epk",`epk:int64`; "k",`k:num`;
   "sig_alg",`sig_alg:int32`; "config",`config:int64`; "cfw",`cfw:int32`;
   "cak",`cak:int64`; "fips",`fips:byte`; "hs",`hs:int64`;
   "sec",`sec:int64`; "cs",`cs:int64`; "prf",`prf:int32`; "ha",`ha:num`;
   "ms",`ms:(byte list)list`; "ctx",`ctx:num->int64`;
   "bss",`bss:num->byte list`; "wa",`wa:num`; "wr",`wr:bool`;
   "mode",`mode:int32`; "cont",`cont:int64#num->num`;
   "bdata",`bdata:int64`; "bsize",`bsize:int32`; "fl",`fl:byte`];;

let s2n_wcv_state k = mk_var("s"^string_of_int k,`:armstate`);;

let s2n_wcv_st = `word_add stackpointer (word 88):int64`;;
let s2n_wcv_us = `word_add stackpointer (word 48):int64`;;

let s2n_wcv_ctx sv g =
  s2n_wcv_value `read (memory :> bytes64(word_add stackpointer (word 120)))`
   sv g;;

(* A callee's theorem instantiated in full, reduced with the given facts and *)
(* with the addresses at constant offsets folded                             *)

let S2N_WCV_PREP_RULE (asl,w) ilist ths th =
  let rest,th1 = S2N_WCV_INST_RULE ilist th in
  if rest <> [] then
    failwith("S2N_WCV_PREP_RULE: no value for "^fst(dest_var(hd rest))) else
  S2N_WCV_DATA_PRE_RULE asl
   (S2N_WCV_ADDR_RULE(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE ths th1)));;

(* The negations of the equations that the given terms are word 0            *)

let s2n_wcv_nz_facts asl =
  map snd (filter (fun (_,th) -> match concl th with
      Comb(Const("~",_),Comb(Comb(Const("=",_),_),Comb(Const("word",_),z)))
        -> z = `0`
    | _ -> false) asl);;

let S2N_WCV_CALL_TAC lth ex k' th =
  S2N_WCV_SIM_TAC (lth, ex, th) [] k' THEN
  S2N_WCV_SPLIT_TAC (s2n_wcv_state k');;

let s2n_wcv_ex = S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_EXEC;;
let s2n_wcv_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;

(* s2n_stuffer_write_uint16(handshake.io, iana)                              *)

let S2N_WCV_WU_TAC k' =
  S2N_WCV_U16_TAC THEN
  W(fun (asl,w as g) ->
    let case = snd(find (fun (_,th) -> concl th =
                   `val(bsize:int32) < val(wc:int32) + 2` ||
                   concl th = `~(val(bsize:int32) < val(wc:int32) + 2)`)
                   asl) in
    let th = S2N_WCV_PREP_RULE g
     (["stuffer",`word_add conn (word 1872):int64`; "u",`iana:int16`;
       "wc",`wc:int32`; "hwm",`hwm:int32`] @
      s2n_wcv_alist k' s2n_wcv_common)
     (case :: s2n_wcv_nz_facts asl)
     S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    S2N_WCV_CALL_TAC s2n_wcv_lth s2n_wcv_ex k' th);;

(* s2n_hash_new(state)                                                       *)

let S2N_WCV_HN_TAC k' =
  W(fun (asl,w as g) ->
    let th = S2N_WCV_PREP_RULE g
     (["st",s2n_wcv_st; "ko",s2n_wcv_tuple] @
      s2n_wcv_alist k' s2n_wcv_common)
     (s2n_wcv_nz_facts asl)
     (REWRITE_RULE[s2n_hash_state_gcc13_O2]
       (S2N_WCV_GROUP_RULE S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
    S2N_WCV_CALL_TAC s2n_wcv_lth s2n_wcv_ex k' th) THEN
  (* a new context is none of those of the handshake hashes *)
  W(fun (asl,w) ->
    try
      let fr = snd(find (fun (_,th) -> match concl th with
          Comb(Const("!",_),Abs(a,Comb(Const("!",_),Abs(bs,
            Comb(Const("~",_),Comb(Comb(Comb(Comb(Var("mdr",_),
              Var("m",_)),_),_),_)))))) -> true
        | _ -> false) asl) in
      let al = snd(find (fun (_,th) -> concl th =
        `ALL (\q. (mdr:num->int64->num->byte list->bool) m q 0 [])
             (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`) asl) in
      ASSUME_TAC(MATCH_MP S2N_WCV_FRESH_NOTMEM (CONJ fr al))
    with Failure _ -> ALL_TAC) THEN
  (* nor that of the workspace *)
  TRY S2N_WCV_NOTCTX0_TAC;;

(* s2n_hash_init(state, halg)                                                *)

let S2N_WCV_HI_TAC k' =
  let sv = s2n_wcv_state (k' - 1) in
  S2N_WCV_WREGS_TAC sv THEN
  W(fun (asl,w as g) ->
    let ath = s2n_wcv_fact g
     `(8 < val(halg:int32) <=> F) /\ (val(halg:int32) = 0 <=> F)`
     (MAP_EVERY UNDISCH_TAC [`val(halg:int32) <= 8`; `~(val(halg:int32) = 0)`]
      THEN ARITH_TAC) in
    let th = S2N_WCV_PREP_RULE g
     (["st",s2n_wcv_st; "alg",`halg:int32`; "ctx",s2n_wcv_ctx sv g;
       "ko",s2n_wcv_tuple] @ s2n_wcv_alist k' s2n_wcv_common)
     (ath :: s2n_wcv_nz_facts asl)
     (REWRITE_RULE[s2n_hash_state_gcc13_O2]
       (S2N_WCV_GROUP_RULE S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
    S2N_WCV_CALL_TAC s2n_wcv_lth s2n_wcv_ex k' th);;

(* s2n_pkey_init_hash(pkey, sig_alg, state), by the corollary                *)

let S2N_WCV_IH_TAC k' =
  let sv = s2n_wcv_state (k' - 1) in
  S2N_WCV_WREGS_TAC sv THEN S2N_WCV_PKV_FACT_TAC sv THEN
  W(fun (asl,w as g) ->
    let th = S2N_WCV_PREP_RULE g
     (["st",s2n_wcv_st; "ctx",s2n_wcv_ctx sv g; "alg",`val(halg:int32)`;
       "ko",s2n_wcv_tuple] @ s2n_wcv_alist k' s2n_wcv_common)
     (s2n_wcv_nz_facts asl)
     (REWRITE_RULE[s2n_hash_state_gcc13_O2;
                   s2n_mldsa_init_mu_hash_env_gcc13_O2]
       (S2N_WCV_GROUP_RULE S2N_WCV_IH_COR)) in
    S2N_WCV_CALL_TAC s2n_wcv_lth s2n_wcv_ex k' th);;

(* The simulation from the current state                                     *)

let S2N_WCV_GO_TAC handlers =
  let pths = [VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] in
  let is_pc_cond g = try is_cond(s2n_wcv_pcv g) with Failure _ -> false in
  let rec go g =
    (S2N_RUN_TAC (s2n_wcv_ex, handlers) THEN
     W(fun g ->
       if is_pc_cond g then
         S2N_PC_TAC pths THEN
         W(fun g ->
           if is_pc_cond g then
             let c = fst(dest_cond(s2n_wcv_pcv g)) in
             ASM_CASES_TAC c THEN S2N_PC_TAC pths THEN
             W(fun g -> if is_pc_cond g
                        then failwith "S2N_WCV_GO_TAC: unresolved branch"
                        else go)
           else go)
       else ALL_TAC)) g in
  go;;

(* ------------------------------------------------------------------------- *)
(* s2n_tls13_generate_unsigned_cert_verify_content(conn, us, mode) through   *)
(* the heap: the 40 zero bytes of the stuffer us and the handshake hashes at *)
(* the call from the carried fact; after it, on success, the block p1 at the *)
(* head of the live blocks, the content as bytes and the handshake hashes as *)
(* a new carried fact, and on failure the fields of the stuffer named.       *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_is_hh_carry tm =
  is_forall tm &&
  (let bod = snd(strip_forall tm) in
   is_imp bod &&
   (match strip_comb(rand bod) with
      Const("s2n_handshake_hashes_gcc13_O2",_),_ -> true
    | _ -> false));;

let s2n_wcv_is_hh tm =
  match strip_comb tm with
    Const("s2n_handshake_hashes_gcc13_O2",_),_ -> true
  | _ -> false;;

(* The handshake hashes at the state sv, from the carried fact               *)

let S2N_WCV_HH_AT_TAC sv =
  W(fun (asl,w as g) ->
    let mc = s2n_wcv_value `read (memory :> bytes(ka:int64,kl:num))` sv g in
    let cth = snd(find (s2n_wcv_is_hh_carry o concl o snd) asl) in
    let s0v,bod = dest_forall(concl cth) in
    let m0v,bod' = dest_forall bod in
    let ant = lhand bod' in
    let bgoal = vsubst [sv,s0v] (lhand ant) in
    let kgoal = vsubst [mc,m0v] (rand ant) in
    let bth = snd(find (fun (_,th) -> concl th = bgoal) asl) in
    let kth = TAC_PROOF((asl,kgoal),S2N_WCV_KEEP_TAC) in
    ASSUME_TAC(MP (SPECL [sv; mc] cth) (CONJ bth kth)));;

(* The handshake hashes after a call as a new carried fact, the old one      *)
(* removed                                                                   *)

let S2N_WCV_HH_CARRY_TAC sv =
  W(fun (asl,w) ->
    match filter (fun (_,th) -> s2n_wcv_is_hh(concl th) &&
                                rand(concl th) = sv) asl with
      [] -> REPEAT(FIRST_X_ASSUM(K ALL_TAC o
              check (s2n_wcv_is_hh_carry o concl)))
    | (_,hh)::_ ->
        let args = snd(strip_comb(concl hh)) in
        let mn = el 3 args in
        REPEAT(FIRST_X_ASSUM(K ALL_TAC o
          check (s2n_wcv_is_hh_carry o concl))) THEN
        ABBREV_TAC(mk_eq(`hsb2:num`,
          vsubst [sv,`s:armstate`] `read (memory :> bytes(hs:int64,496)) s`))
        THEN
        W(fun (asl,w) ->
          let s = `s:armstate` and m' = `m':num` in
          let hh' = list_mk_comb(fst(strip_comb(concl hh)),
                      (butlast(map (fun t -> if t = mn then m' else t) args))
                      @ [s]) in
          let tm = list_mk_forall([s;m'],
            mk_imp(mk_conj(`read (memory :> bytes(hs:int64,496)) s = hsb2`,
                           list_mk_comb(`s2n_wcv_keep:(num->int64->num->
                              byte list->bool)->int64 list->num->num->bool`,
                            [`mdr:num->int64->num->byte list->bool`;
                             `s2n_handshake_hashes_ctxs_gcc13_O2 ctx`;
                             mn; m'])),hh')) in
          ASSUME_TAC(TAC_PROOF((asl,tm),
            REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_WCV_HH_FRAME THEN
            MAP_EVERY EXISTS_TAC [mn; sv] THEN ASM_REWRITE_TAC[]))) THEN
        FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
          s2n_wcv_is_hh(concl th) && rand(concl th) = sv)));;

let s2n_wcv_guc_th =
  S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_WCV_GC_TAC k' =
  let sv = s2n_wcv_state (k' - 1) and sv' = s2n_wcv_state k' in
  S2N_WCV_WREGS_TAC sv THEN
  (* the 40 zero bytes of the stuffer *)
  MP_TAC(S2N_WCV_ADDR_RULE(SPECL [s2n_wcv_us; sv] S2N_WCV_ZERO40)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  S2N_WCV_HH_AT_TAC sv THEN
  W(fun (asl,w as g) ->
    let th = S2N_WCV_PREP_RULE g
     (["us",s2n_wcv_us; "h",`h:H`; "p",`p1:int64`; "h1",`h1:H`;
       "ko",s2n_wcv_tuple] @ s2n_wcv_alist k' s2n_wcv_common)
     (s2n_wcv_nz_facts asl)
     (S2N_WCV_GROUP_RULE s2n_wcv_guc_th) in
    S2N_WCV_SUB_TAC (s2n_wcv_ex,th) [] k') THEN
  S2N_WCV_SPLIT_TAC sv' THEN
  S2N_WCV_HH_CARRY_TAC sv' THEN
  W(fun (asl,w) ->
    let has t = exists (fun (_,th) -> concl th = t) asl in
    if has (vsubst [sv',`s:armstate`] `read X0 s = word 0`) then
      (* success: the block p1 and the content as bytes *)
      MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                    `heap_repr:H->armstate->bool`;
                    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                    `free:H->int64->H`; `h1:H`; sv'; `p1:int64`;
                    `98 + (HL:num->num) ha`; `(live:H->(int64#num)list) h`]
                   S2N_WCV_LIVE_HEAD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
      ALLOC_BLOCK_NONOVERLAPPING_TAC
       `EX (contained (p1:int64,98 + (HL:num->num) ha))
           (regions:(int64#num)list)`
      THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o
            REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
            check (fun th -> match concl th with
              Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
                Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),
                  Comb(Comb(Const(",",_),a),_)))),s)),_) ->
                s = sv' && a = `p1:int64`
            | _ -> false)) THEN
      ABBREV_TAC(mk_eq(`g0:byte`,vsubst [sv',`s:armstate`]
        `read (memory :> bytes8(word_add stackpointer (word 64))) s`))
    else
      (* failure: the fields of the stuffer named *)
      let rd c = vsubst [sv',`s:armstate`] c in
      ABBREV_TAC(mk_eq(`sd0:int64`,rd
        `read (memory :> bytes64(word_add stackpointer (word 48))) s`)) THEN
      ABBREV_TAC(mk_eq(`ss0:int32`,rd
        `read (memory :> bytes32(word_add stackpointer (word 56))) s`)) THEN
      ABBREV_TAC(mk_eq(`sa0:int32`,rd
        `read (memory :> bytes32(word_add stackpointer (word 60))) s`)) THEN
      ABBREV_TAC(mk_eq(`sg0:byte`,rd
        `read (memory :> bytes8(word_add stackpointer (word 64))) s`)) THEN
      ABBREV_TAC(mk_eq(`sf0:byte`,rd
        `read (memory :> bytes8(word_add stackpointer (word 84))) s`)));;

(* The digest sizes as HL (the equations reversed, so that rewriting with    *)
(* them does not change HL ha into its table entry) and the bound on HL ha   *)

let S2N_WCV_HL_TAC =
  let e1 = `(HL:num->num) ha = EL ha s2n_hash_digest_sizes_gcc13_O2`
  and e2 =
   `HL(val(halg:int32)) = EL (val halg) s2n_hash_digest_sizes_gcc13_O2` in
  FIRST_X_ASSUM(fun th -> if concl th = e1 then ASSUME_TAC(SYM th)
                          else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = e2 then ASSUME_TAC(SYM th)
                          else NO_TAC) THEN
  SUBGOAL_THEN `(HL:num->num) ha <= 64` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = mk_eq(rhs e1,lhs e1)
                          then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_WCV_HL_BOUND THEN UNDISCH_TAC `ha <= 7` THEN ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* s2n_hash_update(state, content, 98 + HL ha) after the content: the size   *)
(* from the cursors of the stuffer (98 + HL ha minus 0), the content as a    *)
(* list of bytes, and the relations of the context of the state carried      *)
(* over the frame of the content call.                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_content =
  `tls_certificate_verify_content (~(val(mode:int32) = 1))
     (tls_transcript_hash ((H:num->byte list->byte list) ha) ms)`;;

let s2n_wcv_absorbed =
  `if val(sig_alg:int32) = 226
   then (mup:num->num->byte list) (val(halg:int32)) k else []`;;

let S2N_WCV_HSIZE_TAC =
  W(fun (asl,w as g) ->
    let hl = snd(find (fun (_,th) ->
               concl th = `(HL:num->num) ha <= 64`) asl) in
    let cth = MP (SPEC `(HL:num->num) ha` S2N_WCV_CONTENT_SIZE) hl in
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 cth]));;

let s2n_wcv_hsize_facts g =
  let asl = fst g in
  let hl = snd(find (fun (_,th) ->
             concl th = `(HL:num->num) ha <= 64`) asl) in
  let cth = MP (SPEC `(HL:num->num) ha` S2N_WCV_CONTENT_SIZE) hl in
  let vth = CONJUNCT2 cth in
  let nth = s2n_wcv_fact g `(word(98 + (HL:num->num) ha):int32 = word 0 <=> F)`
    (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; vth] THEN ARITH_TAC) in
  [vth; nth];;

(* mdr mc c a bs for the current contents mc, by CREL_TAC                    *)

let S2N_WCV_REL_AT_TAC sv c a bs =
  W(fun (asl,w as g) ->
    let mc = s2n_wcv_value `read (memory :> bytes(ka:int64,kl:num))` sv g in
    let tm = list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                          [mc;c;a;bs]) in
    if exists (fun (_,th) -> concl th = tm) asl then ALL_TAC else
    ASSUME_TAC(TAC_PROOF((asl,tm),S2N_WCV_CREL_TAC)));;

let S2N_WCV_HU_TAC k' =
  let sv = s2n_wcv_state (k' - 1) in
  S2N_WCV_WREGS_TAC sv THEN S2N_WCV_HSIZE_TAC THEN
  W(fun (asl,w as g) ->
    let r = s2n_wcv_ctx sv g in
    S2N_WCV_REL_AT_TAC sv r `val(halg:int32)` s2n_wcv_absorbed THEN
    S2N_WCV_REL_AT_TAC sv r `0` `[]:byte list`) THEN
  (* the content as a list of bytes *)
  W(fun (asl,w as g) ->
    let lth = snd(find (fun (_,th) -> concl th =
      mk_eq(mk_comb(`LENGTH:byte list->num`,s2n_wcv_content),
            `98 + (HL:num->num) ha`)) asl) in
    let bth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),_),Comb(Const("bytes",_),
            Comb(Comb(Const(",",_),a),_)))),s)),_) ->
          s = sv && a = `p1:int64`
      | _ -> false) asl) in
    ASSUME_TAC(REWRITE_RULE[GSYM READ_BYTELIST_EQ_BYTES] (CONJ lth bth))) THEN
  W(fun (asl,w as g) ->
    let th = S2N_WCV_PREP_RULE g
     (["st",s2n_wcv_st; "data",`p1:int64`;
       "size",`word(98 + (HL:num->num) ha):int32`; "d",s2n_wcv_content;
       "ctx",s2n_wcv_ctx sv g; "alg",`val(halg:int32)`; "ready",`T`;
       "bs",s2n_wcv_absorbed; "ko",s2n_wcv_tuple] @
      s2n_wcv_alist k' s2n_wcv_common)
     (s2n_wcv_hsize_facts g @ s2n_wcv_nz_facts asl)
     (REWRITE_RULE[s2n_hash_state_gcc13_O2]
       (S2N_WCV_GROUP_RULE
          S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
    S2N_WCV_CALL_TAC s2n_wcv_lth s2n_wcv_ex k' th);;

(* ------------------------------------------------------------------------- *)
(* s2n_async_pkey_sign(conn, sig_alg, state, s2n_tls13_write_signature)      *)
(* through the heap: the blocks of h1 with the content in p1 (contp), the    *)
(* cursors after the algorithm; after it, the blocks with their contents as  *)
(* cont, and on success SIGN ... = sg and the vector as bytes.               *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_contp =
  mk_abs(`b:int64#num`,
    mk_cond(`b:int64#num = (p1,98 + (HL:num->num) ha)`,
            mk_comb(`num_of_bytelist`,s2n_wcv_content),
            `(cont:int64#num->num) b`));;

let S2N_WCV_WC2 = prove
 (`!(wc:int32) (bsize:int32).
     val wc + 2 <= val bsize ==> val(word_add wc (word 2)) = val wc + 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  UNDISCH_TAC `val(wc:int32) + 2 <= val(bsize:int32)` THEN ARITH_TAC);;

(* The blocks of the heap with the content at p1: those of h at their        *)
(* contents cont                                                             *)

let S2N_WCV_CONTP_TAC sv =
  W(fun (asl,w) ->
    let allth = snd(find (fun (_,th) -> aconv (concl th)
      (vsubst [sv,`s:armstate`]
       `ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
            ((live:H->(int64#num)list) h)`)) asl) in
    let nth = snd(find (fun (_,th) -> aconv (concl th)
      `ALL (\(q:int64,m:num). ~(q = p1)) ((live:H->(int64#num)list) h)`)
      asl) in
    let eth = MP (ISPECL [sv; `p1:int64`; `98 + (HL:num->num) ha`;
                          mk_comb(`num_of_bytelist`,s2n_wcv_content);
                          `cont:int64#num->num`;
                          `(live:H->(int64#num)list) h`] S2N_WCV_CONT_ALL)
                 nth in
    ASSUME_TAC(EQ_MP (SYM eth) allth));;

(* The X3 argument as word(pc + n)                                           *)

let S2N_WCV_X3_TAC sv =
  let x3 = mk_comb(`read X3:armstate->int64`,sv) in
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && lhs(concl th) = x3
    then CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC] THENC
                             DEPTH_CONV NUM_ADD_CONV)) th
    else th);;

(* The facts of the snapshot at the state sv, without the snapshot itself    *)
(* (the heap call makes its own)                                             *)

let S2N_WCV_SNAP_FACTS_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_alloc_snapshot(concl th) && rand(concl th) = sv));;

let S2N_WCV_AS_TAC k' =
  let sv = s2n_wcv_state (k' - 1) and sv' = s2n_wcv_state k' in
  S2N_WCV_WREGS_TAC sv THEN S2N_WCV_X3_TAC sv THEN
  S2N_WCV_PKV_FACT_TAC sv THEN
  S2N_WCV_SNAP_FACTS_TAC sv THEN S2N_WCV_CONTP_TAC sv THEN
  W(fun (asl,w as g) ->
    let rth = snd(find (fun (_,th) -> concl th =
                `val(wc:int32) + 2 <= val(bsize:int32)`) asl) in
    let vth = MATCH_MP S2N_WCV_WC2 rth in
    let th = S2N_WCV_PREP_RULE g
     (["st",s2n_wcv_st; "ctx",s2n_wcv_ctx sv g; "alg",`val(halg:int32)`;
       "bs",mk_icomb(mk_icomb(`APPEND:byte list->byte list->byte list`,
                              s2n_wcv_absorbed),s2n_wcv_content);
       "h",`h1:H`; "cont",s2n_wcv_contp; "p",`p2:int64`; "h1",`h2:H`;
       "wc",`word_add (wc:int32) (word 2)`;
       "hwm",`word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32`;
       "ko",`ko:num->K`] @ s2n_wcv_alist k' s2n_wcv_common)
     (vth :: s2n_wcv_nz_facts asl)
     (REWRITE_RULE[s2n_hash_state_gcc13_O2]
       S2N_ASYNC_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    S2N_WCV_SUB_TAC (s2n_wcv_ex,th) [] k') THEN
  (* the blocks of h at their contents, the snapshot *)
  W(fun (asl,w) ->
    try
      let allth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
            Comb(Comb(Const("read",_),_),s)),r))),l) ->
            s = sv' && is_cond r && l = `(live:H->(int64#num)list) h`
        | _ -> false) asl) in
      let nth = snd(find (fun (_,th) -> aconv (concl th)
        `ALL (\(q:int64,m:num). ~(q = p1)) ((live:H->(int64#num)list) h)`)
        asl) in
      let eth = MP (ISPECL [sv'; `p1:int64`; `98 + (HL:num->num) ha`;
                            mk_comb(`num_of_bytelist`,s2n_wcv_content);
                            `cont:int64#num->num`;
                            `(live:H->(int64#num)list) h`] S2N_WCV_CONT_ALL)
                   nth in
      ASSUME_TAC(EQ_MP eth (CONV_RULE(DEPTH_CONV BETA_CONV) allth)) THEN
      S2N_WCV_SNAPSHOT_TAC sv'
    with Failure _ -> ALL_TAC) THEN
  S2N_WCV_SPLIT_TAC sv' THEN
  TRY(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `sg:byte list`))) THEN
  (* the signature fits the stuffer *)
  TRY(SUBGOAL_THEN `(val(wc:int32) + 2) + 2 + LENGTH(sg:byte list) <=
                    val(bsize:int32)` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`LENGTH(sg:byte list) <= val((ksz:num->int32) k)`;
          `val(wc:int32) + 4 + val((ksz:num->int32) k) <= val(bsize:int32)`]
        THEN ARITH_TAC;
        ALL_TAC]) THEN
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
        check (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),s)),r)
            -> s = sv' && (match r with
                 Comb(Comb(Const("tls_vector",_),_),_) -> true
               | _ -> false)
        | _ -> false)));;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_free(us) through the heap: after a success of the content,    *)
(* the block p1 at the head of the live blocks of the heap; after a failure, *)
(* the fields named sd0 ... sf0, the block sd0 at the head if bit 0 sf0.     *)
(* ------------------------------------------------------------------------- *)

let s2n_wcv_heap_of asl =
  hd(mapfilter (fun (_,th) -> match concl th with
      Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),_),_)
        -> hh
    | _ -> fail()) asl);;

let S2N_WCV_BIT0_1 = prove
 (`bit 0 (word 1:byte) <=> T`,
  CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[]);;

let S2N_WCV_SF_TAC k' =
  let sv = s2n_wcv_state (k' - 1) in
  S2N_WCV_SNAP_FACTS_TAC sv THEN
  W(fun (asl,w as g) ->
    let heap = s2n_wcv_heap_of asl in
    let has t = exists (fun (_,th) -> concl th = t) asl in
    let lh p n = 
      MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                     `heap_repr:H->armstate->bool`;
                     `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                     `free:H->int64->H`; heap; sv; p; n;
                     `(live:H->(int64#num)list) h`] S2N_WCV_LIVE_HEAD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] in
    if has `bit 0 (g0:byte)` then
      (* the block p1 *)
      lh `p1:int64` `98 + (HL:num->num) ha` THEN
      W(fun (asl,w as g) ->
        let th = S2N_WCV_PREP_RULE g
         (["stuffer",s2n_wcv_us; "data",`p1:int64`;
           "size",`word(98 + (HL:num->num) ha):int32`;
           "allocated",`word(98 + (HL:num->num) ha):int32`; "g",`g0:byte`;
           "fl",`word 1:byte`; "h",heap;
           "h'",mk_comb(mk_comb(`free:H->int64->H`,heap),`p1:int64`)] @
          s2n_wcv_alist k' s2n_wcv_common)
         (S2N_WCV_BIT0_1 :: s2n_wcv_hsize_facts g @ s2n_wcv_nz_facts asl)
         S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
        S2N_WCV_SUB_TAC (s2n_wcv_ex,th) [] k')
    else
      let b0 = has `bit 0 (sf0:byte)` in
      let h' = if b0
               then mk_comb(mk_comb(`free:H->int64->H`,heap),`sd0:int64`)
               else heap in
      (if b0 then lh `sd0:int64` `val(sa0:int32)` else ALL_TAC) THEN
      W(fun (asl,w as g) ->
        let th = S2N_WCV_PREP_RULE g
         (["stuffer",s2n_wcv_us; "data",`sd0:int64`; "size",`ss0:int32`;
           "allocated",`sa0:int32`; "g",`sg0:byte`; "fl",`sf0:byte`;
           "h",heap; "h'",h'] @ s2n_wcv_alist k' s2n_wcv_common)
         (s2n_wcv_nz_facts asl)
         S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
        S2N_WCV_SUB_TAC (s2n_wcv_ex,th) [] k')) THEN
  S2N_WCV_SPLIT_TAC (s2n_wcv_state k') THEN
  (* the live blocks as a filter of themselves (a loop for rewriting) *)
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Var("live",_),_)),r) ->
        (match strip_comb r with
           Const("FILTER",_),_ -> true
         | _ -> false)
    | _ -> false)));;

(* ------------------------------------------------------------------------- *)
(* s2n_hash_free(state), with the initial relation of its context from the   *)
(* last fact about it                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_WCV_HF_TAC k' =
  let sv = s2n_wcv_state (k' - 1) in
  W(fun (asl,w as g) ->
    let r = s2n_wcv_ctx sv g in
    if r = `word 0:int64` ||
       exists (fun (_,th) -> concl th = mk_eq(r,`word 0:int64`)) asl
    then ALL_TAC
    else TRY(S2N_WCV_REL_AT_TAC sv r `0` `[]:byte list`)) THEN
  W(fun (asl,w as g) ->
    let th = S2N_WCV_PREP_RULE g
     (["st",s2n_wcv_st;
       "impl",s2n_wcv_value
         `read (memory :> bytes64(word_add stackpointer (word 88)))` sv g;
       "ctx",s2n_wcv_ctx sv g; "ko",s2n_wcv_tuple] @
      s2n_wcv_alist k' s2n_wcv_common)
     (s2n_wcv_nz_facts asl)
     (S2N_WCV_GROUP_RULE S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    S2N_WCV_CALL_TAC s2n_wcv_lth s2n_wcv_ex k' th);;

(* ------------------------------------------------------------------------- *)
(* The end of a path. The changes of AWS-LC's region compose to an           *)
(* evp_sign_frame at NULL and the workspace's context; on success the        *)
(* message is the algorithm and the vector, the cursors add up and the       *)
(* handshake hashes come from the carried fact.                              *)
(* ------------------------------------------------------------------------- *)

let rec S2N_WCV_SFC_TAC (asl,w as g) =
  let mn = rand w in
  if mn = `m:num` then MATCH_ACCEPT_TAC EVP_SIGN_FRAME_REFL g else
  let fth = snd(hd(s2n_wcv_frames_into mn asl)) in
  let mb = s2n_wcv_frame_source fth in
  let side =
    (DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (DISJ2_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC) in
  if s2n_wcv_is_frame "evp_md_ctx_frame" (concl fth) then
    let p = rand(rator(concl fth)) in
    (MATCH_MP_TAC S2N_WCV_SF_EVP THEN MAP_EVERY EXISTS_TAC [mb; p] THEN
     REPEAT CONJ_TAC THENL [S2N_WCV_SFC_TAC; ACCEPT_TAC fth; side]) g
  else if s2n_wcv_is_frame "s2n_handshake_hashes_frame_gcc13_O2" (concl fth)
  then
    (MATCH_MP_TAC S2N_WCV_SF_HFRAME THEN EXISTS_TAC mb THEN
     CONJ_TAC THENL [S2N_WCV_SFC_TAC; ACCEPT_TAC fth]) g
  else
    let q = rand(rator(concl fth)) in
    (MATCH_MP_TAC S2N_WCV_SF_SIGN THEN MAP_EVERY EXISTS_TAC [mb; q] THEN
     REPEAT CONJ_TAC THENL [S2N_WCV_SFC_TAC; ACCEPT_TAC fth; side]) g;;

let S2N_WCV_POST_TAC =
  (* a NULL data of the stuffer everywhere, as in the frame of the goal *)
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `bdata:int64 = word 0`))) THEN
  W(fun (asl,w) ->
    let sv = rand w in
    S2N_WCV_FINAL_STATE_TAC sv THEN
    W(fun (asl,w as g) ->
      let mf = s2n_wcv_value `read (memory :> bytes(ka:int64,kl:num))` sv g in
      let hv = s2n_wcv_heap_of asl in
      let success = exists (fun (_,th) -> concl th =
        vsubst [sv,`s:armstate`] `read X0 s = word 0`) asl in
      let result_tac =
        if not success then
          DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC
        else
          DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          let sth = snd(find (fun (_,th) -> match concl th with
              Comb(Comb(Const("=",_),l),Var("sg",_)) ->
                (match strip_comb l with
                   Var("SIGN",_),[_;_;_] -> true
                 | _ -> false)
            | _ -> false) asl) in
          let rnd = rand(lhs(concl sth)) in
          let rth = snd(find (fun (_,th) -> concl th =
                      `val(wc:int32) + 2 <= val(bsize:int32)`) asl) in
          let cth = MATCH_MP S2N_WCV_CURSORS rth in
          EXISTS_TAC `sg:byte list` THEN EXISTS_TAC rnd THEN
          REPEAT CONJ_TAC THENL
           [ACCEPT_TAC(SYM sth);
            FIRST_ASSUM ACCEPT_TAC;
            ASM_REWRITE_TAC[cth];
            ASM_REWRITE_TAC[cth];
            REWRITE_TAC[tls_certificate_verify] THEN
            MATCH_MP_TAC S2N_WCV_JOIN THEN REWRITE_TAC[S2N_WCV_ADD2] THEN
            ASM_REWRITE_TAC[LENGTH_TLS_VECTOR];
            W(fun (asl,w) ->
              let cth = snd(find (s2n_wcv_is_hh_carry o concl o snd) asl) in
              MATCH_MP_TAC cth THEN ASM_REWRITE_TAC[] THEN
              S2N_WCV_KEEP_TAC)] in
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY EXISTS_TAC [mf; hv] THEN
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             REFL_TAC;
             W(fun (_,w) ->
               if s2n_wcv_is_frame "evp_sign_frame" w then S2N_WCV_SFC_TAC
               else if is_disj w then result_tac
               else NO_TAC)]));;

(* ------------------------------------------------------------------------- *)
(* The facts of the statement that the simulation uses in a reduced form:    *)
(* the room for the algorithm and the signature, the digest sizes, the       *)
(* address of the hash table not NULL.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_WCV_FACTS_TAC =
  S2N_WCV_HL_TAC THEN
  SUBGOAL_THEN
   `val(wc:int32) + 2 <= val(bsize:int32) /\
    ~(val bsize < val wc + 2) /\
    ~(val bsize < (val wc + 2) + 2 + val((ksz:num->int32) k))`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `val(wc:int32) + 4 + val((ksz:num->int32) k) <= val(bsize:int32)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC S2N_WCV_EVP_HASH_NZ THEN ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let s2n_wcv_handlers =
  [layout "s2n_stuffer_write_uint16", S2N_WCV_WU_TAC;
   layout "s2n_hash_new", S2N_WCV_HN_TAC;
   layout "s2n_hash_init", S2N_WCV_HI_TAC;
   layout "s2n_pkey_init_hash", S2N_WCV_IH_TAC;
   layout "s2n_tls13_generate_unsigned_cert_verify_content", S2N_WCV_GC_TAC;
   layout "s2n_hash_update", S2N_WCV_HU_TAC;
   layout "s2n_async_pkey_sign", S2N_WCV_AS_TAC;
   layout "s2n_stuffer_free", S2N_WCV_SF_TAC;
   layout "s2n_hash_free", S2N_WCV_HF_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_WCV_PRE_TAC THEN S2N_WCV_FACTS_TAC THEN S2N_WCV_INIT_TAC THEN
  S2N_WCV_S0_TAC THEN S2N_WCV_GO_TAC s2n_wcv_handlers THEN
  S2N_WCV_POST_TAC);;
