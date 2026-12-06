(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_CN_WIPE_FRESH_STMT of s2n_connection_new_spec.ml:            *)
(* s2n_connection_wipe(conn) for the connection as s2n_connection_new has    *)
(* made it (see s2n_connection_wipe_spec.ml for what the function does).     *)
(*                                                                           *)
(* The proof follows the code in one pass (345 instructions on the path that *)
(* succeeds) and closes the paths that fail as they arise: a callee that     *)
(* fails (the result -1 or an allocation that returns NULL) leads to one of  *)
(* the error exits of the function, which returns -1 (S2N_CW_ERRS_TAC and    *)
(* S2N_CW_ERR_PATH_TAC). The stages, each a tactic that leaves the path that *)
(* succeeds as its only goal:                                                *)
(*                                                                           *)
(*  - S2N_CW_A0_TAC: the hypotheses as assumptions, the stack pointer moved  *)
(*    by the 1664 bytes of the frame and the window of the callees, the      *)
(*    blocks p1 and p2 with their contents frozen, the ties of the decoders; *)
(*  - S2N_CW_A1_TAC: the prologue, s2n_handshake_hashes_wipe, s2n_prf_wipe;  *)
(*  - S2N_CW_A2_TAC and S2N_CW_A3_TAC: the two calls of s2n_crypto_          *)
(*    parameters_new (the keeping variant of its statement), each with the   *)
(*    cases of its result (an allocation that fails, or a new block);        *)
(*  - S2N_CW_A4_TAC: s2n_connection_wipe_keys on the connection without     *)
(*    keys; S2N_CW_B0_TAC to S2N_CW_B4_TAC: the wipes of the stuffers and of *)
(*    the raw ClientHello blob, the frees of two stuffers, the PSK           *)
(*    parameters, the async offload operation and the test of the managed    *)
(*    I/O bits; S2N_CW_B5_TAC: the nine calls of s2n_free (no block is       *)
(*    allocated); S2N_CW_B5B_TAC, S2N_CW_B6_TAC, S2N_CW_B7_TAC: the resize   *)
(*    of handshake.io (a new block p3 of 17413 bytes), s2n_free of the raw   *)
(*    message blob and the resizes of buffer_in and out to 0;                *)
(*  - S2N_CW_C1_TAC: the six stuffers saved on the stack by s2n_ensure_      *)
(*    memmove_trace; S2N_CW_C1B_TAC: the saved configuration is not NULL     *)
(*    (otherwise an error is reported); S2N_CW_D1_TAC: memset of the 4280    *)
(*    bytes of the connection, the stores of the mode and the two fields and *)
(*    the call of s2n_connection_set_config; S2N_CW_C2_TAC: the six stuffers *)
(*    restored; S2N_CW_D2_TAC: the stuffer in made growable, the pointers    *)
(*    put back and s2n_psk_parameters_init; S2N_CW_D3_TAC: s2n_handshake_    *)
(*    require_all_hashes, the protocol version bytes and the epilogue.       *)
(*                                                                           *)
(* The allocator is the abstract one of utils/alloc_contract.ml. The blocks  *)
(* that the function allocates are new live blocks (cp1 and cp2 of 952       *)
(* bytes, p3 of 17413 bytes) whose contents are named by ABBREV_TAC (cv1,    *)
(* cv2, cv3); the contents function of the live blocks along the path is     *)
(* the update s2n_cw_upd of cont at p1, p2 (wiped by the callees), cp1, cp2  *)
(* and p3, and the snapshot of the allocator (alloc_snapshot) is carried     *)
(* across the calls that do not use the heap. The function never uses the    *)
(* result of s2n_connection_set_config (whose statement is weakened to its   *)
(* return in S2N_CW_SC0_TH), and reads three bytes through the GOT slots of  *)
(* data symbols that the statement does not fix (they are named by ghost     *)
(* facts, S2N_CW_GOT_TAC). The statement S2N_CN_WIPE_FRESH_STMT is proved    *)
(* under the contracts of its callees: the hypotheses that remain are the    *)
(* assumed specs of the callees listed in s2n_connection_wipe_spec.ml.       *)
(*                                                                           *)
(* The contract of EVP_PKEY_free has its own other-decoder kko, apart from   *)
(* the ko of the digest contracts: the statement as first committed gave     *)
(* both one ko, tied to kv, and so could hold only in a library with no key  *)
(* object (EVP_PKEY_free of a live key changes kv and keeps ko). The call of *)
(* s2n_connection_wipe_keys passes kko as its ko (S2N_CW_WK_TAC), with the   *)
(* ties of kko (S2N_CW_WK_TIES_TAC): the proof uses the contract of          *)
(* EVP_PKEY_free only there, on a connection with no keys.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CW_EX =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_wipe"; "plt_tls_get_addr";
                         "plt_memset"];;

let S2N_CW_LEN = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;

let s2n_cw_upd = new_definition
 `s2n_cw_upd (cont:int64#num->num) (bk:int64#num) (v:num) (b:int64#num) =
    if b = bk then v else cont b`;;

let S2N_CW_CONT_HEAD = prove
 (`!(p:int64) k n. k <= n /\ n <= 2 EXP 64 ==> contained (p,k) (p,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC);;

let S2N_CW_CONT_OFF = prove
 (`!(p:int64) i k n.
     i + k <= n /\ n < 2 EXP 64
     ==> contained (word_add p (word i),k) (p,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add p x) p:int64 = x`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The live blocks of the allocator: their pairwise facts.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_MODEL_PAIRWISE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H) s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> PAIRWISE nonoverlapping (live h) /\
         PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h)`,
  REWRITE_TAC[allocator_model] THEN MESON_TAC[]);;

let S2N_CW_NONOV_SYM = prove
 (`!a b:int64#num. nonoverlapping a b <=> nonoverlapping b a`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_CW_PAIRWISE_NONOV = prove
 (`!(l:(int64#num)list) x y.
     PAIRWISE nonoverlapping l /\ MEM x l /\ MEM y l /\ ~(x = y)
     ==> nonoverlapping x y`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN
  REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:int64#num`; `y:int64#num`] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `forall x. MEM x (t:(int64#num)list) ==>
                                       nonoverlapping (h:int64#num) x`)
              (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[S2N_CW_NONOV_SYM] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `forall x. MEM x (t:(int64#num)list) ==>
                                       nonoverlapping (h:int64#num) x`)
              (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `forall x y. PAIRWISE nonoverlapping
                                          (t:(int64#num)list) /\ MEM x t /\
                                          MEM y t /\ ~(x = y)
                                          ==> nonoverlapping x y`)
              (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[]]);;


let S2N_CW_PAIRWISE_ADDR = prove
 (`!(l:(int64#num)list) p m q n.
     PAIRWISE (\(p,m) (q,n). ~(p = q)) l /\ MEM (p,m) l /\ MEM (q,n) l /\
     p = q ==> m = n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN
  REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `m:num`; `q:int64`; `n:num`] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_CW_BLOCK_BOUND = prove
 (`!(p:int64) n.
     nonoverlapping (p,n) (word 0:int64,1) ==> val p + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_IMP] THEN
  MAP_EVERY EXISTS_TAC [`2 EXP 64 - val(p:int64)`; `0`] THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  SUBGOAL_THEN `val(p:int64) + (2 EXP 64 - val p) = 2 EXP 64` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_CW_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

(* The blocks other than those at a and b are apart from a block at a or b   *)

let S2N_CW_REST_NONOV = prove
 (`!(l:(int64#num)list) p n a b.
     PAIRWISE nonoverlapping l /\ MEM (p,n) l /\ (p = a \/ p = b)
     ==> ALL (nonoverlapping (p,n))
             (FILTER (\(q,m). ~(q = a) /\ ~(q = b)) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  X_GEN_TAC `y:int64#num` THEN
  STRUCT_CASES_TAC (ISPEC `y:int64#num` PAIR_SURJECTIVE) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_CW_PAIRWISE_NONOV THEN EXISTS_TAC `l:(int64#num)list` THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]);;

(* The contents of the live blocks l with those of two of them, at p1 (560  *)
(* bytes) and p2 (496 bytes), set to v1 and v2, from those of the others.   *)

let S2N_CW_CONT2 = prove
 (`!(cont:int64#num->num) (l:(int64#num)list) p1 p2 v1 v2 (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = cont blk)
         (FILTER (\(q,m). ~(q = p1) /\ ~(q = p2)) l) /\
     PAIRWISE (\(p,m) (q,n). ~(p = q)) l /\
     MEM (p1,560) l /\ MEM (p2,496) l /\
     read (memory :> bytes(p1,560)) s = v1 /\
     read (memory :> bytes(p2,496)) s = v2
     ==> ALL (\blk. read (memory :> bytes blk) s =
                    s2n_cw_upd (s2n_cw_upd cont (p1,560) v1) (p2,496) v2
                      blk) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `n:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),_),_) -> true | _ -> false)) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_cw_upd; PAIR_EQ] THEN
  ASM_CASES_TAC `q = p2:int64` THENL
   [SUBGOAL_THEN `n = 496` ASSUME_TAC THENL
     [MP_TAC(SPECL [`l:(int64#num)list`; `q:int64`; `n:num`; `p2:int64`;
                    `496`] S2N_CW_PAIRWISE_ADDR) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `q = p1:int64` THENL
     [SUBGOAL_THEN `n = 560` ASSUME_TAC THENL
       [MP_TAC(SPECL [`l:(int64#num)list`; `q:int64`; `n:num`; `p1:int64`;
                      `560`] S2N_CW_PAIRWISE_ADDR) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* A write inside a live block that is apart from the blocks of a snapshot   *)
(* keeps the snapshot.                                                       *)

let S2N_CW_SNAP_FIN_TAC =
  SUBGOAL_THEN `nonoverlapping (a:int64,k:num) (x:int64,1)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(p:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];;

let S2N_CW_SNAPSHOT_SUB = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont a k p n.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks /\
     MEM (p,n) (live h) /\ contained (a,k) (p,n) /\
     ALL (nonoverlapping (p,n)) blocks
     ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                ASSIGNS (memory :> bytes(a,k)) s s'
                ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THENL
   [SUBGOAL_THEN `nonoverlapping (x:int64,1) (p:int64,n:num)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
        check (fun th -> concl th =
          `ALL (nonoverlapping (x:int64,1)) (live (h:H))`)) THEN
      DISCH_THEN(MP_TAC o SPEC `(p:int64,n:num)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN S2N_CW_SNAP_FIN_TAC;
    SUBGOAL_THEN `nonoverlapping (x:int64,1) (p:int64,n:num)` ASSUME_TAC THENL
     [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `blocks:(int64#num)list` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN S2N_CW_SNAP_FIN_TAC]);;

(* HMAC states and hashes move between the memory states s and s' with the *)
(* same bytes of their blocks and the relations kept in AWS-LC (copies of    *)
(* the lemmas of s2n_connection_new_proof.ml, with the prefix of this file). *)

let S2N_CW_SUBREAD = prove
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

let S2N_CW_READ_AS_BYTES = prove
 (`(!(x:int64) s. read (memory :> bytes64 x) s =
                  word(read (memory :> bytes(x,8)) s)) /\
   (!(x:int64) s. read (memory :> bytes32 x) s =
                  word(read (memory :> bytes(x,4)) s)) /\
   (!(x:int64) s. read (memory :> bytes16 x) s =
                  word(read (memory :> bytes(x,2)) s)) /\
   (!(x:int64) s. read (memory :> bytes8 x) s =
                  word(read (memory :> bytes(x,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

let S2N_CW_HMAC_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s s'.
     read (memory :> bytes(st,240)) s = read (memory :> bytes(st,240)) s'
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 240
          ==> read (memory :> bytes(word_add st (word k),l)) s =
              read (memory :> bytes(word_add st (word k),l)) s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CW_SUBREAD THEN
    EXISTS_TAC `240` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD_0; ARITH] o
    SPECL [`0`; `4`]) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[S2N_CW_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CW_HASH_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs
    s s'.
     read (memory :> bytes(st,40)) s = read (memory :> bytes(st,40)) s'
     ==> (s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s <=>
          s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 40
          ==> read (memory :> bytes(word_add st (word k),l)) s =
              read (memory :> bytes(word_add st (word k),l)) s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CW_SUBREAD THEN
    EXISTS_TAC `40` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD_0; ARITH] o
    SPECL [`0`; `8`]) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[S2N_CW_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CW_HASH_MDR = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' st ctx alg ready bs
    s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     (!a bs. mdr m ctx a bs ==> mdr m' ctx a bs)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_CW_CTXS_MDR = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m m' st c1 c2 c3 c4 s.
     s2n_hmac_ctxs_gcc13_O2 pc mdr m st c1 c2 c3 c4 s /\
     (!q a bs. MEM q [c1;c2;c3;c4] /\ mdr m q a bs ==> mdr m' q a bs)
     ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m' st c1 c2 c3 c4 s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2; MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_CW_HMAC_MDR = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m m' st c1 c2 c3 c4 alg
    key msg s.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st c1 c2 c3 c4 alg key msg s /\
     (!q a bs. MEM q [c1;c2;c3;c4] /\ mdr m q a bs ==> mdr m' q a bs)
     ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m' st c1 c2 c3 c4 alg key msg s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC S2N_CW_CTXS_MDR THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(EXISTS_TAC `r:bool`) THEN
  MATCH_MP_TAC S2N_CW_HASH_MDR THEN EXISTS_TAC `m:num` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN REWRITE_TAC[MEM] THEN MESON_TAC[]));;

let S2N_CW_HMAC_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m m' st c1 c2 c3 c4 alg
    key msg s s'.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st c1 c2 c3 c4 alg key msg s /\
     read (memory :> bytes(st,240)) s' = read (memory :> bytes(st,240)) s /\
     (!q a bs. MEM q [c1;c2;c3;c4] /\ mdr m q a bs ==> mdr m' q a bs)
     ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m' st c1 c2 c3 c4 alg key msg
           s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CW_HMAC_MDR THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CW_HMAC_FRAME) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]));;

let S2N_CW_HASH_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' st ctx alg ready bs
    s s'.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     read (memory :> bytes(st,40)) s' = read (memory :> bytes(st,40)) s /\
     (!a bs. mdr m ctx a bs ==> mdr m' ctx a bs)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CW_HASH_MDR THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CW_HASH_FRAME) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]));;

let S2N_CW_HASHES_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' hs ctx bss wa wr s s'.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
     read (memory :> bytes(hs,496)) s' = read (memory :> bytes(hs,496)) s /\
     (!i a bs. i <= 7 /\ mdr m (ctx i) a bs ==> mdr m' (ctx i) a bs)
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx bss wa wr s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!k. k + 40 <= 496
        ==> read (memory :> bytes(word_add hs (word k),40)) s' =
            read (memory :> bytes(word_add hs (word k),40)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CW_SUBREAD THEN
    EXISTS_TAC `496` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_CW_HASH_MOVE THEN
  EXISTS_TAC `m:num` THEN EXISTS_TAC `s:armstate` THEN
  ASM_SIMP_TAC[ARITH] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th ORELSE
    (MP_TAC th THEN ASM_SIMP_TAC[ARITH] THEN NO_TAC)) THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CW_FRESH_NOTMEM = prove
 (`!(mdr:num->int64->num->byte list->bool) m ctx c.
     (!i a bs. i <= 7 ==> ~mdr m (ctx i) a bs) /\ mdr m c 0 []
     ==> ~MEM c (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`,
  REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; MEM] THEN
  MESON_TAC[ARITH_RULE `0 <= 7 /\ 1 <= 7 /\ 2 <= 7 /\ 3 <= 7 /\ 4 <= 7 /\
                        5 <= 7 /\ 6 <= 7 /\ 7 <= 7`]);;

let S2N_CW_OR3_MEM = prove
 (`!(a:A) x y z. a = x \/ a = y \/ a = z <=> MEM a [x;y;z]`,
  REWRITE_TAC[MEM]);;

(* The HMAC state of the algorithm 0 depends on the AWS-LC state only        *)
(* through the relation (0,[]) of its four contexts.                         *)

let S2N_CW_HMAC_MDR0 = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m m' st c1 c2 c3 c4 key
    msg s.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st c1 c2 c3 c4 0 key msg s /\
     (!q. MEM q [c1;c2;c3;c4] /\ mdr m q 0 [] ==> mdr m' q 0 [])
     ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m' st c1 c2 c3 c4 0 key msg s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[MEM; AND_CLAUSES; NOT_CLAUSES] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun c ->
    SUBGOAL_THEN (subst [c,`c:int64`]
      `(mdr:num->int64->num->byte list->bool) m' c 0 []`) ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC c o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC])
   [`c1:int64`; `c2:int64`; `c3:int64`; `c4:int64`] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_CW_HMAC_MOVE0 = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m m' st c1 c2 c3 c4 key
    msg s s'.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st c1 c2 c3 c4 0 key msg s /\
     read (memory :> bytes(st,240)) s' = read (memory :> bytes(st,240)) s /\
     (!q. MEM q [c1;c2;c3;c4] /\ mdr m q 0 [] ==> mdr m' q 0 [])
     ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m' st c1 c2 c3 c4 0 key msg s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CW_HMAC_MDR0 THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CW_HMAC_FRAME) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]));;

(* A range inside a block of the owned regions is in them too                *)

let S2N_CW_EX_SUB = prove
 (`!(regions:(int64#num)list) a k p n.
     EX (contained (p,n)) regions /\ contained (a,k) (p,n)
     ==> EX (contained (a,k)) regions`,
  REWRITE_TAC[GSYM EX_MEM] THEN MESON_TAC[CONTAINED_TRANS; PAIR;
                                           FORALL_PAIR_THM]);;

(* Contexts have the relation (0,[]) in the state of a handshake hash; and   *)
(* after the wipe of the hashes every context keeps its relation (0,[]).     *)

let S2N_CW_HASH_REL0 = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s
     ==> mdr m ctx 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with Comb(Comb(Const("=",_),_),_) -> false
                      | _ -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

let S2N_CW_HH_REL0 = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' hs ctx
    bss wa wr s.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx bss wa wr s /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
       (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m'
     ==> !q. mdr m q 0 [] ==> mdr m' q 0 []`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN STRIP_TAC THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      try ASSUME_TAC(MATCH_MP S2N_CW_HASH_REL0 th) with Failure _ -> ALL_TAC)
      ths) THEN
  X_GEN_TAC `q:int64` THEN DISCH_TAC THEN
  ASM_CASES_TAC `MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`)) THEN
    REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; MEM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m'`)
          (concl th))) THEN
    REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPECL [`q:int64`; `0`; `[]:byte list`]) THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_connection_free_proof.ml (copies of the helpers there, with the *)
(* prefix of this file).                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_FRAME_SPLIT_CONV =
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

let S2N_CW_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_CW_FRAME_SPLIT_CONV tm in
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

let S2N_CW_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_CW_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_CW_STACK_BOUND = prove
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

let S2N_CW_STACK_NORM_CONV =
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

let S2N_CW_SNAPSHOT_TAC sv =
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

let S2N_CW_SIDE_TAC =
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
   (ASM_SIMP_TAC[ALL] THEN NO_TAC) ORELSE
   (DISCH_TAC THEN ASM_SIMP_TAC[ALL] THEN NO_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* ------------------------------------------------------------------------- *)
(* Frames: a store of a word is a store of its bytes                         *)
(* (S2N_CW_ASSIGNS_MEMORY_BYTES), so that MAYCHANGE_REGIONS_SUBSUMED         *)
(* applies; S2N_CW_SUBSUMED_TAC and S2N_CW_REBASE_TAC are                    *)
(* ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC of utils/alloc_call.ml with that  *)
(* case; then the snapshot of the allocator across the stores of the         *)
(* function and the calls (S2N_CW_SUB_TAC: the call of the function of       *)
(* subth after the bl at step n - 1, with the arguments ilist of subth, in   *)
(* which s is the state before the call; unlike the original, the addresses  *)
(* in the callee's precondition and postcondition are normalized).           *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_ASSIGNS_COMPOSE_EQ = prove
 (`!(c:(A,B)component) (d1:(B,C)component) (d2:(B,D)component).
     ASSIGNS d1 = ASSIGNS d2 ==> ASSIGNS (c :> d1) = ASSIGNS (c :> d2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`s:A`; `s':A`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:C` (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s`;
      `write (d1:(B,C)component) y (read (c:(A,B)component) s)`]);
    DISCH_THEN(X_CHOOSE_THEN `y:D` (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s`;
      `write (d2:(B,D)component) (y:D) (read (c:(A,B)component) s)`])] THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_CW_ASSIGNS_MEMORY_BYTES = prove
 (`(!a:int64. ASSIGNS (memory :> bytes64 a) =
              ASSIGNS (memory :> bytes(a,8))) /\
   (!a:int64. ASSIGNS (memory :> bytes32 a) =
              ASSIGNS (memory :> bytes(a,4))) /\
   (!a:int64. ASSIGNS (memory :> bytes128 a) =
              ASSIGNS (memory :> bytes(a,16)))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_CW_ASSIGNS_COMPOSE_EQ THEN
  REWRITE_TAC[ASSIGNS_BYTES64; ASSIGNS_BYTES32; ASSIGNS_BYTES128]);;

let S2N_CW_SUBSUMED_LEAF_TAC =
  ALLOC_SUBSUMED_LEAF_TAC ORELSE
  (GEN_REWRITE_TAC LAND_CONV [S2N_CW_ASSIGNS_MEMORY_BYTES] THEN
   ALLOC_SUBSUMED_LEAF_TAC);;

let S2N_CW_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CW_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CW_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CW_SUBSUMED_TAC idem_th) in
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

let S2N_CW_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let th1 = INSTANTIATE (term_match [] pat snap) th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let model_args = snd(strip_comb(concl model_th)) in
    let snap_args = snd(strip_comb snap) in
    let th_sub = SPECL (model_args @ [el 1 snap_args; el 2 snap_args;
                                      el 3 snap_args]) S2N_CW_SNAPSHOT_SUB in
    let live_h = mk_comb(el 3 model_args,el 1 snap_args) in
    let cands = mapfilter (fun (_,th) -> match concl th with
        Comb(Comb(Const("MEM",_),pn),l) when l = live_h -> dest_pair pn
      | _ -> fail()) asl in
    let sub_leaf_tac (a,k) (p,n) =
      MATCH_MP_TAC (SPECL [a;k;p;n] th_sub) THEN
      CONJ_TAC THENL [ACCEPT_TAC model_th; ALL_TAC] THEN
      CONJ_TAC THENL [ACCEPT_TAC blocks_th; ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [FIRST [MATCH_MP_TAC S2N_CW_CONT_HEAD THEN
               CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
               MATCH_MP_TAC S2N_CW_CONT_OFF THEN
               CONV_TAC NUM_REDUCE_CONV THEN NO_TAC];
        ALL_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC in
    let mem_leaf_tac_for rg =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      FIRST (map (sub_leaf_tac (dest_pair rg)) cands) in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_leaf_tac_for rg
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC;
                                     mem_leaf_tac_for rg]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_CW_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_CW_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_CW_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_CW_FINAL_STATE_TAC sv =
  S2N_CW_IDEMPOT_TAC THEN
  S2N_CW_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CW_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_CW_SUB_HOOK_TAC (pre:tactic) (execth,subth) =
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
    S2N_CW_IDEMPOT_TAC THEN
    S2N_CW_SNAPSHOT_UPDATE_TAC sv THEN pre THEN
    W(fun (asl,w) ->
      let is_live_eq th =
        is_eq(concl th) &&
        (match lhs(concl th) with
           Comb(Var("live",_),_) -> true | _ -> false) in
      let th1 = REWRITE_RULE
                 (filter (fun th -> not(is_contract th) &&
                                    not(is_live_eq th)) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_CW_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_CW_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(RATOR_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CW_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_CW_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_CW_SUB_TAC = S2N_CW_SUB_HOOK_TAC ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the addresses relative   *)
(* to registers normalized in the precondition and postcondition but not in  *)
(* the frame, so that the stack region keeps the form that the frame of the  *)
(* caller contains (ALLOC_CONTAINED_TAC); copied from                        *)
(* s2n_connection_wipe_all_keyshares_proof.ml, with the stack window of the  *)
(* callee put in one of the forms that ALLOC_CONTAINED_TAC accepts first     *)
(* (S2N_CW_WSUB_CONV, S2N_CW_STACK_NORM_CONV).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_WSUB_CONV tm =
  match tm with
    Comb(Comb(Const("word_sub",_),Comb(Comb(Const("word_add",_),x),
         Comb(Const("word",_),a))),Comb(Const("word",_),b))
      when is_numeral a && is_numeral b &&
           dest_numeral b <=/ dest_numeral a ->
      let c = mk_numeral(dest_numeral a -/ dest_numeral b) in
      let tm' = mk_binop `word_add:int64->int64->int64` x
                  (mk_comb(`word:num->int64`,c)) in
      prove(mk_eq(tm,tm'),CONV_TAC WORD_RULE)
  | _ -> failwith "S2N_CW_WSUB_CONV";;

let S2N_CW_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      CONV_RULE(ONCE_DEPTH_CONV S2N_CW_STACK_NORM_CONV)
       (CONV_RULE(ONCE_DEPTH_CONV S2N_CW_WSUB_CONV) (SPECL ilist subth)) in
    ASSUM_LIST(fun ths ->
      MP_TAC(REWRITE_RULE[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES]
        (REWRITE_RULE(ths @ [C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                     MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                     MODIFIABLE_UPPER_SIMD_REGS; fst execth])
          (TWEAK_PC_OFFSET subth_specl)))) THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
       (ASM_REWRITE_TAC[] THEN NO_TAC));
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(RATOR_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_CW_SIM_TAC: could not discharge the precondition"));;

(* ------------------------------------------------------------------------- *)
(* Bytes of a range inside a larger one.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_BYTES_SUB = prove
 (`!(a:int64) n k l s s'.
     k + l <= n /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(word_add a (word k),l)) s' =
         read (memory :> bytes(word_add a (word k),l)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t:armstate. read (memory :> bytes(word_add a (word k),l)) t =
                read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k) MOD
                2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CW_SAME_PREFIX = prove
 (`!(a:int64) n m c s s'.
     read (memory :> bytes(a,n)) s' = c /\
     read (memory :> bytes(a,n)) s = c /\ m <= n
     ==> read (memory :> bytes(a,m)) s' = read (memory :> bytes(a,m)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`; `m:num`] S2N_CW_BYTES_SUB) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Zero bytes (copies of the lemmas of s2n_prf_new_proof.ml).                *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_ZERO_SUB = prove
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

let S2N_CW_ZERO_WORDS = prove
 (`(!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 2 <= n
      ==> read (memory :> bytes16(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s = word 0)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CW_ZERO_SUB) THEN
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Values of components at a state, and the 32-bit argument registers W1 and *)
(* W2 from X1 and X2 at the state sv (as in s2n_connection_free_proof.ml).   *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_VALUE asl c sv =
  let l = mk_comb(c,sv) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_CW_STATE k = mk_var("s"^string_of_int(k-1),`:armstate`);;

let S2N_CW_WREG_TAC pat xreg sv =
  W(fun (asl,_) ->
    let x = S2N_CW_VALUE asl xreg sv in
    let tm = vsubst [sv,`s:armstate`; x,`x:int64`] pat in
    SUBGOAL_THEN tm (ASSUME_TAC o CONV_RULE(RAND_CONV WORD_REDUCE_CONV))
    THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32];
      ALL_TAC]);;

let S2N_CW_W1_TAC = S2N_CW_WREG_TAC `read W1 s = word_zx (x:int64):int32`
                                    `read X1`;;

let S2N_CW_W2_TAC = S2N_CW_WREG_TAC `read W2 s = word_zx (x:int64):int32`
                                    `read X2`;;


let S2N_CW_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CW_NZ_TAC conn ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [conn; `4280`; mk_small_numeral k] S2N_CW_NZ) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC) ks;;


let S2N_CW_CONTAINED_ALL = prove
 (`!(x:int64#num) z l.
     contained x z /\ ALL (nonoverlapping z) l ==> ALL (nonoverlapping x) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `z:int64#num` THEN
  ASM_SIMP_TAC[] THEN
  SUBST1_TAC(SYM(ISPEC `r:int64#num` PAIR)) THEN
  SUBST1_TAC(SYM(ISPEC `z:int64#num` PAIR)) THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[]);;

(* The fields of a blob from its 24 bytes (as in s2n_connection_free_proof)  *)

let S2N_CW_BLOB_FIELDS = prove
 (`!(a:int64) v s.
     read (memory :> bytes(a,24)) s = v
     ==> read (memory :> bytes64 a) s = s2n_blobv_data v /\
         read (memory :> bytes32(word_add a (word 8))) s = s2n_blobv_size v /\
         read (memory :> bytes32(word_add a (word 12))) s =
         s2n_blobv_alloc v /\
         read (memory :> bytes8(word_add a (word 16))) s = s2n_blobv_flags v`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_blobv_data; s2n_blobv_size; s2n_blobv_alloc;
              s2n_blobv_flags] THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8) /\
                          2 EXP 96 = 2 EXP (8 * 12) /\
                          2 EXP 128 = 2 EXP (8 * 16) /\
                          2 EXP 32 = 2 EXP (8 * 4) /\
                          2 EXP 8 = 2 EXP (8 * 1)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CW_FLAGS_BIT = prove
 (`!(a:int64) s f.
     read (memory :> bytes8 a) s = f /\ ~bit 0 (read (memory :> bytes8 a) s)
     ==> ~bit 0 f`,
  MESON_TAC[]);;

let S2N_CW_VAL4280 = prove
 (`val(word 4280:int32) = 4280`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;


(* The contents of the live blocks with the contents v of a block (p,n)      *)


let S2N_CW_ALL_UPD = prove
 (`!(cont:int64#num->num) p n v l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = cont blk) l /\
     ALL (\(q,m). ~(q = p)) l
     ==> ALL (\blk. read (memory :> bytes blk) s = s2n_cw_upd cont (p,n) v blk)
             l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_cw_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_CW_UPD_BACK = prove
 (`!(cont:int64#num->num) p n v l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = s2n_cw_upd cont (p,n) v blk)
         l /\
     ALL (\(q,m). ~(q = p)) l
     ==> ALL (\blk. read (memory :> bytes blk) s = cont blk) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_cw_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_CW_UPD_SPLIT = prove
 (`!(cont:int64#num->num) p n v l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = s2n_cw_upd cont (p,n) v blk)
         (CONS (p,n) l) /\
     ALL (\(q,m). ~(q = p)) l
     ==> read (memory :> bytes(p,n)) s = v /\
         ALL (\blk. read (memory :> bytes blk) s = cont blk) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
    REWRITE_TAC[s2n_cw_upd];
    MATCH_MP_TAC S2N_CW_UPD_BACK THEN
    MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`; `v:num`] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_CW_ALL_UPD2 = prove
 (`!(cont:int64#num->num) p1 n1 v1 p2 n2 v2 l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = cont blk) l /\
     ALL (\(q,m). ~(q = p1)) l /\ ALL (\(q,m). ~(q = p2)) l /\
     read (memory :> bytes(p1,n1)) s = v1 /\
     read (memory :> bytes(p2,n2)) s = v2 /\ ~(p1 = p2)
     ==> ALL (\blk. read (memory :> bytes blk) s =
                    s2n_cw_upd (s2n_cw_upd cont (p1,n1) v1) (p2,n2) v2 blk)
             (CONS (p2,n2) (CONS (p1,n1) l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; MEM] THEN
  REWRITE_TAC[s2n_cw_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_CW_WIPE_CONT = prove
 (`!(cont:int64#num->num) (p1:int64) (p2:int64) v1 v2 l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s =
                s2n_cw_upd (s2n_cw_upd cont (p1,560) v1) (p2,496) v2 blk)
         (FILTER (\(q,n). ~(q = p1) /\ ~(q = p2))
                 (CONS (p2,496) (CONS (p1,560) l))) /\
     ALL (\(q,m). ~(q = p1)) l /\ ALL (\(q,m). ~(q = p2)) l
     ==> ALL (\blk. read (memory :> bytes blk) s = cont blk) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM; MEM] THEN
  REWRITE_TAC[s2n_cw_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The preparation: the variables before the stack pointer, the stack        *)
(* pointer moved by 1664 (the frame of 432 bytes and the window of 1232 of   *)
(* the callees), the hypotheses as assumptions.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_INTRO_TAC =
  let vs = fst(strip_forall S2N_CN_WIPE_FRESH_STMT) in
  let rec split l = match l with
      [] -> [],[]
    | v::t -> if fst(dest_var v) = "stackpointer" then [],l
              else let a,b = split t in v::a,b in
  let pre,post = split vs in
  let is_allpairs th = match concl th with
      Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),_) -> true | _ -> false in
  MAP_EVERY X_GEN_TAC pre THEN WORD_FORALL_OFFSET_TAC 1664 THEN
  MAP_EVERY X_GEN_TAC post THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALLPAIRS; ALL] o
              check is_allpairs) THEN
  W(fun (asl,w) -> MAP_EVERY (fun (_,th) -> match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),
           Comb(Comb(Const("CONS",_),_),_)) ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ALL] th)
    | _ -> ALL_TAC) asl);;
let S2N_CW_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1664):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 1664 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CW_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `0`] S2N_CW_NZ) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ARITH];
    ALL_TAC] THEN
  S2N_CW_NZ_TAC `conn:int64`
   [168; 176; 1544; 1632; 1672; 1712; 1752; 1816; 1872; 2648; 2704; 2728;
    2752; 3648; 3792; 3824; 4000; 4040; 4064; 4088; 4128; 4160] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;
let S2N_CW_INIT0_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun n ->
    ALLOC_PRESERVED_TAC ("x"^string_of_int n^"_init")
      (mk_const("X"^string_of_int n,[])))
   [19;20;21;22;23;24;25;26;27;28;29] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (*** the allocator's code region and its heap in one state, as a closed
       fact (the callees' contracts are run from such a state) ***)
  SUBGOAL_THEN
   `?s:armstate. read (memory :> bytes(ea:int64,el:num)) s = ev /\
                 (heap_repr:H->armstate->bool) h s`
  ASSUME_TAC THENL [EXISTS_TAC `s0:armstate` THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  (*** the empty growable stuffers as plain facts (carried by the steps) ***)
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if concl th = mk_comb(mk_comb(`s2n_cn_empty_growable_gcc13_O2`,
           mk_comb(`word_add (conn:int64)`,
                   mk_comb(`word:num->int64`,mk_small_numeral k))),
           `s0:armstate`)
      then MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                   (REWRITE_RULE[s2n_cn_empty_growable_gcc13_O2] th)) THEN
           STRIP_TAC
      else NO_TAC))
   [1672; 1752; 1872];;
(* ------------------------------------------------------------------------- *)
(* The blocks p1 (the PRF space, 560 bytes) and p2 (the handshake hashes,    *)
(* 496 bytes) are live blocks that the first callees write, so the snapshot  *)
(* of the allocator is first taken for the other live blocks only.           *)
(* ------------------------------------------------------------------------- *)

let s2n_cw_drop p =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> p (concl th))));;

let s2n_cw_is_wordadd_pc tm =
  match tm with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),_)),_) ->
      (can (find_term (fun t -> match t with
          Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),_)
            -> true
        | _ -> false)) c)
  | _ -> false;;

(* nonoverlapping facts of a block (p,n) of the owned regions with the other *)
(* ranges, and its end                                                       *)

let S2N_CW_BLOCK_APART_TAC p n =
  let pn = mk_pair(p,n) in
  let ex = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                           mk_comb(`contained:int64#num->int64#num->bool`,pn)),
                   `regions:(int64#num)list`) in
  let w01 = list_mk_icomb "nonoverlapping" [pn; `(word 0:int64,1)`] in
  let nonov_tac y =
    SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [pn; y]) MP_TAC
    THENL
     [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      NO_TAC;
      REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_TAC] in
  SUBGOAL_THEN ex ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if can (term_match [] `ALL (\b. EX (contained b)
                                       (regions:(int64#num)list))
                                (l:(int64#num)list)`) (concl th)
      then MP_TAC(REWRITE_RULE[GSYM ALL_MEM] th) else NO_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC pn) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN w01 ASSUME_TAC THENL
   [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
                  (mk_binop `(+):num->num->num`
                            (mk_comb(`val:int64->num`,p)) n)
                  `2 EXP 64`) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CW_BLOCK_BOUND THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if concl th = w01
    then REWRITE_RULE[NONOVERLAPPING_CLAUSES] th else th) THEN
  MAP_EVERY nonov_tac
   [`(conn:int64,4280)`; `(tlsb:int64,36)`; `(ka:int64,kl:num)`;
    `(ea:int64,el:num)`; `(word pc:int64,846976)`;
    `(word(pc + 1016080):int64,205832)`;
    `(word_sub stackpointer (word sk):int64,sk + 1664)`;
    `(config:int64,552)`];;
(* The initial facts: the blocks, the snapshot without p1 and p2, the frozen *)
(* contents of p1 and p2, the labels of the thread-local contracts.          *)

let S2N_CW_INIT1_TAC =
  s2n_cw_drop s2n_cw_is_wordadd_pc THEN
  SUBGOAL_THEN `~(val (conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    match fst(strip_comb(concl th)) with
      Const("tls_get_addr_contract",_) -> S2N_TLS_CONTRACTS_TAC th
    | _ -> NO_TAC) THEN
  (*** the facts of the allocator's model ***)
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] S2N_CW_MODEL_PAIRWISE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (*** the blocks p1 and p2 ***)
  S2N_CW_BLOCK_APART_TAC `p1:int64` `560` THEN
  S2N_CW_BLOCK_APART_TAC `p2:int64` `496`;;

let S2N_CW_REST_TM =
  `FILTER (\(q,n:num). ~(q = p1:int64) /\ ~(q = p2))
          ((live:H->(int64#num)list) (h:H))`;;

let S2N_CW_INIT2_TAC =
  SUBGOAL_THEN `nonoverlapping (p1:int64,560) (p2:int64,496)` MP_TAC THENL
   [MATCH_MP_TAC S2N_CW_PAIRWISE_NONOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) (h:H)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_TAC] THEN
  (*** the other live blocks ***)
  FIRST_ASSUM(fun th ->
    if can (term_match [] `ALL (\blk. read (memory :> bytes blk) s0 =
                                      (cont:int64#num->num) blk) l`)
           (concl th)
    then MP_TAC(ISPECL [`\blk:int64#num. read (memory :> bytes blk) s0 =
                                          (cont:int64#num->num) blk`;
                        `\(q,n:num). ~(q = p1:int64) /\ ~(q = p2)`;
                        `(live:H->(int64#num)list) (h:H)`]
                       S2N_CW_ALL_FILTER) THEN
         ANTS_TAC THENL [ACCEPT_TAC th; DISCH_TAC]
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `ALL (\b. EX (contained b)
                                     (regions:(int64#num)list))
                              ((live:H->(int64#num)list) (h:H))`) (concl th)
    then MP_TAC(ISPECL [`\b:int64#num. EX (contained b)
                                        (regions:(int64#num)list)`;
                        `\(q,n:num). ~(q = p1:int64) /\ ~(q = p2)`;
                        `(live:H->(int64#num)list) (h:H)`]
                       S2N_CW_ALL_FILTER) THEN
         ANTS_TAC THENL [ACCEPT_TAC th; DISCH_TAC]
    else NO_TAC) THEN
  MP_TAC(ISPECL [`(live:H->(int64#num)list) (h:H)`; `p1:int64`; `560`;
                 `p1:int64`; `p2:int64`]
               S2N_CW_REST_NONOV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`(live:H->(int64#num)list) (h:H)`; `p2:int64`; `496`;
                 `p1:int64`; `p2:int64`]
               S2N_CW_REST_NONOV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC];;

let S2N_CW_INIT3_TAC =
  ABBREV_TAC `pv1 = read (memory :> bytes(p1:int64,560)) s0` THEN
  ABBREV_TAC `pv2 = read (memory :> bytes(p2:int64,496)) s0` THEN
  SUBGOAL_THEN
   `!mm s'. (!q. MEM q [ictx;ikctx;octx;okctx] /\
                 (mdr:num->int64->num->byte list->bool) m q 0 []
                 ==> mdr mm q 0 []) /\
            read (memory :> bytes(p1:int64,560)) s' = pv1
            ==> s2n_hmac_state_gcc13_O2 pc mds mdr
                  (H:num->byte list->byte list) mm p1 ictx ikctx octx okctx
                  0 [] [] s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CW_HMAC_MOVE0 THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `s0:armstate`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_CW_SAME_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`560`; `pv1:num`] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!mm s'. (!i a bs. i <= 7 /\
                      (mdr:num->int64->num->byte list->bool) m (hctx i) a bs
                      ==> mdr mm (hctx i) a bs) /\
            read (memory :> bytes(p2:int64,496)) s' = pv2
            ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr mm p2 hctx
                  (\a. []) 0 T s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CW_HASHES_MOVE THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `s0:armstate`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_CW_SAME_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`496`; `pv2:num`] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (*** the snapshot of the allocator, without the blocks p1 and p2 ***)
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (term_match [] `ALL (\blk. read (memory :> bytes blk) s0 =
                                    (cont:int64#num->num) blk)
                            (l:(int64#num)list)`) (concl th) &&
    rand(concl th) = `(live:H->(int64#num)list) (h:H)`)) THEN
  S2N_CW_SNAPSHOT_TAC `s0:armstate`;;

(* The ranges of the frames of the callees that write inside the blocks p1   *)
(* and p2 (the hash states and the HMAC state), in the owned regions         *)

let S2N_CW_INIT4_TAC =
  MAP_EVERY (fun (a,k,p,n,tac) ->
    SUBGOAL_THEN (subst [a,`a:int64`; k,`k:num`]
      `EX (contained (a:int64,k:num)) (regions:(int64#num)list)`) ASSUME_TAC
    THENL
     [MATCH_MP_TAC S2N_CW_EX_SUB THEN MAP_EVERY EXISTS_TAC [p;n] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
      tac THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
      ALL_TAC])
   [`p2:int64`,`392`,`p2:int64`,`496`,
      MATCH_MP_TAC S2N_CW_CONT_HEAD;
    `word_add p2 (word 440):int64`,`56`,`p2:int64`,`496`,
      MATCH_MP_TAC S2N_CW_CONT_OFF;
    `word_add p1 (word 8):int64`,`4`,`p1:int64`,`560`,
      MATCH_MP_TAC S2N_CW_CONT_OFF;
    `word_add p1 (word 16):int64`,`24`,`p1:int64`,`560`,
      MATCH_MP_TAC S2N_CW_CONT_OFF];;

(* The ties of the decoders that the callees ask for, from those of the      *)
(* statement                                                                 *)

let S2N_CW_TIES_TAC =
  let find_tie dec asl =
    snd(find (fun (_,th) -> match concl th with
      Comb(Const("!",_),Abs(_,Comb(Const("!",_),Abs(_,
        Comb(Comb(Const("==>",_),
          Comb(Comb(Const("=",_),Comb(Var(d,_),_)),_)),_))))) -> d = dec
    | _ -> false) asl) in
  fun (asl,w as g) ->
    let t_ko = find_tie "ko" asl and t_ao = find_tie "ao" asl in
    (SUBGOAL_THEN
      `!m1 m2. (ko:num->K) m1 = ko m2
               ==> (aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
                   (blkv:num->int64->num option) m1 = blkv m2 /\
                   (cipv:num->int64->C option) m1 = cipv m2`
      ASSUME_TAC THENL [MESON_TAC[t_ko]; ALL_TAC] THEN
     SUBGOAL_THEN
      `!m1 m2. (ao:num->L) m1 = ao m2
               ==> (mdr:num->int64->num->byte list->bool) m1 = mdr m2`
      ASSUME_TAC THENL [MESON_TAC[t_ao]; ALL_TAC] THEN
     SUBGOAL_THEN
      `!m1 m2. (ko:num->K) m1 = ko m2
               ==> (xv:num->int64->x509_obj option) m1 = xv m2`
      ASSUME_TAC THENL [MESON_TAC[t_ko]; ALL_TAC] THEN
     SUBGOAL_THEN
      `!m1 m2. (ao:num->L) m1 = ao m2
               ==> (xv:num->int64->x509_obj option) m1 = xv m2`
      ASSUME_TAC THENL [MESON_TAC[t_ao]; ALL_TAC]) g;;
(* ------------------------------------------------------------------------- *)
(* The calls. The state before the call is s(k-1), the one after it is sk.   *)
(* ------------------------------------------------------------------------- *)

(* A guard fact (a universally quantified implication) with the constant c   *)
(* in its conclusion, instantiated with mm and the state sv                  *)

let S2N_CW_GUARD_TAC c mm sv =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) = c))
           (snd(dest_imp(snd(strip_forall(concl th))))) &&
       (let vs = fst(strip_forall(concl th)) in length vs = 2)
    then
      MP_TAC(SPECL [mm; sv] th) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC ORELSE
          (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC);
          ASM_REWRITE_TAC[] THEN NO_TAC];
        DISCH_TAC]
    else NO_TAC);;

let S2N_CW_HHW_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_HHW_TAC k =
  let sv = S2N_CW_STATE k in
  S2N_CW_GUARD_TAC "s2n_handshake_hashes_gcc13_O2" `m:num` sv THEN
  S2N_CW_SIM_TAC
   (S2N_CW_LEN, S2N_CW_EX, S2N_CW_HHW_TH)
   [`p2:int64`; `hctx:num->int64`; `(\a:num. []:byte list)`; `0`; `T`;
    `mds:num->int64`; `m:num`; `pc:num`; `word(pc + 0x5d5b8):int64`;
    `word_add stackpointer (word 1232):int64`; `tga:int64`; `rsf:int64`;
    `dif:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

(* The program counter at the state sv, with a conditional resolved by the   *)
(* fact th                                                                   *)

let S2N_CW_PCFIX_TAC fact sv =
  let pcl = mk_comb(`read PC`,sv) in
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = pcl
    then ASSUME_TAC(REWRITE_RULE[fact] th) else NO_TAC);;

(* The end of a path that returns -1 (the heap of the caller's snapshot is   *)
(* a witness for the postcondition)                                          *)

let S2N_CW_SNAP_HEAP asl =
  let th = snd(find (is_alloc_snapshot o concl o snd) asl) in
  rand(rator(rator(rator(concl th))));;

let S2N_CW_HEAP_FACTS asl =
  filter (fun th -> let c = concl th in
     (is_eq c && is_comb(lhs c) &&
      (match fst(strip_comb(lhs c)) with Var("live",_) -> true
                                      | _ -> false)) ||
     (match c with
        Comb(Comb(Const("MEM",_),_),_) -> true | _ -> false) ||
     (is_forall c &&
      (match snd(strip_forall c) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("MEM",_),_),_)),_) -> true
       | _ -> false))) (map snd asl);;

let S2N_CW_ERR_END_TAC =
  W(fun (asl,w) -> S2N_CW_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) -> EXISTS_TAC (S2N_CW_SNAP_HEAP asl)) THEN
  ASM_REWRITE_TAC[MEM] THEN
  W(fun (asl,w) -> MESON_TAC(MEM::S2N_CW_HEAP_FACTS asl));;

(* Steps one instruction at a time until the return, then S2N_CW_ERR_END_TAC *)

let S2N_CW_ERR_PATH_TAC =
  let rec go n (asl,w as g) =
    let sv = rand w in
    let pcv = S2N_CW_VALUE asl `read PC` sv in
    if pcv = `returnaddress:int64` then S2N_CW_ERR_END_TAC g
    else if n = 0 then failwith "S2N_CW_ERR_PATH_TAC" else
    let nm = fst(dest_var sv) in
    let k = int_of_string(String.sub nm 1 (String.length nm - 1)) + 1 in
    (ARM_STEPS_TAC S2N_CW_EX [k] THEN go (n - 1)) g in
  go 60;;

(* The error path after a callee failed (the result -1 in X0), if it is one  *)

let S2N_CW_ERRS_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),sv) ->
        let x0 = try Some(S2N_CW_VALUE asl `read X0` sv)
                 with Failure _ -> None in
        if x0 = Some `word 4294967295:int64` then S2N_CW_ERR_PATH_TAC
        else ALL_TAC
    | _ -> ALL_TAC);;
(* ------------------------------------------------------------------------- *)
(* s2n_prf_wipe(conn): the HMAC state of the PRF space at the AWS-LC state   *)
(* after the wipe of the hashes (the relations (0,[]) of its four contexts   *)
(* are kept), then the call; the decoder xv is the same after each of them.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_FIND_FACT is_it =
  fun (asl,w) -> snd(find (fun (_,th) -> is_it (concl th)) asl);;

let s2n_cw_head c tm = match fst(strip_comb tm) with
    Const(n,_) -> n = c | _ -> false;;

let S2N_CW_PW_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_PRF_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_PW_PRE_TAC sv =
  fun (asl,w as g) ->
    let hth = S2N_CW_FIND_FACT (s2n_cw_head "s2n_handshake_hashes_gcc13_O2") g
    and fth = S2N_CW_FIND_FACT
                (s2n_cw_head "s2n_handshake_hashes_frame_gcc13_O2") g in
    let rel = MATCH_MP S2N_CW_HH_REL0 (CONJ hth fth) in
    (SUBGOAL_THEN
      `!q. MEM q [ictx;ikctx;octx;okctx] /\
           (mdr:num->int64->num->byte list->bool) m q 0 []
           ==> mdr m' q 0 []`
      ASSUME_TAC THENL
       [X_GEN_TAC `q:int64` THEN STRIP_TAC THEN
        MATCH_MP_TAC(SPEC `q:int64` rel) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
        ALL_TAC] THEN
     S2N_CW_GUARD_TAC "s2n_hmac_state_gcc13_O2" `m':num` sv THEN
     FIRST_ASSUM(fun th ->
       if s2n_cw_head "s2n_hmac_state_gcc13_O2" (concl th) &&
          free_in sv (concl th)
       then ASSUME_TAC(CONJUNCT1(REWRITE_RULE[s2n_hmac_state_gcc13_O2] th))
       else NO_TAC)) g;;

let S2N_CW_PW_TAC k =
  let sv = S2N_CW_STATE k in
  S2N_CW_PW_PRE_TAC sv THEN
  S2N_CW_SIM_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_PW_TH)
   [`conn:int64`; `p1:int64`; `ictx:int64`; `ikctx:int64`; `octx:int64`;
    `okctx:int64`; `0`; `[]:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `m':num`; `pc:num`;
    `word(pc + 0x5d5d4):int64`; `word_add stackpointer (word 1232):int64`;
    `tga:int64`; `cpf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;
(* ------------------------------------------------------------------------- *)
(* Instantiation lists of the theorems of the callees: the values of the     *)
(* variables that differ from the variable of the same name in the goal.     *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_VARS = fst(strip_forall S2N_CN_WIPE_FRESH_STMT);;

let s2n_cw_ilist th overrides =
  let vs = fst(strip_forall(concl th)) in
  map (fun v ->
    let n = fst(dest_var v) in
    try assoc n overrides with Failure _ ->
    try find (fun u -> u = v) S2N_CW_VARS with Failure _ ->
    failwith ("s2n_cw_ilist: no value for "^n)) vs;;

(* The stack pointer of the function after its prologue                      *)

let s2n_cw_sp = `word_add stackpointer (word 1232):int64`;;

let s2n_cw_ra off = mk_comb(`word:num->int64`,
  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off));;

(* The common overrides: returnaddress (the address after the bl at offset   *)
(* off of the code, 0x5d534 + 4 * index + 4) and the stack pointer           *)

let s2n_cw_common ra = ["returnaddress",ra; "stackpointer",s2n_cw_sp];;

(* The 8-byte, 4-byte, 2-byte and 1-byte pieces at conn + k of a zero region *)
(* at conn + k0 of n bytes, at the state sv, with the address normalized     *)

let S2N_CW_ZP_TAC sv k0 n pieces =
  let w64,w32,w16,w8 = match CONJUNCTS S2N_CW_ZERO_WORDS with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "S2N_CW_ZP_TAC" in
  let reg = mk_comb(`word_add (conn:int64)`,
                    mk_comb(`word:num->int64`,mk_small_numeral k0)) in
  MAP_EVERY (fun (k,sz) ->
    let th = match sz with 8 -> w64 | 4 -> w32 | 2 -> w16 | _ -> w8 in
    MP_TAC(SPECL [reg; mk_small_numeral n; mk_small_numeral (k - k0); sv] th)
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
      DISCH_THEN(fun th ->
        ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                    th))]) pieces;;

(* ------------------------------------------------------------------------- *)
(* s2n_crypto_parameters_new(conn + off): the allocation of the block cp of  *)
(* the heap hv (alloc hv 952 = (cp,h1) is split on cp = 0 first), the        *)
(* contents contv of the live blocks of hv at the call, the AWS-LC state mv. *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_CPN_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_CRYPTO_PARAMETERS_NEW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_CPN_TAC off ra hv contv cp h1v mv pre k =
  let sv = S2N_CW_STATE k in
  S2N_CW_SUB_HOOK_TAC
   (pre sv THEN
    ALLOC_RESULT_TAC (mk_eq(mk_comb(mk_comb(`alloc:H->num->int64#H`,hv),
                                    `952`),mk_pair(cp,h1v))))
   (S2N_CW_EX, S2N_CW_CPN_TH)
   (s2n_cw_ilist S2N_CW_CPN_TH
     ["new_params",mk_comb(`word_add (conn:int64)`,
                           mk_comb(`word:num->int64`,mk_small_numeral off));
      "v0",`word 0:int64`; "h",hv; "cont",contv; "p",cp; "h1",h1v; "m",mv;
      "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp;
      "xff",`xof:int64`; "cnf",`ccf:int64`; "ko'",`ao:num->L`])
   k;;

let S2N_CW_CPN1_PRE_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
   `ALL (\blk. read (memory :> bytes blk) s =
               s2n_cw_upd (s2n_cw_upd cont (p1:int64,560) pw1)
                          (p2:int64,496) pw2 blk)
        ((live:H->(int64#num)list) (h:H))`) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CW_CONT2 THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC];;

let S2N_CW_CPN1_TAC k =
  S2N_CW_CPN_TAC 168 383652 `h:H`
   `s2n_cw_upd (s2n_cw_upd cont (p1:int64,560) pw1) (p2:int64,496) pw2`
   `cp1:int64` `h1:H` `m'':num` S2N_CW_CPN1_PRE_TAC k;;

(* ------------------------------------------------------------------------- *)
(* The heap term h1 = SND(alloc h n) of an allocation is represented in some *)
(* state: the contract of malloc, run from a state of the right form, ends   *)
(* in one. So the live blocks of free h1 p, for the block p that alloc h n   *)
(* returns, are those of h, even where a callee's statement says only that   *)
(* heap_repr (free h1 p) holds at the end (s2n_crypto_parameters_new).       *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_EVENTUALLY_EXISTS = prove
 (`!(step:A->A->bool) P s. eventually step P s ==> ?s'. P s'`,
  GEN_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`step:A->A->bool`; `P:A->bool`; `\s:A. ?s':A. P s'`]
                eventually_INDUCT) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MESON_TAC[]; MESON_TAC[]]);;

let s2n_cw_is_head nm th =
  try fst(dest_const(fst(strip_comb(concl th)))) = nm with Failure _ -> false;;

let S2N_CW_MALLOC_REPR = prove
 (`!fm ea el ev sk regions (heap_repr:H->armstate->bool) live alloc free align
    (h:H) (n:int64) sp (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     aligned 16 sp /\
     ALL (nonoverlapping (ea,el)) regions /\
     nonoverlapping (word_sub sp (word sk),sk) (ea,el) /\
     ALL (nonoverlapping (word_sub sp (word sk),sk)) regions /\
     read (memory :> bytes(ea,el)) s = ev /\ heap_repr h s
     ==> ?s'. heap_repr (SND(alloc h (val n))) s'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (s2n_cw_is_head "malloc_contract")) THEN
  REWRITE_TAC[malloc_contract] THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `n:int64`;
    `\b:int64#num. read (memory :> bytes b) (s:armstate)`; `sp:int64`;
    `word 0:int64`]) THEN
  ASM_REWRITE_TAC[ensures] THEN
  DISCH_THEN(MP_TAC o SPEC
   `write PC (fm:int64) (write SP (sp:int64) (write X30 (word 0:int64)
      (write X0 (n:int64) (s:armstate))))`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(REWRITE_TAC[C_ARGUMENTS] THEN
        CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(FIRST_ASSUM(MP_TAC o check (s2n_cw_is_head "allocator_model")) THEN
        REWRITE_TAC[allocator_model] THEN
        DISCH_THEN(fun th -> MP_TAC(SPECL [`h:H`; `s:armstate`;
          `write PC (fm:int64) (write SP (sp:int64) (write X30 (word 0:int64)
            (write X0 (n:int64) (s:armstate))))`]
          (CONJUNCT1(CONJUNCT2 th)))) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
          CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN ACCEPT_TAC] THEN NO_TAC) THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
    REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP S2N_CW_EVENTUALLY_EXISTS) THEN
    MESON_TAC[]]);;

let S2N_CW_FREE_LIVE = prove
 (`!fm ea el ev sk regions (heap_repr:H->armstate->bool) live alloc free align
    (h:H) (n:int64) p h1 sp.
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     aligned 16 sp /\
     ALL (nonoverlapping (ea,el)) regions /\
     nonoverlapping (word_sub sp (word sk),sk) (ea,el) /\
     ALL (nonoverlapping (word_sub sp (word sk),sk)) regions /\
     (?s:armstate. read (memory :> bytes(ea,el)) s = ev /\ heap_repr h s) /\
     alloc h (val n) = (p,h1) /\ ~(p = word 0)
     ==> live(free h1 p) = live h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_CW_MALLOC_REPR) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SND] THEN DISCH_THEN(X_CHOOSE_TAC `s':armstate`) THEN
  FIRST_ASSUM(MP_TAC o check (s2n_cw_is_head "allocator_model")) THEN
  REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`; `val(n:int64)`;
                                 `p:int64`; `h1:H`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h1:H`; `s':armstate`; `p:int64`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MEM] THEN MESON_TAC[];
                  DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[FILTER] THEN MATCH_MP_TAC FILTER_ALL THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `ALL (\(q,m). ~(q = p) /\ nonoverlapping (p,n) (q,m))
                            (l:(int64#num)list)`) (concl th))) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN MESON_TAC[]);;

let S2N_CW_FILTER_CONT = prove
 (`!(cont:int64#num->num) p1 p2 v1 v2 (l:(int64#num)list) (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s =
                s2n_cw_upd (s2n_cw_upd cont (p1,560) v1) (p2,496) v2 blk) l
     ==> ALL (\blk. read (memory :> bytes blk) s = cont blk)
             (FILTER (\(q,n). ~(q = p1) /\ ~(q = p2)) l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_cw_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The ends of the paths                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_END_CONT = prove
 (`!(cont:int64#num->num) (CF:int64#num->num) (L:(int64#num)list) l Q
    (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = CF blk) L /\
     (!b. MEM b l ==> MEM b L) /\
     ALL (\blk. CF blk = cont blk) (FILTER Q l)
     ==> ALL (\blk. read (memory :> bytes blk) s = cont blk) (FILTER Q l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

let S2N_CW_UPD_SAME = prove
 (`!(cont:int64#num->num) p n v (l:(int64#num)list).
     ALL (\(q,m). ~(q = p)) l
     ==> ALL (\blk. s2n_cw_upd cont (p,n) v blk = cont blk) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_cw_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_CW_UPD_FILTER_TAC =
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM; s2n_cw_upd;
              PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`bq:int64`; `bm:num`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    let th' = SPECL [`bq:int64`; `bm:num`] th in
    ASSUME_TAC(MP th' (ASSUME `MEM (bq:int64,bm:num) (live (h:H))`)))) THEN
  ASM_REWRITE_TAC[];;

(* The snapshot of the allocator in the assumptions: heap, blocks, contents  *)

let S2N_CW_SNAP_PARTS asl =
  let th = snd(find (is_alloc_snapshot o concl o snd) asl) in
  match strip_comb(concl th) with
    _,[hr;h;l;c;s] -> hr,h,l,c,s
  | _ -> failwith "S2N_CW_SNAP_PARTS";;

(* The pure facts about the live blocks: the equations live x = t (also     *)
(* those under a case fact that is an assumption) and the facts that the     *)
(* blocks of h are live in other heaps                                       *)

let s2n_cw_live_facts asl =
  let ths = map snd asl in
  let detach th =
    match concl th with
      Comb(Comb(Const("==>",_),p),_) ->
        (try [MATCH_MP th (find (fun t -> concl t = p) ths)]
         with Failure _ -> [])
    | _ -> [th] in
  let cjs = flat(map CONJUNCTS (flat(map detach ths))) in
  filter (fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Var("live",_),_)),_) -> true
    | Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),
        Comb(Comb(Const("MEM",_),_),Comb(Var("live",_),_))),
        Comb(Comb(Const("MEM",_),_),Comb(Var("live",_),_))))) -> true
    | _ -> false) cjs;;

let S2N_CW_MEM_PROVE_TAC =
  W(fun (asl,w) -> MESON_TAC(MEM :: s2n_cw_live_facts asl));;

(* The end of a path with the result -1: the heap of the snapshot; the pure  *)
(* facts that the blocks of h stay live in it (the blocks of the snapshot,   *)
(* in the heap) and that the contents function of the snapshot agrees with   *)
(* cont on the blocks of h other than p1 and p2 (the pure facts are found in *)
(* the assumptions or by rewriting with them).                               *)

let S2N_CW_ERR_END_TAC =
  W(fun (asl,w) -> S2N_CW_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let hr,hh,ll,cf,sv = S2N_CW_SNAP_PARTS asl in
    let q = `\(q,n:num). ~(q = p1:int64) /\ ~(q = p2:int64)` in
    let t_heap = FIRST_ASSUM ACCEPT_TAC in
    let t_mem =
      W(fun (asl,w) ->
        if is_forall w
        then FIRST_ASSUM ACCEPT_TAC ORELSE S2N_CW_MEM_PROVE_TAC
        else NO_TAC) in
    let t_cont =
      W(fun (asl,w) ->
        if is_comb w && (try fst(dest_const(rator(rator w))) = "ALL"
                         with Failure _ -> false)
        then
          MP_TAC(ISPECL [`cont:int64#num->num`; cf; ll;
                         `(live:H->(int64#num)list) (h:H)`; q; sv]
                        S2N_CW_END_CONT) THEN
          ANTS_TAC THENL
           [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC ORELSE S2N_CW_MEM_PROVE_TAC;
                            ALL_TAC] THEN
            S2N_CW_UPD_FILTER_TAC;
            DISCH_THEN ACCEPT_TAC]
        else NO_TAC) in
    EXISTS_TAC hh THEN REPEAT CONJ_TAC THEN FIRST [t_heap; t_mem; t_cont]);;

(* Stepping to the return, then the end of the path                          *)

let S2N_CW_ERR_PATH_TAC =
  let rec go n (asl,w as g) =
    let sv = rand w in
    let pcv = S2N_CW_VALUE asl `read PC` sv in
    if pcv = `returnaddress:int64` then S2N_CW_ERR_END_TAC g
    else if n = 0 then failwith "S2N_CW_ERR_PATH_TAC" else
    let nm = fst(dest_var sv) in
    let k = int_of_string(String.sub nm 1 (String.length nm - 1)) + 1 in
    (ARM_STEPS_TAC S2N_CW_EX [k] THEN go (n - 1)) g in
  go 60;;

(* The error path after a callee failed (the result -1 in X0), if it is one  *)

let S2N_CW_ERRS_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),sv) ->
        let x0 = try Some(S2N_CW_VALUE asl `read X0` sv)
                 with Failure _ -> None in
        if x0 = Some `word 4294967295:int64` then S2N_CW_ERR_PATH_TAC
        else ALL_TAC
    | _ -> ALL_TAC);;

(* After a failure of s2n_crypto_parameters_new (alloc h 952 = (cp,h1), cp   *)
(* not NULL) that leaves the heap free h1 cp: its live blocks are those of h *)

let s2n_cw_fl_inst h cp h1 =
  CONV_RULE(DEPTH_CONV NUM_RED_CONV)
   (REWRITE_RULE[VAL_WORD; DIMINDEX_64]
     (ISPECL [`fm:int64`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
              `regions:(int64#num)list`; `heap_repr:H->armstate->bool`;
              `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
              `free:H->int64->H`; `align:num`; h; `word 952:int64`; cp; h1;
              `stackpointer:int64`] S2N_CW_FREE_LIVE));;

let S2N_CW_FREE_LIVE_TAC h cp h1 =
  MP_TAC(s2n_cw_fl_inst h cp h1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC;
           (PRINT_GOAL_TAC THEN FAIL_TAC "S2N_CW_FREE_LIVE_TAC")];
    DISCH_TAC];;

let S2N_CW_ERR_RUN_TAC =
  let rec go n (asl,w as g) =
    let sv = rand w in
    let pcv = S2N_CW_VALUE asl `read PC` sv in
    if pcv = `returnaddress:int64` then ALL_TAC g
    else if n = 0 then failwith "S2N_CW_ERR_RUN_TAC" else
    let nm = fst(dest_var sv) in
    let k = int_of_string(String.sub nm 1 (String.length nm - 1)) + 1 in
    (ARM_STEPS_TAC S2N_CW_EX [k] THEN go (n - 1)) g in
  go 60;;

(* ------------------------------------------------------------------------- *)
(* A new block (cp,952) of the allocator, after an allocation that returned  *)
(* it (cp not NULL): its facts from the model (assumed in the implication    *)
(* with ~(cp = word 0) as antecedent), apart from what the code writes, and  *)
(* the others blocks apart from it in the form of MEM.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_NEW_BLOCK_TAC cp =
  let c = mk_neg(mk_eq(cp,`word 0:int64`)) in
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("==>",_),a),b) when a = c && is_conj b ->
        MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        STRIP_TAC
    | _ -> NO_TAC);;

let S2N_CW_BLOCK_APART_GEN_TAC ex_tac p n =
  let pn = mk_pair(p,n) in
  let ex = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                           mk_comb(`contained:int64#num->int64#num->bool`,pn)),
                   `regions:(int64#num)list`) in
  let w01 = list_mk_icomb "nonoverlapping" [pn; `(word 0:int64,1)`] in
  let nonov_tac y =
    SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [pn; y]) MP_TAC
    THENL
     [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      NO_TAC;
      REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_TAC] in
  SUBGOAL_THEN ex ASSUME_TAC THENL [ex_tac; ALL_TAC] THEN
  SUBGOAL_THEN w01 ASSUME_TAC THENL
   [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
                  (mk_binop `(+):num->num->num`
                            (mk_comb(`val:int64->num`,p)) n)
                  `2 EXP 64`) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CW_BLOCK_BOUND THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if concl th = w01
    then REWRITE_RULE[NONOVERLAPPING_CLAUSES] th else th) THEN
  MAP_EVERY nonov_tac
   [`(conn:int64,4280)`; `(tlsb:int64,36)`; `(ka:int64,kl:num)`;
    `(ea:int64,el:num)`; `(word pc:int64,846976)`;
    `(word(pc + 1016080):int64,205832)`;
    `(word_sub stackpointer (word sk):int64,sk + 1664)`;
    `(config:int64,552)`];;

(* The second call: the contents of the live blocks of h1 (the blocks of h   *)
(* and the new block (cp1,952), whose contents at the start of the call are  *)
(* cv1)                                                                      *)

let S2N_CW_CONT2C =
  `s2n_cw_upd (s2n_cw_upd (s2n_cw_upd cont (p1:int64,560) pw1) (p2:int64,496)
                pw2) (cp1:int64,952) cv1`;;

let S2N_CW_CPN2_PRE_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
   (subst [S2N_CW_CONT2C,`cc:int64#num->num`]
   `ALL (\blk. read (memory :> bytes blk) s = cc blk)
        ((live:H->(int64#num)list) (h1:H))`)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_cw_upd] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_CW_ALL_UPD THEN ASM_REWRITE_TAC[]];
    ALL_TAC];;

let S2N_CW_CPN2_TAC k =
  S2N_CW_CPN_TAC 176 383676 `h1:H` S2N_CW_CONT2C `cp2:int64` `h2:H`
   `m''':num` S2N_CW_CPN2_PRE_TAC k;;

(* The live blocks of the heap hv (represented in some state of the          *)
(* assumptions) are in the owned regions, in the form that the snapshot      *)
(* tactics look for when hv is not the heap of the snapshot                  *)

let S2N_CW_LIVE_REGIONS_TAC hv =
  W(fun (asl,w) ->
    let model_th = snd(find (fun (_,th) -> s2n_cw_is_head "allocator_model" th)
                            asl) in
    let hr = el 2 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',h'),_) -> hr' = hr && h' = hv
      | _ -> false) asl) in
    ASSUME_TAC(CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE
                                  (CONJ model_th hth))));;

(* After s2n_crypto_parameters_new, with alloc hold 952 = (cp,hnew): the    *)
(* paths with the result -1 run to the return (the heap free hnew cp has the *)
(* live blocks of hold)                                                      *)

let S2N_CW_CPN_FAIL_TAC hold cp hnew =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),sv) ->
        let x0 = try Some(S2N_CW_VALUE asl `read X0` sv)
                 with Failure _ -> None in
        if x0 = Some `word 4294967295:int64` then
          let hr,hh,ll,cf,sv' = S2N_CW_SNAP_PARTS asl in
          (if is_comb hh && (try fst(dest_var(rator(rator hh))) = "free"
                             with Failure _ -> false)
           then S2N_CW_FREE_LIVE_TAC hold cp hnew else ALL_TAC) THEN
          S2N_CW_ERR_PATH_TAC
        else ALL_TAC
    | _ -> ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Zero byte ranges inside a zero range of the connection (bytes forms).     *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_ZB_TAC sv k0 n pieces =
  let reg = mk_comb(`word_add (conn:int64)`,
                    mk_comb(`word:num->int64`,mk_small_numeral k0)) in
  MAP_EVERY (fun (k,len) ->
    MP_TAC(SPECL [reg; mk_small_numeral n; mk_small_numeral (k - k0);
                  mk_small_numeral len; sv] S2N_CW_ZERO_SUB)
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
      DISCH_THEN(fun th ->
        ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                    th))]) pieces;;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_wipe_keys(conn) on the connection with no keys: the        *)
(* contents of the live blocks of the heap hv are contv; the AWS-LC state mv.*)
(* ------------------------------------------------------------------------- *)

let S2N_CW_WK_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_WK_TAC ra hv contv mv pre k =
  let sv = S2N_CW_STATE k in
  let z64 = `word 0:int64` and z = `0` in
  S2N_CW_SUB_HOOK_TAC (pre sv) (S2N_CW_EX, S2N_CW_WK_TH)
   (s2n_cw_ilist S2N_CW_WK_TH
     ["epk1",z64; "epk2",z64; "crl",z64; "dh",z64; "k1",z64; "k2",z64;
      "k3",z64; "k4",z64; "v",z; "b1",z; "b2",z; "b3",z; "b4",z; "b5",z;
      "b6",z; "kb1",z; "kb2",z; "kb3",z; "cc",z; "ct",z;
      "m",mv; "h",hv; "cont",contv; "returnaddress",s2n_cw_ra ra;
      "stackpointer",s2n_cw_sp; "xff",`x9f:int64`;
      "ko",`kko:num->K`])
   k;;

(* The ties of the decoders as s2n_connection_wipe_keys asks for them, from  *)
(* those of the statement                                                    *)

let S2N_CW_WK_TIES_TAC =
  let t_kko = ASSUME `!m1 m2. (kko:num->K) m1 = kko m2
              ==> (xv:num->int64->x509_obj option) m1 = xv m2 /\
                  (dhv:num->int64->bool) m1 = dhv m2 /\
                  (mdr:num->int64->num->byte list->bool) m1 = mdr m2 /\
                  (aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
                  (blkv:num->int64->num option) m1 = blkv m2 /\
                  (cipv:num->int64->C option) m1 = cipv m2`
  and t_xo = ASSUME `!m1 m2. (xo:num->K) m1 = xo m2
              ==> (kv:num->int64->kex_obj option) m1 = kv m2 /\
                  (dhv:num->int64->bool) m1 = dhv m2 /\
                  (mdr:num->int64->num->byte list->bool) m1 = mdr m2 /\
                  (aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
                  (blkv:num->int64->num option) m1 = blkv m2 /\
                  (cipv:num->int64->C option) m1 = cipv m2`
  and t_dho = ASSUME `!m1 m2. (dho:num->K) m1 = dho m2
              ==> (kv:num->int64->kex_obj option) m1 = kv m2 /\
                  (xv:num->int64->x509_obj option) m1 = xv m2 /\
                  (mdr:num->int64->num->byte list->bool) m1 = mdr m2 /\
                  (aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
                  (blkv:num->int64->num option) m1 = blkv m2 /\
                  (cipv:num->int64->C option) m1 = cipv m2` in
  SUBGOAL_THEN `!m1 m2. (kko:num->K) m1 = kko m2
                ==> (xv:num->int64->x509_obj option) m1 = xv m2 /\
                    (dhv:num->int64->bool) m1 = dhv m2` ASSUME_TAC THENL
   [MESON_TAC[t_kko]; ALL_TAC] THEN
  SUBGOAL_THEN `!m1 m2. (xo:num->K) m1 = xo m2
                ==> (kv:num->int64->kex_obj option) m1 = kv m2 /\
                    (dhv:num->int64->bool) m1 = dhv m2` ASSUME_TAC THENL
   [MESON_TAC[t_xo]; ALL_TAC] THEN
  SUBGOAL_THEN `!m1 m2. (dho:num->K) m1 = dho m2
                ==> (kv:num->int64->kex_obj option) m1 = kv m2 /\
                    (xv:num->int64->x509_obj option) m1 = xv m2`
   ASSUME_TAC THENL
   [MESON_TAC[t_dho]; ALL_TAC];;

(* The zero blobs and zero keys are freeable and distinct                    *)

let S2N_CW_ZERO_BLOBS = prove
 (`!live. ALL (s2n_blob_freeable live) [0;0;0;0;0;0;0;0;0;0;0] /\
          s2n_blobs_distinct [0;0;0;0;0;0;0;0;0;0;0]`,
  GEN_TAC THEN
  REWRITE_TAC[ALL; s2n_blob_freeable; s2n_blobs_distinct; PAIRWISE;
              s2n_blobv_data; s2n_blobv_size; s2n_blobv_alloc;
              s2n_blobv_flags] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_CW_ZERO_KEYS = prove
 (`!(kv:num->int64->kex_obj option) m.
     s2n_evp_keys_freeable kv m
      [word 0; word 0; word 0; word 0; word 0; word 0]`,
  REWRITE_TAC[s2n_evp_keys_freeable; ALL; PAIRWISE]);;

let S2N_CW_CONT3C =
  `s2n_cw_upd (s2n_cw_upd (s2n_cw_upd (s2n_cw_upd cont (p1:int64,560) pw1)
                                      (p2:int64,496) pw2)
                          (cp1:int64,952) cv1) (cp2:int64,952) cv2`;;

let S2N_CW_WK_PRE_TAC sv =
  MP_TAC(SPEC `(live:H->(int64#num)list) (h2:H)` S2N_CW_ZERO_BLOBS) THEN
  STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`kv:num->int64->kex_obj option`; `m'''':num`]
                    S2N_CW_ZERO_KEYS) THEN
  SUBGOAL_THEN `(xv:num->int64->x509_obj option) m'''' = xv m` ASSUME_TAC THENL
   [ACCEPT_TAC(TRANS (ASSUME `(xv:num->int64->x509_obj option) m'''' = xv m''`)
                     (ASSUME `(xv:num->int64->x509_obj option) m'' = xv m`));
    ALL_TAC] THEN
  SUBGOAL_THEN `ctx = word 0 \/ (xv:num->int64->x509_obj option) m'''' ctx =
                SOME X509_store_ctx` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ch = word 0 \/ ?n. (xv:num->int64->x509_obj option) m'''' ch =
                SOME(X509_cert_stack n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
   (subst [S2N_CW_CONT3C,`cc:int64#num->num`]
   `ALL (\blk. read (memory :> bytes blk) s = cc blk)
        ((live:H->(int64#num)list) (h2:H))`)) ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV
      [ASSUME `(live:H->(int64#num)list) (h2:H) =
               CONS (cp2:int64,952) (live (h1:H))`] THEN
    REWRITE_TAC[ALL] THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_cw_upd] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_CW_ALL_UPD THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let lam = vsubst [sv,`s:armstate`]
      (subst [S2N_CW_CONT3C,`cc:int64#num->num`]
       `\blk:int64#num. read (memory :> bytes blk) s = cc blk`) in
    let th = snd(find (fun (_,th) -> concl th = mk_comb(mk_comb(
        `ALL:(int64#num->bool)->(int64#num)list->bool`,lam),
        `(live:H->(int64#num)list) (h2:H)`)) asl) in
    MP_TAC(ISPECL [lam;
                   `\(q,n:num). ~MEM q (s2n_cwk_freed (word 0:int64) 0
                                  [0;0;0;0;0;0;0;0;0;0;0])`;
                   `(live:H->(int64#num)list) (h2:H)`] S2N_CW_ALL_FILTER) THEN
    ANTS_TAC THENL [ACCEPT_TAC th; DISCH_TAC]);;

let S2N_CW_SIM2_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      CONV_RULE(ONCE_DEPTH_CONV S2N_CW_STACK_NORM_CONV)
       (CONV_RULE(ONCE_DEPTH_CONV S2N_CW_WSUB_CONV) (SPECL ilist subth)) in
    ASSUM_LIST(fun ths ->
      MP_TAC(REWRITE_RULE[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES]
        (REWRITE_RULE(ths @ [C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                     MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                     MODIFIABLE_UPPER_SIMD_REGS; fst execth])
          (TWEAK_PC_OFFSET subth_specl)))) THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
       (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
       (DISCH_TAC THEN REPEAT CONJ_TAC THEN
        MATCH_MP_TAC NONOVERLAPPING_MODULO_TRIVIAL THEN DISJ1_TAC THEN
        REWRITE_TAC[VAL_WORD_0] THEN NO_TAC));
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(RATOR_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_CW_SIM2_TAC: could not discharge the precondition"));;



(* ------------------------------------------------------------------------- *)
(* The fields of the blob at conn + off of the 24 bytes v at sv              *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_BLOB_TAC off v sv =
  let a = mk_comb(`word_add (conn:int64)`,
                  mk_comb(`word:num->int64`,mk_small_numeral off)) in
  MP_TAC(SPECL [a; v; sv] S2N_CW_BLOB_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun th ->
      ASSUME_TAC(CONV_RULE
        (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th))
      (CONJUNCTS th));;


let S2N_CW_SW_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* The frame of s2n_stuffer_wipe for a stuffer with high water mark 0 has an *)
(* empty range in it: the theorem without it                                 *)

let S2N_CW_ASSIGNS_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS; assign] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; WRITE_BYTES; LT; ETA_AX] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[EXTENSIONALLY_VALID_COMPONENT]
   (EXTENSIONALLY_VALID_COMPONENT_CONV
     `extensionally_valid_component
       (memory:(armstate,int64->byte)component)`)))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_CW_MC_EMPTY = prove
 (`!(c1:(armstate,num)component) (a:int64) c3.
     MAYCHANGE [c1; memory :> bytes(a,0); c3] = MAYCHANGE [c1; c3]`,
  REWRITE_TAC[MAYCHANGE; S2N_CW_ASSIGNS_BYTES_0; SEQ_ID]);;

let S2N_CW_SW0_TH =
  let th = SPECL [`stuffer:int64`; `bdata:int64`; `word 0:int32`; `fl:byte`;
                  `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                  `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] S2N_CW_SW_TH in
  GENL [`stuffer:int64`; `bdata:int64`; `fl:byte`;
        `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
        `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`]
   (SIMP_RULE[NONOVERLAPPING_TRIVIAL; ARITH_EQ]
     (REWRITE_RULE[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL; S2N_CW_MC_EMPTY;
                   ALL] th));;

let S2N_CW_SW_TAC off bd ra k =
  let st = mk_comb(`word_add (conn:int64)`,
                   mk_comb(`word:num->int64`,mk_small_numeral off)) in
  let flb = mk_comb(`word_add (conn:int64)`,
                    mk_comb(`word:num->int64`,mk_small_numeral (off + 36))) in
  S2N_CW_SIM2_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_SW0_TH)
   [st; bd; vsubst [flb,`a:int64`] `read (memory :> bytes8 (a:int64)) s`;
    `pc:num`; s2n_cw_ra ra; s2n_cw_sp; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* After s2n_connection_wipe_keys: the heap, and the facts for the calls     *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_MC_EMPTY1 = prove
 (`!(a:int64) l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_CW_ASSIGNS_BYTES_0; SEQ_ID]);;

(* s2n_blob_zero on a blob with no data, size 0 and allocated size 0,        *)
(* without the empty range in its frame                                      *)

let S2N_CW_BZ0_TH =
  let th = SPECL [`b:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`;
                  `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                  `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`]
                 S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`b:int64`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
        `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`]
   (SIMP_RULE[NONOVERLAPPING_TRIVIAL; ARITH_EQ]
     (REWRITE_RULE[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL; S2N_CW_MC_EMPTY1;
                   ARITH_RULE `MAX 0 0 = 0`; ALL] th));;

let S2N_CW_BZ_TAC off ra k =
  let b = mk_comb(`word_add (conn:int64)`,
                  mk_comb(`word:num->int64`,mk_small_numeral off)) in
  S2N_CW_SIM2_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_BZ0_TH)
   [b; `pc:num`; s2n_cw_ra ra; s2n_cw_sp; `tga:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* s2n_stuffer_wipe(conn + off), with the data pointer bd and the flags byte *)
(* fl (a term of type byte; read terms are evaluated at the call state)      *)

let S2N_CW_SWF_TAC off bd fl ra k =
  let st = mk_comb(`word_add (conn:int64)`,
                   mk_comb(`word:num->int64`,mk_small_numeral off)) in
  S2N_CW_SIM2_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_SW0_TH)
   [st; bd; fl; `pc:num`; s2n_cw_ra ra; s2n_cw_sp; `tga:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_free(conn + off) for a stuffer with no data (its first 24     *)
(* bytes 0): the data, size and allocated size 0, the flags and the byte of  *)
(* the blob's growable flag as in the state; the allocator does not change.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_SFREE_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* The three words at the start of the 24 zero bytes at conn + off           *)

let S2N_CW_BLOB0_TAC sv off =
  S2N_CW_ZP_TAC sv off 24 [off,8; off + 8,4; off + 12,4];;

let S2N_CW_SFREE_TAC off ra hv contv k =
  let st = mk_comb(`word_add (conn:int64)`,
                   mk_comb(`word:num->int64`,mk_small_numeral off)) in
  let rd k0 = fun w -> vsubst [mk_comb(`word_add (conn:int64)`,
                    mk_comb(`word:num->int64`,mk_small_numeral (off + k0))),
                    `a:int64`] w in
  let sv = S2N_CW_STATE k in
  S2N_CW_SUB_HOOK_TAC (S2N_CW_BLOB0_TAC sv off) (S2N_CW_EX, S2N_CW_SFREE_TH)
   (s2n_cw_ilist S2N_CW_SFREE_TH
     ["stuffer",st; "data",`word 0:int64`; "size",`word 0:int32`;
      "allocated",`word 0:int32`;
      "g",rd 16 `read (memory :> bytes8 (a:int64)) s`;
      "fl",rd 36 `read (memory :> bytes8 (a:int64)) s`;
      "h",hv; "cont",contv; "h'",hv;
      "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp])
   k;;

(* s2n_free(conn + off) for a zero blob (data, size, allocated size 0): the  *)
(* allocator does not change                                                 *)

let S2N_CW_FREE_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_FREE_TAC off ra hv contv k =
  let bl = mk_comb(`word_add (conn:int64)`,
                   mk_comb(`word:num->int64`,mk_small_numeral off)) in
  let g = vsubst [mk_comb(`word_add (conn:int64)`,
                    mk_comb(`word:num->int64`,mk_small_numeral (off + 16))),
                  `a:int64`] `read (memory :> bytes8 (a:int64)) s` in
  let sv = S2N_CW_STATE k in
  S2N_CW_SUB_HOOK_TAC (S2N_CW_BLOB0_TAC sv off) (S2N_CW_EX, S2N_CW_FREE_TH)
   (s2n_cw_ilist S2N_CW_FREE_TH
     ["b",bl; "data",`word 0:int64`; "size",`word 0:int32`;
      "allocated",`word 0:int32`; "g",g; "h",hv; "cont",contv; "h'",hv;
      "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp])
   k;;

(* s2n_ensure_memmove_trace(dst, src, 40): the ghost x is the contents of    *)
(* the 40 bytes at src at the call state                                     *)

let S2N_CW_MM_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_MM_TAC dst src ra k =
  S2N_CW_SIM2_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_MM_TH)
   [dst; src; `word 40:int64`;
    vsubst [src,`a:int64`] `read (memory :> bytes(a:int64,40)) s`;
    `pc:num`; s2n_cw_ra ra; s2n_cw_sp; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

(* The addresses in the saved area on the stack and the conn pieces          *)

let s2n_cw_stk off =
  mk_comb(`word_add (stackpointer:int64)`,
          mk_comb(`word:num->int64`,mk_small_numeral off));;

let s2n_cw_conn off =
  mk_comb(`word_add (conn:int64)`,
          mk_comb(`word:num->int64`,mk_small_numeral off));;

(* The addresses sp + k of the frame are not NULL                            *)

let S2N_CW_NZ_SP = prove
 (`!(sp:int64) sk k.
     nonoverlapping (word_sub sp (word sk),sk + 1664) (word 0,1) /\ k < 1664
     ==> ~(word_add sp (word k) = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_sub (sp:int64) (word sk)`; `sk + 1664`; `sk + k`]
               S2N_CW_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_sub sp (word sk)) (word (sk + k)):int64 =
                word_add sp (word k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The live blocks of hv are not at the address 0 (from the model, for a     *)
(* heap that is represented in some state of the assumptions)                *)

let S2N_CW_LIVE_NZ_TAC hv =
  W(fun (asl,w) ->
    let model_th = snd(find (fun (_,th) -> s2n_cw_is_head "allocator_model" th)
                            asl) in
    let hr = el 2 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',h'),_) -> hr' = hr && h' = hv
      | _ -> false) asl) in
    ASSUME_TAC(CONJUNCT2(MATCH_MP ALLOCATOR_MODEL_LIVE
                                  (CONJ model_th hth))));;

let S2N_CW_FREED0 = prove
 (`!q:int64. MEM q (s2n_cwk_freed (word 0) 0 [0;0;0;0;0;0;0;0;0;0;0]) <=>
             q = word 0`,
  GEN_TAC THEN
  REWRITE_TAC[s2n_cwk_freed; MAP; APPEND; MEM; s2n_blobv_data] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN MESON_TAC[]);;

(* After s2n_connection_wipe_keys on the connection with no keys: the live   *)
(* blocks of the new heap h' are those of h2                                 *)

let S2N_CW_POST_WK_TAC =
  S2N_CW_LIVE_NZ_TAC `h2:H` THEN
  SUBGOAL_THEN `live (h':H) = (live:H->(int64#num)list) (h2:H)`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = `(live:H->(int64#num)list) (h':H)`
      then SUBST1_TAC th else NO_TAC) THEN
    MATCH_MP_TAC FILTER_ALL THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
      `ALL (\(p,n:num). ~(p = word 0:int64))
           ((live:H->(int64#num)list) (h2:H))`)) THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; S2N_CW_FREED0] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b (live (h:H)) ==> MEM b (live (h':H))`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `live (h':H) = (live:H->(int64#num)list) (h2:H)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* Facts with word_and of numerals (the flags byte after s2n_stuffer_wipe    *)
(* with a known flags byte) in reduced form                                  *)

let S2N_CW_WORDRED_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> match t with
         Comb(Comb(Const("word_and",_),Comb(Const("word",_),a)),
              Comb(Const("word",_),b)) -> is_numeral a && is_numeral b
       | _ -> false)) (concl th)
    then CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV) th else th);;

(* ------------------------------------------------------------------------- *)
(* s2n_psk_parameters_wipe(conn + 1544) for the empty PSK list               *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_PPW_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_FILTER_T = prove
 (`!(l:(int64#num)list). FILTER (\(q,n:num). T) l = l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` PAIR_SURJECTIVE) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;
let ppw_vars = fst(strip_forall(concl S2N_CW_PPW_TH));;
let S2N_CW_PPW0_TH =
  let vs = ppw_vars in
  let name v = fst(dest_var v) in
  let spec_args = map (fun v ->
    match name v with
      "ad" -> `word 0:int64` | "asz" -> `word 0:int32`
    | "aal" -> `word 0:int32`
    | "len" -> `word 0:int32` | "es" -> `word 0:int32` | _ -> v) vs in
  let th = SPECL spec_args S2N_CW_PPW_TH in
  let keep = filter (fun v -> not(mem (name v)
                      ["ad";"asz";"aal";"len";"es"])) vs in
  GENL keep (SIMP_RULE[S2N_CW_FILTER_T; ARITH_EQ]
    (REWRITE_RULE[VAL_WORD_0; s2n_ppw_blobs; MAP; MEM; NOT_CLAUSES;
                  s2n_ppw_heap;
                  s2n_blobs_free_heap; ALL; APPEND] th));;

let S2N_CW_PPW_TAC ra hv contv k =
  let sv = S2N_CW_STATE k in
  let ag = vsubst [s2n_cw_conn 1568,`a:int64`]
            `read (memory :> bytes8 (a:int64)) s` in
  S2N_CW_SUB_HOOK_TAC
   (S2N_CW_ZP_TAC sv 1552 32 [1552,8; 1560,4; 1564,4; 1576,4; 1580,4])
   (S2N_CW_EX, S2N_CW_PPW0_TH)
   (s2n_cw_ilist S2N_CW_PPW0_TH
     ["params",s2n_cw_conn 1544; "ag",ag; "h",hv; "cont",contv;
      "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp])
   k THEN
  (*** the equation live h = FILTER (..) (live h) loops in rewriting ***)
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_comb(rhs(concl th)) &&
    (match fst(strip_comb(rhs(concl th))) with
       Const("FILTER",_) -> true | _ -> false) &&
    free_in (lhs(concl th)) (rhs(concl th)))));;

(* ------------------------------------------------------------------------- *)
(* s2n_async_offload_op_free(conn + 3648) for a zeroed operation (no         *)
(* callback)                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_AOF_TH =
  let th0 = S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th0)) in
  let name v = fst(dest_var v) in
  let spec_args = map (fun v ->
    match name v with
      "fp" -> `word 0:int64` | "r" -> `word 0:int32` | "n" -> `0`
    | "cr" -> `ka:int64` | "cl" -> `kl:num` | _ -> v) vs in
  let th = SPECL spec_args th0 in
  let keep = filter (fun v -> not(mem (name v) ["fp";"r";"n";"cr";"cl"])) vs in
  GENL keep
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (SIMP_RULE[ARITH_EQ; ADD_CLAUSES]
       (REWRITE_RULE[ALL] th)));;

let S2N_CW_AOF_TAC ra k =
  S2N_CW_SIM2_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_AOF_TH)
   [s2n_cw_conn 3648; `pc:num`; s2n_cw_ra ra; s2n_cw_sp; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* The flags word of the connection read as 64 bits, as the code does        *)

let S2N_CW_WZ = prove
 (`!n. word (n MOD 2 EXP 64):int32 = word n`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; MOD_MOD_EXP_MIN] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 32 = 32`] THEN
  MP_TAC(ISPEC `n:num` (INST_TYPE [`:32`,`:N`] WORD_MOD_SIZE)) THEN
  REWRITE_TAC[DIMINDEX_32]);;

let S2N_CW_B32_B64 = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s =
                 word_zx (read (memory :> bytes64 a) s):int32`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[ARITH_RULE `18446744073709551616 = 2 EXP 64`; S2N_CW_WZ] THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `4`; `read memory (s:armstate)`]
                READ_BYTES_MOD) THEN
  REWRITE_TAC[ARITH_RULE `8 * 4 = 32`; ARITH_RULE `MIN 8 4 = 4`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `read (bytes (a:int64,8)) (read memory (s:armstate))`
              (INST_TYPE [`:32`,`:N`] WORD_MOD_SIZE)) THEN
  REWRITE_TAC[DIMINDEX_32; ARITH]);;

let S2N_CW_FLAGS81 = prove
 (`!(x:int64) (fl:int32). fl = word_zx x /\ ~bit 0 fl
     ==> ~(word_and x (word 129) = word 129)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bit 0 (word_zx (x:int64):int32)` MP_TAC THENL
   [UNDISCH_TAC `word_and (x:int64) (word 129) = word 129` THEN
    BITBLAST_TAC;
    ASM_MESON_TAC[]]);;

(* The test of the managed I/O bits: the 64-bit load of the flags word has   *)
(* some value x64 whose bit 0 is that of the flags fl                        *)

let S2N_CW_FLAGS_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
    `?x64:int64. read (memory :> bytes64 (conn:int64)) s = x64`) MP_TAC THENL
   [EXISTS_TAC (vsubst [sv,`s:armstate`]
      `read (memory :> bytes64 (conn:int64)) s`) THEN REFL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x64:int64` ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(word_and (x64:int64) (word 129) = word 129)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CW_FLAGS81 THEN EXISTS_TAC `fl:int32` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`conn:int64`; sv] S2N_CW_B32_B64) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val (word_sub (word_and (x64:int64) (word 129)) (word 129))
                  = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* The program counter at the state sv, with its condition on the flags     *)
(* word fl resolved (zero extensions of the loaded word removed)             *)

let S2N_CW_PCRES_TAC sv extra =
  let pcl = mk_comb(`read PC`,sv) in
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = pcl
    then ASSUME_TAC(REWRITE_RULE (WORD_ZX_ZX_32_64 :: extra) th) else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_resize on an empty growable stuffer (data NULL, size and      *)
(* allocated size 0, cursors 0, flags 3): to 17413 bytes (a new block or the *)
(* error S2N_ERR_ALLOC), and to 0 (nothing changes). The blocks of the       *)
(* allocator are not at the address 0 (a hypothesis of both theorems).       *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_RSZ_TH0 =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_B3FLAGS = prove
 (`~bit 2 (word 3:byte) /\ bit 1 (word 3:byte)`,
  CONJ_TAC THEN BITBLAST_TAC);;

let S2N_CW_V17413 = prove
 (`val (word 17413:int32) = 17413`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CW_N17413 =
  CONJ (prove(`~(word 17413:int32 = word 0)`, CONV_TAC WORD_REDUCE_CONV))
   (CONJ (prove(`~(17413 < 0) /\ ~(17413 <= 0)`, ARITH_TAC))
         (prove(`MIN 0 17413 = 0`, REWRITE_TAC[MIN] THEN ARITH_TAC)));;

let s2n_cw_rsz_th n =
  let th0 = S2N_CW_RSZ_TH0 in
  let vs = fst(strip_forall(concl th0)) in
  let name v = fst(dest_var v) in
  let spec_args = map (fun v ->
    match name v with
      "n" -> n | "data" -> `word 0:int64` | "size" -> `word 0:int32`
    | "allocated" -> `word 0:int32` | "rc" -> `word 0:int32`
    | "wc" -> `word 0:int32` | "hwm" -> `word 0:int32` | "fl" -> `word 3:byte`
    | "v" -> `0` | _ -> v) vs in
  let keep = filter (fun v -> not(mem (name v)
    ["n";"data";"size";"allocated";"rc";"wc";"hwm";"fl";"v"])) vs in
  let nzh = `ALL (\(q,m:num). ~(q = word 0:int64))
                 ((live:H->(int64#num)list) (h:H))` in
  let th = SPECL spec_args th0 in
  let th1 = SIMP_RULE[ASSUME nzh; FILTER_ALL; S2N_CW_B3FLAGS;
                      VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL; ARITH_EQ;
                      WORD_EQ_0; BIT_WORD_0; NOT_CLAUSES; LE_REFL;
                      S2N_CW_V17413; S2N_CW_N17413; DE_MORGAN_THM;
                      OR_CLAUSES] th in
  GENL keep (DISCH nzh th1);;

let S2N_CW_RSZB_TH = s2n_cw_rsz_th `word 17413:int32`;;
let S2N_CW_RSZ0_TH = s2n_cw_rsz_th `word 0:int32`;;


let S2N_CW_RSZB_TAC ra hv contv hp h3v k =
  let sv = S2N_CW_STATE k in
  let g = vsubst [s2n_cw_conn 1888,`a:int64`]
           `read (memory :> bytes8 (a:int64)) s` in
  S2N_CW_SUB_HOOK_TAC
   (S2N_CW_W1_TAC sv THEN
    ALLOC_RESULT_TAC (mk_eq(mk_comb(mk_comb(`alloc:H->num->int64#H`,hv),
                                    `17413`),mk_pair(hp,h3v))))
   (S2N_CW_EX, S2N_CW_RSZB_TH)
   (s2n_cw_ilist S2N_CW_RSZB_TH
     ["stuffer",s2n_cw_conn 1872; "g",g; "h",hv; "cont",contv; "p",hp;
      "h1",h3v; "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp])
   k;;

(* s2n_free on a zero blob, with a further precondition tactic (the contents *)
(* of the live blocks of the current heap)                                   *)

let S2N_CW_FREE2_TAC off ra hv contv pre k =
  let bl = mk_comb(`word_add (conn:int64)`,
                   mk_comb(`word:num->int64`,mk_small_numeral off)) in
  let g = vsubst [mk_comb(`word_add (conn:int64)`,
                    mk_comb(`word:num->int64`,mk_small_numeral (off + 16))),
                  `a:int64`] `read (memory :> bytes8 (a:int64)) s` in
  let sv = S2N_CW_STATE k in
  S2N_CW_SUB_HOOK_TAC (S2N_CW_BLOB0_TAC sv off THEN pre sv)
   (S2N_CW_EX, S2N_CW_FREE_TH)
   (s2n_cw_ilist S2N_CW_FREE_TH
     ["b",bl; "data",`word 0:int64`; "size",`word 0:int32`;
      "allocated",`word 0:int32`; "g",g; "h",hv; "cont",contv; "h'",hv;
      "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp])
   k;;

let S2N_CW_RSZ0_TAC off ra hv contv hz h1z pre k =
  let sv = S2N_CW_STATE k in
  let g = vsubst [s2n_cw_conn (off + 16),`a:int64`]
           `read (memory :> bytes8 (a:int64)) s` in
  S2N_CW_SUB_HOOK_TAC
   (S2N_CW_W1_TAC sv THEN pre sv THEN
    ALLOC_RESULT_TAC (mk_eq(mk_comb(mk_comb(`alloc:H->num->int64#H`,hv),
                                    `0`),mk_pair(hz,h1z))))
   (S2N_CW_EX, S2N_CW_RSZ0_TH)
   (s2n_cw_ilist S2N_CW_RSZ0_TH
     ["stuffer",s2n_cw_conn off; "g",g; "h",hv; "cont",contv; "p",hz;
      "h1",h1z; "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp])
   k;;

(* s2n_ensure_memmove_trace(x0, x1, 40) with the arguments as in the         *)
(* registers X0 and X1 at the call state                                     *)

let S2N_CW_MM40_TH =
  let th = SPECL [`dst:int64`; `src:int64`; `word 40:int64`; `x:num`;
                  `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                  `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] S2N_CW_MM_TH in
  GENL [`dst:int64`; `src:int64`; `x:num`; `pc:num`; `returnaddress:int64`;
        `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`]
   (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th);;

(* s2n_ensure_memmove_trace(dst, src, 40) with explicit arguments            *)

let S2N_CW_MMR_TAC dst src ra k =
  S2N_CW_SIM2_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_MM40_TH)
   [dst; src; vsubst [src,`a:int64`] `read (memory :> bytes(a:int64,40)) s`;
    `pc:num`; s2n_cw_ra ra; s2n_cw_sp; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_set_config for the fresh connection, with the              *)
(* postcondition weakened to the return (the result is not tested)           *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_SC0_TH =
  let th0 = S2N_CN_SET_CONFIG_FRESH in
  let vs = fst(strip_forall(concl th0)) in
  let th = SPEC_ALL th0 in
  let hyps = lhand(concl th) in
  let ens = UNDISCH th in
  let args = snd(strip_comb(concl ens)) in
  let p = el 1 args and q = el 2 args and c = el 3 args in
  let s = `s:armstate` in
  let q' = mk_abs(s,`read PC (s:armstate) = returnaddress`) in
  let imp = prove(mk_forall(s,mk_imp(mk_comb(q,s),mk_comb(q',s))),
                  BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let epth = INST [`arm:armstate->armstate->bool`,
                   `step:armstate->armstate->bool`]
              (INST_TYPE [`:armstate`,`:A`]
                (ISPECL [p;c;q;q'] ENSURES_POSTCONDITION_THM)) in
  let th2 = MP epth (CONJ imp ens) in
  GENL vs (DISCH hyps th2);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_growable_alloc(stuffer, 0): a growable stuffer with no block  *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_GA_TH0 =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_STUFFER_GROWABLE_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_GA_TH =
  let th0 = S2N_CW_GA_TH0 in
  let vs = fst(strip_forall(concl th0)) in
  let name v = fst(dest_var v) in
  let spec_args = map (fun v ->
    match name v with "n" -> `word 0:int32` | _ -> v) vs in
  let keep = filter (fun v -> name v <> "n") vs in
  let th = SPECL spec_args th0 in
  GENL keep (SIMP_RULE[VAL_WORD_0; WORD_EQ_0; NOT_CLAUSES] th);;

let S2N_CW_GA_TAC off ra hv contv pz hz k =
  let sv = S2N_CW_STATE k in
  S2N_CW_SUB_HOOK_TAC (S2N_CW_W1_TAC sv)
   (S2N_CW_EX, S2N_CW_GA_TH)
   (s2n_cw_ilist S2N_CW_GA_TH
     ["stuffer",s2n_cw_conn off; "h",hv; "cont",contv; "p",pz; "h1",hz;
      "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp])
   k;;

(* ------------------------------------------------------------------------- *)
(* s2n_psk_parameters_init(conn + 1544)                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_PI_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_PI_TAC off ra hv contv k =
  S2N_CW_SUB_HOOK_TAC ALL_TAC
   (S2N_CW_EX, S2N_CW_PI_TH)
   (s2n_cw_ilist S2N_CW_PI_TH
     ["params",s2n_cw_conn off; "h",hv; "cont",contv;
      "returnaddress",s2n_cw_ra ra; "stackpointer",s2n_cw_sp])
   k;;

(* ------------------------------------------------------------------------- *)
(* The proof, in stages (each leaves the success path as its only goal).     *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_A0_TAC =
  S2N_CW_INTRO_TAC THEN S2N_CW_PREP_TAC THEN S2N_CW_INIT0_TAC THEN
  S2N_CW_INIT1_TAC THEN S2N_CW_INIT2_TAC THEN S2N_CW_INIT3_TAC THEN
  S2N_CW_INIT4_TAC THEN S2N_CW_TIES_TAC THEN
  SUBGOAL_THEN `~(val (conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val (p2:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val (p1:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

let S2N_CW_A1_TAC =
  ARM_STEPS_TAC S2N_CW_EX (1--33) THEN
  S2N_CW_HHW_TAC 34 THEN S2N_CW_ERRS_TAC THEN
  ARM_STEPS_TAC S2N_CW_EX (35--41) THEN
  S2N_CW_PW_TAC 42;;

(* The first call of s2n_crypto_parameters_new                               *)

let S2N_CW_A2_TAC =
  ABBREV_TAC `pw1 = read (memory :> bytes(p1:int64,560)) s42` THEN
  ABBREV_TAC `pw2 = read (memory :> bytes(p2:int64,496)) s42` THEN
  S2N_CW_ZP_TAC `s42:armstate` 168 16 [168,8; 176,8] THEN
  ARM_STEPS_TAC S2N_CW_EX (43--49) THEN
  MP_TAC(ISPEC `(alloc:H->num->int64#H) (h:H) 952` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `cp1:int64` (X_CHOOSE_THEN `h1:H` ASSUME_TAC)) THEN
  ASM_CASES_TAC `cp1:int64 = word 0` THENL
   [S2N_CW_CPN1_TAC 50 THEN S2N_CW_ERRS_TAC;
    S2N_CW_CPN1_TAC 50 THEN S2N_CW_CPN_FAIL_TAC `h:H` `cp1:int64` `h1:H`];;

(* After the first call: the new block, then the second call                 *)

let S2N_CW_A3_TAC =
  S2N_CW_NEW_BLOCK_TAC `cp1:int64` THEN
  S2N_CW_BLOCK_APART_GEN_TAC (FIRST_ASSUM ACCEPT_TAC) `cp1:int64` `952` THEN
  SUBGOAL_THEN `m'''':num = m'''` (fun th -> SUBST_ALL_TAC th) THENL
   [ACCEPT_TAC
     (TRANS (SYM(ASSUME
        `read (memory :> bytes(ka:int64,kl:num)) s50 = m''''`))
            (ASSUME `read (memory :> bytes(ka:int64,kl:num)) s50 = m'''`));
    ALL_TAC] THEN
  ABBREV_TAC `cv1 = read (memory :> bytes(cp1:int64,952)) s50` THEN
  SUBGOAL_THEN `?s:armstate. read (memory :> bytes(ea:int64,el:num)) s = ev /\
                (heap_repr:H->armstate->bool) h1 s` ASSUME_TAC THENL
   [EXISTS_TAC `s50:armstate` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b (live (h:H)) ==> MEM b (live (h1:H))`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!q:int64 m:num. MEM (q,m) (live (h:H)) ==> ~(q = cp1)`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_comb(concl th) &&
         (try string_of_term(concl th) =
              "ALL (\\(q,m). ~(q = cp1)) (live h)" with _ -> false)
      then MP_TAC th THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
           NO_TAC
      else NO_TAC);
    ALL_TAC] THEN
  S2N_CW_LIVE_REGIONS_TAC `h1:H` THEN
  ARM_STEPS_TAC S2N_CW_EX (51--56) THEN
  MP_TAC(ISPEC `(alloc:H->num->int64#H) (h1:H) 952` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `cp2:int64` (X_CHOOSE_THEN `h2:H` ASSUME_TAC)) THEN
  ASM_CASES_TAC `cp2:int64 = word 0` THENL
   [S2N_CW_CPN2_TAC 57 THEN S2N_CW_ERRS_TAC;
    S2N_CW_CPN2_TAC 57 THEN S2N_CW_CPN_FAIL_TAC `h1:H` `cp2:int64` `h2:H`];;

(* After the second call: the new block, s2n_connection_wipe_keys            *)

let S2N_CW_A4_TAC =
  S2N_CW_NEW_BLOCK_TAC `cp2:int64` THEN
  SUBGOAL_THEN `m''''':num = m''''` (fun th -> SUBST_ALL_TAC th) THENL
   [ACCEPT_TAC
     (TRANS (SYM(ASSUME
        `read (memory :> bytes(ka:int64,kl:num)) s57 = m'''''`))
            (ASSUME `read (memory :> bytes(ka:int64,kl:num)) s57 = m''''`));
    ALL_TAC] THEN
  SUBGOAL_THEN `(ko:num->K) m'' = ko m` ASSUME_TAC THENL
   [MP_TAC(ASSUME `s2n_hmac_frame
                    (mdr:num->int64->num->byte list->bool) (ko:num->K) m'
                    [ictx:int64] m''`) THEN
    MP_TAC(ASSUME `s2n_handshake_hashes_frame_gcc13_O2
                    (mdr:num->int64->num->byte list->bool) (ko:num->K) m
                    (s2n_handshake_hashes_ctxs_gcc13_O2 (hctx:num->int64))
                    m'`) THEN
    REWRITE_TAC[s2n_hmac_frame; s2n_handshake_hashes_frame_gcc13_O2] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(xv:num->int64->x509_obj option) m'' = xv m` ASSUME_TAC THENL
   [ACCEPT_TAC
     (MP (SPECL [`m'':num`; `m:num`]
            (ASSUME `!m1 m2. (ko:num->K) m1 = ko m2
                             ==> (xv:num->int64->x509_obj option) m1 =
                                 xv m2`))
         (ASSUME `(ko:num->K) m'' = ko m`));
    ALL_TAC] THEN
  S2N_CW_BLOCK_APART_GEN_TAC (FIRST_ASSUM ACCEPT_TAC) `cp2:int64` `952` THEN
  ABBREV_TAC `cv2 = read (memory :> bytes(cp2:int64,952)) s57` THEN
  SUBGOAL_THEN `?s:armstate. read (memory :> bytes(ea:int64,el:num)) s = ev /\
                (heap_repr:H->armstate->bool) h2 s` ASSUME_TAC THENL
   [EXISTS_TAC `s57:armstate` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b (live (h:H)) ==> MEM b (live (h2:H))`
   ASSUME_TAC THENL [S2N_CW_MEM_PROVE_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!q:int64 m:num. MEM (q,m) (live (h:H)) ==> ~(q = cp2)`
   ASSUME_TAC THENL
   [SUBGOAL_THEN `!q:int64 m:num. MEM (q,m) (live (h1:H)) ==> ~(q = cp2)`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_comb(concl th) &&
           (try string_of_term(concl th) =
                "ALL (\\(q,m). ~(q = cp2)) (live h1)" with _ -> false)
        then MP_TAC th THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
             NO_TAC
        else NO_TAC);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`bq:int64`; `bm:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`bq:int64`; `bm:num`] o
      check (fun th -> concl th =
        `!q:int64 m:num. MEM (q,m) (live (h1:H)) ==> ~(q = cp2)`)) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(bq:int64,bm:num)` o
        check (fun th -> concl th =
          `!b:int64#num. MEM b (live (h:H)) ==> MEM b (live (h1:H))`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ARM_STEPS_TAC S2N_CW_EX (58--62) THEN
  S2N_CW_ZP_TAC `s62:armstate` 592 560
    [592,8; 608,8; 656,8; 760,8; 864,8; 1032,8; 1080,8] THEN
  S2N_CW_ZB_TAC `s62:armstate` 592 560
    [680,24; 704,24; 728,24; 784,24; 808,24; 832,24; 912,24; 936,24;
     960,24; 1128,24; 1032,48; 1080,48] THEN
  S2N_CW_ZB_TAC `s62:armstate` 2648 128
    [2680,24; 2648,24; 2704,24; 2728,24; 2752,24] THEN
  S2N_CW_WK_TIES_TAC THEN
  S2N_CW_WK_TAC 0x5d614 `h2:H` S2N_CW_CONT3C `m'''':num`
    S2N_CW_WK_PRE_TAC 63;;

(* ------------------------------------------------------------------------- *)
(* After s2n_connection_wipe_keys: the wipes of the stuffers                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_FLRD off = vsubst [s2n_cw_conn (off + 36),`a:int64`]
                        `read (memory :> bytes8 (a:int64)) s`;;

let S2N_CW_B0_TAC =
  S2N_CW_POST_WK_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th =
    `live (h':H) =
     FILTER (\(q,n:num). ~MEM q (s2n_cwk_freed (word 0:int64) 0
                                  [0;0;0;0;0;0;0;0;0;0;0]))
            ((live:H->(int64#num)list) (h2:H))`)) THEN
  S2N_CW_BLOB_TAC 1816 `ab:num` `s63:armstate` THEN
  S2N_CW_BLOB_TAC 4000 `tb:num` `s63:armstate` THEN
  S2N_CW_BLOB_TAC 1632 `hb:num` `s63:armstate`;;

let S2N_CW_B1_TAC =
  ARM_STEPS_TAC S2N_CW_EX (64--68) THEN
  S2N_CW_SW_TAC 1816 `s2n_blobv_data ab` 0x5d628 69 THEN
  ARM_STEPS_TAC S2N_CW_EX (70--73) THEN
  S2N_CW_SWF_TAC 4000 `s2n_blobv_data tb` (S2N_CW_FLRD 4000) 0x5d638 74 THEN
  ARM_STEPS_TAC S2N_CW_EX (75--78) THEN
  S2N_CW_SWF_TAC 1872 `word 0:int64` `word 3:byte` 0x5d648 79;;

let S2N_CW_B2_TAC =
  ARM_STEPS_TAC S2N_CW_EX (80--85) THEN
  S2N_CW_ZP_TAC `s85:armstate` 4160 40 [4160,8; 4192,4] THEN
  S2N_CW_ZB_TAC `s85:armstate` 4160 40 [4160,24] THEN
  S2N_CW_SWF_TAC 4160 `word 0:int64` (S2N_CW_FLRD 4160) 0x5d660 86 THEN
  ARM_STEPS_TAC S2N_CW_EX (87--90) THEN
  S2N_CW_BLOB0_TAC `s90:armstate` 2752 THEN
  S2N_CW_BZ_TAC 2752 0x5d670 91 THEN
  ARM_STEPS_TAC S2N_CW_EX (92--95) THEN
  S2N_CW_SW_TAC 1632 `s2n_blobv_data hb` 0x5d680 96 THEN
  ARM_STEPS_TAC S2N_CW_EX (97--100) THEN
  S2N_CW_SWF_TAC 1672 `word 0:int64` `word 3:byte` 0x5d690 101 THEN
  ARM_STEPS_TAC S2N_CW_EX (102--105) THEN
  S2N_CW_SWF_TAC 1752 `word 0:int64` `word 3:byte` 0x5d6a0 106;;

(* The two calls of s2n_stuffer_free                                         *)

let S2N_CW_CC3 = S2N_CW_CONT3C;;

let S2N_CW_B3_TAC =
  ARM_STEPS_TAC S2N_CW_EX (107--109) THEN
  S2N_CW_SFREE_TAC 4160 0x5d6ac `h':H` S2N_CW_CC3 110 THEN
  ARM_STEPS_TAC S2N_CW_EX (111--114) THEN
  S2N_CW_ZB_TAC `s114:armstate` 1712 40 [1712,24] THEN
  S2N_CW_SFREE_TAC 1712 0x5d6bc `h':H` S2N_CW_CC3 115;;

(* The PSK parameters, the async offload operation, the managed I/O bits     *)

let S2N_CW_B4_TAC =
  ARM_STEPS_TAC S2N_CW_EX (116--119) THEN
  S2N_CW_PPW_TAC 0x5d6cc `h':H` S2N_CW_CC3 120 THEN
  ARM_STEPS_TAC S2N_CW_EX (121--123) THEN
  S2N_CW_ZP_TAC `s123:armstate` 3648 120 [3672,8] THEN
  S2N_CW_AOF_TAC 0x5d6d8 124 THEN
  S2N_CW_FLAGS_TAC `s124:armstate` THEN
  ARM_STEPS_TAC S2N_CW_EX (125--132) THEN
  S2N_CW_PCRES_TAC `s132:armstate` [ASSUME `~bit 8 (fl:int32)`] THEN
  ARM_STEPS_TAC S2N_CW_EX [133] THEN
  S2N_CW_PCRES_TAC `s133:armstate` [ASSUME `~bit 7 (fl:int32)`] THEN
  ARM_STEPS_TAC S2N_CW_EX (134--135) THEN
  S2N_CW_ZB_TAC `s135:armstate` 3792 64 [3792,24; 3824,24] THEN
  S2N_CW_ZB_TAC `s135:armstate` 4040 72 [4040,24; 4064,24; 4088,24];;

(* The nine calls of s2n_free                                                *)

let S2N_CW_B5_TAC =
  S2N_CW_FREE_TAC 3792 0x5d744 `h':H` S2N_CW_CC3 136 THEN
  ARM_STEPS_TAC S2N_CW_EX (137--139) THEN
  S2N_CW_FREE_TAC 2648 0x5d750 `h':H` S2N_CW_CC3 140 THEN
  ARM_STEPS_TAC S2N_CW_EX (141--143) THEN
  S2N_CW_FREE_TAC 4040 0x5d75c `h':H` S2N_CW_CC3 144 THEN
  ARM_STEPS_TAC S2N_CW_EX (145--147) THEN
  S2N_CW_FREE_TAC 2704 0x5d768 `h':H` S2N_CW_CC3 148 THEN
  ARM_STEPS_TAC S2N_CW_EX (149--151) THEN
  S2N_CW_FREE_TAC 2728 0x5d774 `h':H` S2N_CW_CC3 152 THEN
  ARM_STEPS_TAC S2N_CW_EX (153--156) THEN
  S2N_CW_FREE_TAC 4128 0x5d784 `h':H` S2N_CW_CC3 157 THEN
  ARM_STEPS_TAC S2N_CW_EX (158--160) THEN
  S2N_CW_FREE_TAC 3824 0x5d790 `h':H` S2N_CW_CC3 161 THEN
  ARM_STEPS_TAC S2N_CW_EX (162--164) THEN
  S2N_CW_FREE_TAC 4064 0x5d79c `h':H` S2N_CW_CC3 165 THEN
  ARM_STEPS_TAC S2N_CW_EX (166--168) THEN
  S2N_CW_FREE_TAC 4088 0x5d7a8 `h':H` S2N_CW_CC3 169;;

(* After the resize of handshake.io: the new block p3, its facts            *)

let S2N_CW_CONT4C =
  `s2n_cw_upd (s2n_cw_upd (s2n_cw_upd (s2n_cw_upd (s2n_cw_upd cont
     (p1:int64,560) pw1) (p2:int64,496) pw2) (cp1:int64,952) cv1)
     (cp2:int64,952) cv2) (p3:int64,17413) cv3`;;

let S2N_CW_B6_TAC =
  S2N_CW_NEW_BLOCK_TAC `p3:int64` THEN
  S2N_CW_BLOCK_APART_GEN_TAC (FIRST_ASSUM ACCEPT_TAC) `p3:int64` `17413` THEN
  ABBREV_TAC `cv3 = read (memory :> bytes(p3:int64,17413)) s174` THEN
  SUBGOAL_THEN `?s:armstate. read (memory :> bytes(ea:int64,el:num)) s = ev /\
                (heap_repr:H->armstate->bool) h3 s` ASSUME_TAC THENL
   [EXISTS_TAC `s174:armstate` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b (live (h:H)) ==> MEM b (live (h3:H))`
   ASSUME_TAC THENL [S2N_CW_MEM_PROVE_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!q:int64 m:num. MEM (q,m) (live (h:H)) ==> ~(q = p3)`
   ASSUME_TAC THENL
   [SUBGOAL_THEN `!q:int64 m:num. MEM (q,m) (live (h':H)) ==> ~(q = p3)`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_comb(concl th) &&
           (try string_of_term(concl th) =
                "ALL (\\(q,m). ~(q = p3)) (live h')" with _ -> false)
        then MP_TAC th THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
             NO_TAC
        else NO_TAC);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`bq:int64`; `bm:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`bq:int64`; `bm:num`] o
      check (fun th -> concl th =
        `!q:int64 m:num. MEM (q,m) (live (h':H)) ==> ~(q = p3)`)) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(bq:int64,bm:num)` o
        check (fun th -> concl th =
          `!b:int64#num. MEM b (live (h:H)) ==> MEM b (live (h':H))`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  S2N_CW_LIVE_NZ_TAC `h3:H`;;

(* The contents of the live blocks of h3 at sv, with the new block p3        *)

let S2N_CW_CONT4_PRE_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
   (subst [S2N_CW_CONT4C,`cc:int64#num->num`]
   `ALL (\blk. read (memory :> bytes blk) s = cc blk)
        ((live:H->(int64#num)list) (h3:H))`)) ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV
      [ASSUME `(live:H->(int64#num)list) (h3:H) =
               CONS (p3:int64,17413) (live (h':H))`] THEN
    REWRITE_TAC[ALL] THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_cw_upd] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_CW_ALL_UPD THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The six saves of the stuffers on the stack, the zeroing of the connection *)
(* and the configuration                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_NZSP_TAC ks =
  MAP_EVERY (fun k ->
    MP_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]
            (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral k]
                   S2N_CW_NZ_SP)) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC) ks;;

let S2N_CW_PCNZ_TAC sv k =
  S2N_CW_PCRES_TAC sv
   [VAL_EQ_0; ASSUME (mk_neg(mk_eq(s2n_cw_stk k,`word 0:int64`)))];;

let S2N_CW_C1_TAC =
  S2N_CW_NZSP_TAC [1424; 1464; 1504; 1544; 1584; 1624] THEN
  ARM_STEPS_TAC S2N_CW_EX (189--198) THEN
  S2N_CW_MMR_TAC (s2n_cw_stk 1424) (s2n_cw_conn 1816) 0x5d80c 199 THEN
  ARM_STEPS_TAC S2N_CW_EX [200] THEN
  S2N_CW_PCNZ_TAC `s200:armstate` 1424 THEN
  ARM_STEPS_TAC S2N_CW_EX (201--205) THEN
  S2N_CW_MMR_TAC (s2n_cw_stk 1464) (s2n_cw_conn 4000) 0x5d824 206 THEN
  ARM_STEPS_TAC S2N_CW_EX [207] THEN
  S2N_CW_PCNZ_TAC `s207:armstate` 1464 THEN
  ARM_STEPS_TAC S2N_CW_EX (208--212) THEN
  S2N_CW_MMR_TAC (s2n_cw_stk 1504) (s2n_cw_conn 1872) 0x5d83c 213 THEN
  ARM_STEPS_TAC S2N_CW_EX [214] THEN
  S2N_CW_PCNZ_TAC `s214:armstate` 1504 THEN
  ARM_STEPS_TAC S2N_CW_EX (215--219) THEN
  S2N_CW_MMR_TAC (s2n_cw_stk 1544) (s2n_cw_conn 1632) 0x5d854 220 THEN
  ARM_STEPS_TAC S2N_CW_EX [221] THEN
  S2N_CW_PCNZ_TAC `s221:armstate` 1544 THEN
  ARM_STEPS_TAC S2N_CW_EX (222--226) THEN
  S2N_CW_MMR_TAC (s2n_cw_stk 1584) (s2n_cw_conn 1672) 0x5d86c 227 THEN
  ARM_STEPS_TAC S2N_CW_EX [228] THEN
  S2N_CW_PCNZ_TAC `s228:armstate` 1584 THEN
  ARM_STEPS_TAC S2N_CW_EX (229--233) THEN
  S2N_CW_MMR_TAC (s2n_cw_stk 1624) (s2n_cw_conn 1752) 0x5d884 234 THEN
  ARM_STEPS_TAC S2N_CW_EX [235] THEN
  S2N_CW_PCNZ_TAC `s235:armstate` 1624;;

(* The thread-local block is apart from the GOT slot of __tls_get_addr and  *)
(* from the stack traces flag (as separate facts: the simulation needs them  *)
(* to keep the facts about those slots across the stores of an error report) *)

let S2N_CW_TLSAPART_TAC =
  MAP_EVERY (fun (a,n) ->
    SUBGOAL_THEN (list_mk_icomb "nonoverlapping"
      [`(tlsb:int64,36)`; mk_pair(mk_comb(`word:num->int64`,
         mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral a)),
                                mk_small_numeral n)]) MP_TAC THENL
     [NONOVERLAPPING_TAC;
      REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_TAC])
   [1047856,8; 1147304,1];;

(* The PLT stub with the page of its ADRP normalized before the GOT load     *)

let S2N_CW_PLT2_TAC k =
  ARM_STEPS_TAC S2N_CW_EX [k + 1] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CW_EX [k + 2] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CW_EX ((k + 3)--(k + 4));;

(* The error report of the connection with a NULL configuration (the joined  *)
(* report at 238, as S2N_JOINED_ERROR_REPORT_TAC with S2N_CW_PLT2_TAC)       *)

let S2N_CW_CFG0_REPORT_TAC =
  S2N_CW_TLSAPART_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_CW_EX [238] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CW_EX (239--240) THEN S2N_PLT_TAC S2N_CW_EX 240 THEN
  S2N_CALL_TAC "tls_dbg" S2N_CW_EX [`read X30 s`] 245 THEN
  ARM_STEPS_TAC S2N_CW_EX (246--248) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CW_EX (249--253) THEN
  ARM_STEPS_TAC S2N_CW_EX [254] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CW_EX (255--256) THEN S2N_CW_PLT2_TAC 256 THEN
  S2N_CALL_TAC "tls_errno" S2N_CW_EX [`read X30 s`] 261 THEN
  ARM_STEPS_TAC S2N_CW_EX (262--266) THEN
  S2N_CALCULATE_STACKTRACE_TAC S2N_CW_EX [`pc:num`; `read X30 s`] 267;;

(* memset(conn, 0, 4280) through the PLT                                     *)

let S2N_CW_BYTES_ZERO = prove
 (`!(a:int64) n s.
      (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_CW_MEMSET_TAC =
  FIRST_ASSUM(fun th ->
    if s2n_cw_is_head "memset_contract" th
    then LABEL_TAC "memset" (REWRITE_RULE[memset_contract] th)
    else NO_TAC) THEN
  S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_CW_EX (238--241) THEN
  S2N_CW_PLT2_TAC 241 THEN
  S2N_CALL_TAC "memset" S2N_CW_EX
   [`conn:int64`; `word 0:int64`; `word 4280:int64`; `read X30 s`] 246 THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_CW_BYTES_ZERO o
    REWRITE_RULE[WORD_ZX_0] o check (fun th -> is_forall(concl th) &&
      (try is_eq(snd(dest_imp(snd(strip_forall(concl th)))))
       with _ -> false)));;

(* ------------------------------------------------------------------------- *)
(* The stores after the zeroing and the call of s2n_connection_set_config    *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_SC_PIECES_TAC sv =
  MAP_EVERY (fun (k,len) ->
    MP_TAC(SPECL [`conn:int64`; `4280`; mk_small_numeral k;
                  mk_small_numeral len; sv] S2N_CW_ZERO_SUB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
      DISCH_THEN(fun th ->
        ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                    (REWRITE_RULE[WORD_ADD_0] th)))])
   [0,92; 96,1940; 2040,24; 2066,2214];;

let S2N_CW_ZX2 = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_CW_MODE_NORM_TAC sv =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c &&
       lhand c = vsubst [sv,`s:armstate`]
                  `read (memory :> bytes32 (word_add conn (word 92))) s`
    then ASSUME_TAC(REWRITE_RULE[S2N_CW_ZX2] th) else NO_TAC);;

(* s2n_connection_set_config(conn, config) on the zeroed connection          *)

let S2N_CW_SC_TAC ra k =
  W(fun (asl,_) ->
    let sv = S2N_CW_STATE k in
    let m = S2N_CW_VALUE asl `read (memory :> bytes(ka:int64,kl:num))` sv in
    S2N_CW_SIM2_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_SC0_TH)
     [`conn:int64`; `config:int64`; `mode:int32`; `word 20:int32`;
      `word 8087:int16`; m; `pc:num`; s2n_cw_ra ra; s2n_cw_sp; `xnf:int64`;
      `snf:int64`; `xcf:int64`; `xpf:int64`; `x9f:int64`; `sk:num`;
      `ka:int64`; `kl:num`; `xv:num->int64->x509_obj option`; `xo:num->K`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);;

(* The restores of the six stuffers from the stack (the addresses in conn    *)
(* are not NULL: facts of the earlier stages)                                *)

let S2N_CW_PCNZC_TAC sv k =
  S2N_CW_PCRES_TAC sv
   [VAL_EQ_0; ASSUME (mk_neg(mk_eq(s2n_cw_conn k,`word 0:int64`)))];;

let S2N_CW_C2_TAC =
  ARM_STEPS_TAC S2N_CW_EX (257--260) THEN
  S2N_CW_MMR_TAC (s2n_cw_conn 1816) (s2n_cw_stk 1424) 0x5d8d4 261 THEN
  ARM_STEPS_TAC S2N_CW_EX [262] THEN
  S2N_CW_PCNZC_TAC `s262:armstate` 1816 THEN
  ARM_STEPS_TAC S2N_CW_EX (263--266) THEN
  S2N_CW_MMR_TAC (s2n_cw_conn 4000) (s2n_cw_stk 1464) 0x5d8e8 267 THEN
  ARM_STEPS_TAC S2N_CW_EX [268] THEN
  S2N_CW_PCNZC_TAC `s268:armstate` 4000 THEN
  ARM_STEPS_TAC S2N_CW_EX (269--272) THEN
  S2N_CW_MMR_TAC (s2n_cw_conn 1872) (s2n_cw_stk 1504) 0x5d8fc 273 THEN
  ARM_STEPS_TAC S2N_CW_EX [274] THEN
  S2N_CW_PCNZC_TAC `s274:armstate` 1872 THEN
  ARM_STEPS_TAC S2N_CW_EX (275--278) THEN
  S2N_CW_MMR_TAC (s2n_cw_conn 1632) (s2n_cw_stk 1544) 0x5d910 279 THEN
  ARM_STEPS_TAC S2N_CW_EX [280] THEN
  S2N_CW_PCNZC_TAC `s280:armstate` 1632 THEN
  ARM_STEPS_TAC S2N_CW_EX (281--284) THEN
  S2N_CW_MMR_TAC (s2n_cw_conn 1672) (s2n_cw_stk 1584) 0x5d924 285 THEN
  ARM_STEPS_TAC S2N_CW_EX [286] THEN
  S2N_CW_PCNZC_TAC `s286:armstate` 1672 THEN
  ARM_STEPS_TAC S2N_CW_EX (287--290) THEN
  S2N_CW_MMR_TAC (s2n_cw_conn 1752) (s2n_cw_stk 1624) 0x5d938 291 THEN
  ARM_STEPS_TAC S2N_CW_EX [292] THEN
  S2N_CW_PCNZC_TAC `s292:armstate` 1752;;

(* A GOT slot whose contents the statement does not fix: name the value read *)
(* there at the state sv (in both forms of the address)                      *)

let S2N_CW_GOT_TAC addr sv gv =
  let w = mk_comb(`word:num->int64`,
                  mk_binop `(+):num->num->num` `pc:num`
                           (mk_small_numeral addr)) in
  let rd = vsubst [sv,`s:armstate`]
            (vsubst [w,`w:int64`] `read (memory :> bytes64 w) s`) in
  SUBGOAL_THEN (mk_exists(gv,mk_eq(rd,gv)))
   (X_CHOOSE_THEN gv (fun th ->
      ASSUME_TAC th THEN
      ASSUME_TAC(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV
        (REWR_CONV(INST_TYPE [`:64`,`:N`] WORD_ADD)))) th))) THENL
   [EXISTS_TAC rd THEN REFL_TAC; ALL_TAC];;

(* s2n_handshake_require_all_hashes(conn + 1872)                             *)

let S2N_CW_RAH_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CW_RAH_TAC off ra k =
  S2N_CW_SIM2_TAC (S2N_CW_LEN, S2N_CW_EX, S2N_CW_RAH_TH)
   [s2n_cw_conn off; `pc:num`; s2n_cw_ra ra] k;;

(* The byte at an address that the statement does not fix                    *)

let S2N_CW_GHOST8_TAC av sv bv =
  let rd = vsubst [av,`a:int64`; sv,`s:armstate`]
            `read (memory :> bytes8 (a:int64)) s` in
  SUBGOAL_THEN (mk_exists(bv,mk_eq(rd,bv)))
   (X_CHOOSE_THEN bv ASSUME_TAC) THENL
   [EXISTS_TAC rd THEN REFL_TAC; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The glue between the stages: the resize of handshake.io (to 17413 bytes   *)
(* and the two to 0), the test of the configuration and the later calls      *)
(* ------------------------------------------------------------------------- *)

let S2N_CW_B5B_TAC =
  ARM_STEPS_TAC S2N_CW_EX (170--173) THEN
  MP_TAC(ISPEC `(alloc:H->num->int64#H) (h':H) 17413` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `p3:int64` (X_CHOOSE_THEN `h3:H` ASSUME_TAC)) THEN
  S2N_CW_LIVE_NZ_TAC `h':H` THEN S2N_CW_LIVE_REGIONS_TAC `h':H` THEN
  ASM_CASES_TAC `p3:int64 = word 0` THENL
   [S2N_CW_RSZB_TAC 0x5d7b8 `h':H` S2N_CW_CC3 `p3:int64` `h3:H` 174 THEN
    S2N_CW_ERRS_TAC;
    S2N_CW_RSZB_TAC 0x5d7b8 `h':H` S2N_CW_CC3 `p3:int64` `h3:H` 174];;

let S2N_CW_B7_TAC =
  ARM_STEPS_TAC S2N_CW_EX (175--177) THEN
  S2N_CW_FREE2_TAC 2752 0x5d7c4 `h3:H` S2N_CW_CONT4C S2N_CW_CONT4_PRE_TAC
                   178 THEN
  MP_TAC(ISPEC `(alloc:H->num->int64#H) (h3:H) 0` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `pz:int64` (X_CHOOSE_THEN `hz:H` ASSUME_TAC)) THEN
  ARM_STEPS_TAC S2N_CW_EX (179--182) THEN
  S2N_CW_WORDRED_TAC THEN
  S2N_CW_RSZ0_TAC 1672 0x5d7d4 `h3:H` S2N_CW_CONT4C `pz:int64` `hz:H`
                  (fun sv -> ALL_TAC) 183 THEN
  ARM_STEPS_TAC S2N_CW_EX (184--187) THEN
  S2N_CW_RSZ0_TAC 1752 0x5d7e4 `h3:H` S2N_CW_CONT4C `pz:int64` `hz:H`
                  (fun sv -> ALL_TAC) 188;;

(* The test of the configuration saved on the stack: NULL is an error        *)

let S2N_CW_C1B_TAC =
  ARM_STEPS_TAC S2N_CW_EX (236--237) THEN
  ASM_CASES_TAC `config:int64 = word 0` THENL
   [S2N_CW_PCRES_TAC `s237:armstate`
      [VAL_EQ_0; ASSUME `config:int64 = word 0`] THEN
    S2N_CW_CFG0_REPORT_TAC THEN S2N_CW_ERR_PATH_TAC;
    S2N_CW_PCRES_TAC `s237:armstate`
      [VAL_EQ_0; ASSUME `~(config:int64 = word 0)`]];;

(* The zeroing of the connection and the call of s2n_connection_set_config   *)

let S2N_CW_D1_TAC =
  S2N_CW_MEMSET_TAC THEN
  S2N_CW_SC_PIECES_TAC `s246:armstate` THEN
  ARM_STEPS_TAC S2N_CW_EX (247--255) THEN
  S2N_CW_MODE_NORM_TAC `s255:armstate` THEN
  S2N_CW_SC_TAC 0x5d8c4 256;;

(* The allocation of the stuffer in, the stores of the saved fields and the  *)
(* call of s2n_psk_parameters_init                                           *)

let S2N_CW_D2_TAC =
  ARM_STEPS_TAC S2N_CW_EX (293--295) THEN
  S2N_CW_GA_TAC 1712 0x5d948 `h3:H` S2N_CW_CONT4C `pz:int64` `hz:H` 296 THEN
  ARM_STEPS_TAC S2N_CW_EX (297--298) THEN S2N_ADRP_TAC THEN
  S2N_CW_GOT_TAC 1048104 `s298:armstate` `g1:int64` THEN
  ARM_STEPS_TAC S2N_CW_EX [299] THEN
  ARM_STEPS_TAC S2N_CW_EX (300--311) THEN
  S2N_CW_PI_TAC 1544 0x5d984 `h3:H` S2N_CW_CONT4C 312;;

(* The last call, the protocol version bytes and the epilogue                *)

let S2N_CW_D3_TAC =
  ARM_STEPS_TAC S2N_CW_EX (313--319) THEN
  S2N_CW_RAH_TAC 1872 0x5d9a0 320 THEN
  ARM_STEPS_TAC S2N_CW_EX (321--322) THEN S2N_ADRP_TAC THEN
  S2N_CW_GOT_TAC 1048344 `s322:armstate` `g2:int64` THEN
  ARM_STEPS_TAC S2N_CW_EX (323--324) THEN S2N_ADRP_TAC THEN
  S2N_CW_GOT_TAC 1048136 `s324:armstate` `g3:int64` THEN
  ARM_STEPS_TAC S2N_CW_EX (325--326) THEN
  S2N_CW_GHOST8_TAC `g2:int64` `s326:armstate` `b2:byte` THEN
  S2N_CW_GHOST8_TAC `g3:int64` `s326:armstate` `b3:byte` THEN
  ARM_STEPS_TAC S2N_CW_EX (327--345) THEN
  S2N_CW_ERR_END_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_WIPE_FRESH = prove
 (S2N_CN_WIPE_FRESH_STMT,
  S2N_CW_A0_TAC THEN S2N_CW_A1_TAC THEN S2N_CW_A2_TAC THEN S2N_CW_A3_TAC THEN
  S2N_CW_A4_TAC THEN S2N_CW_B0_TAC THEN S2N_CW_B1_TAC THEN
  S2N_CW_WORDRED_TAC THEN S2N_CW_B2_TAC THEN S2N_CW_B3_TAC THEN
  S2N_CW_B4_TAC THEN S2N_CW_B5_TAC THEN S2N_CW_B5B_TAC THEN
  S2N_CW_B6_TAC THEN S2N_CW_B7_TAC THEN S2N_CW_C1_TAC THEN
  S2N_CW_C1B_TAC THEN S2N_CW_D1_TAC THEN S2N_CW_C2_TAC THEN
  S2N_CW_D2_TAC THEN S2N_CW_D3_TAC);;
