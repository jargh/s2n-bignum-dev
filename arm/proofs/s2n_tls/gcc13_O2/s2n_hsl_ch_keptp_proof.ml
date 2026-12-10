(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the statements of s2n_hsl_ch_keptp_spec.ml: the parts of the    *)
(* invariant that the handler of the ClientHello keeps. Each part has the    *)
(* same proof: the agreement lemma of the part (the part at a state s' that  *)
(* has the contents of the regions that the part reads, its read set, is the *)
(* part at s: S2N_AGREE_LEAF_TAC of s2n_inv_agree.ml), and the geometry      *)
(* lemma that every region of the read set is kept (the bytes of the         *)
(* connection outside the 2033 that the chain writes, the blocks of the      *)
(* connection and the configuration that the chain keeps, regions apart from *)
(* its frame: s2n_hsl_ch_kept_proof.ml and s2n_hsl_ch_geom_proof.ml). The    *)
(* parts that read AWS-LC's region through decoders (s2n_int_aead,           *)
(* s2n_cfg_rel) have the decoders at the two memories equal as hypotheses    *)
(* and their agreement lemmas do not list the region (ka,kl). The lists of   *)
(* regions that start at the configuration (s2n_inv_eq.ml) are those of the  *)
(* entry: the roots are the pointer to the configuration and the override of *)
(* the security policy only (the chain writes the roots that the suite, the  *)
(* curve and the scheme are read from).                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_keptp_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_geom_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_agree.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_eq.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_pol.ml";;

(* ------------------------------------------------------------------------- *)
(* Regions at fixed offsets of the connection and of a block.                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_CONT_OFF = prove
 (`!(p:int64) off l n. off + l <= n
     ==> contained (word_add p (word off),l) (p,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `off + i` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_HCK_CONT_CONN = prove
 (`!(conn:int64) k l a b. a <= k /\ k + l <= a + b
     ==> contained (word_add conn (word k),l) (word_add conn (word a),b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `(k - a) + i` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `a + ((k - a) + i) = k + i` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let S2N_HCK_KEPT_CONN = prove
 (`!conn blocks sec WL k l.
     EX (\(a,b). a <= k /\ k + l <= a + b) S2N_HCP_GAPS
     ==> S2N_HCK_KEPT conn blocks sec WL (word_add conn (word k),l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_HCK_KEPT_GAP THEN
  MP_TAC(ISPECL [`\(a:num,b:num). a <= k /\ k + l <= a + b`;
                 `\(a:num,b:num). contained (word_add (conn:int64) (word k),l)
                    (word_add conn (word a),b)`;
                 `S2N_HCP_GAPS`] S2N_HCK_EX_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_CONT_CONN THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_NOV_OFF8 = prove
 (`!(p:int64) off l n. val p + n <= 2 EXP 64 /\ 8 <= off /\ off + l <= n
     ==> nonoverlapping (word_add p (word off),l) (p,8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word off) (word i):int64 = word j` ASSUME_TAC THENL
   [UNDISCH_TAC `word_add (word_add (p:int64) (word off)) (word i) =
                 word_add p (word j)` THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  UNDISCH_TAC `word_add (word off) (word i):int64 = word j` THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`off + i`; `j:num`] (INST_TYPE [`:64`,`:N`] WORD_EQ_IMP)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The facts of the entry and of the exit: a region of one of the            *)
(* classes of S2N_HCK_KEPT has the same contents.                            *)
(* ------------------------------------------------------------------------- *)

let hck_ex_args =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`; `cfg:tls_cfg`;
   `ms:(byte list)list`; `s0:armstate`];;

let S2N_HCK_SAME_FOREIGN = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list)
    (r:int64#num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    MEM r (s2n_fp_foreign cfg conn ms s0)
    ==> read (memory :> bytes r) s1 = read (memory :> bytes r) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_ENTRY; S2N_HCK_EXIT] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_HCK_FACTS_SAME THEN
  MAP_EVERY EXISTS_TAC
   [`conn:int64`;
    `S2N_HCH_BLOCKS_OF (live:H->(int64#num)list) conn
       (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) (s0:armstate))
       (read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0)
       (h:H)`;
    `read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) (s0:armstate)`;
    `WL:(int64#num)list`] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HCK_FOREIGN_KEPT THEN
    MAP_EVERY EXISTS_TAC hck_ex_args THEN ASM_REWRITE_TAC[]]);;

let hck_sec = `read (memory :> bytes64
  (word_add conn (word s2n_connection__secure))) (s0:armstate)`;;
let hck_blocks = `S2N_HCH_BLOCKS_OF (live:H->(int64#num)list) conn
       (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) (s0:armstate))
       (read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0)
       (h:H)`;;

let S2N_HCK_SAME_OWNED = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list)
    (p:int64) (m:num) (r:int64#num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    MEM (p,m) (BUTLAST(TL(s2n_owned conn s0))) /\ contained r (p,m) /\
    nonoverlapping r (read (memory :> bytes64
      (word_add conn (word s2n_connection__secure))) s0,8)
    ==> read (memory :> bytes r) s1 = read (memory :> bytes r) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_ENTRY; S2N_HCK_EXIT] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_HCK_FACTS_SAME THEN
  MAP_EVERY EXISTS_TAC [`conn:int64`; hck_blocks; hck_sec;
                        `WL:(int64#num)list`] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HCK_OWNED_KEPT THEN
    MAP_EVERY EXISTS_TAC (hck_ex_args @ [`p:int64`; `m:num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCK_SAME_CONN = prove
 (`!(conn:int64) live (h:H) (WL:(int64#num)list) (s0:armstate) (s1:armstate)
    k l.
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    EX (\(a,b). a <= k /\ k + l <= a + b) S2N_HCP_GAPS
    ==> read (memory :> bytes(word_add conn (word k),l)) s1 =
        read (memory :> bytes(word_add conn (word k),l)) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_EXIT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; hck_blocks; hck_sec; `WL:(int64#num)list`;
                `s0:armstate`; `s1:armstate`;
                `(word_add (conn:int64) (word k),(l:num))`]
                    S2N_HCK_FACTS_SAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC S2N_HCK_KEPT_CONN THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_SAME_APART = prove
 (`!(conn:int64) live (h:H) (WL:(int64#num)list) (s0:armstate) (s1:armstate)
    (r:int64#num).
    S2N_HCK_EXIT conn live h WL s0 s1 /\ ALL (nonoverlapping r) WL
    ==> read (memory :> bytes r) s1 = read (memory :> bytes r) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_EXIT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; hck_blocks; hck_sec; `WL:(int64#num)list`;
                `s0:armstate`; `s1:armstate`; `r:int64#num`]
              S2N_HCK_FACTS_SAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC S2N_HCK_KEPT_APART THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_SAME_CONN2 = prove
 (`!(conn:int64) live (h:H) (WL:(int64#num)list) (s0:armstate) (s1:armstate).
    S2N_HCK_EXIT conn live h WL s0 s1
    ==> !k l. EX (\(a,b). a <= k /\ k + l <= a + b) S2N_HCP_GAPS
              ==> read (memory :> bytes(word_add conn (word k),l)) s1 =
                  read (memory :> bytes(word_add conn (word k),l)) s0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HCK_SAME_CONN THEN
  MAP_EVERY EXISTS_TAC [`live:H->(int64#num)list`; `h:H`;
                        `WL:(int64#num)list`] THEN ASM_REWRITE_TAC[]);;

let hck_gap_tac =
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCK_SAME_CONN2) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[S2N_HCP_GAPS; EX] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The ten middle blocks that the connection owns, by name.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_STF = new_definition
 `S2N_HCK_STF (conn:int64) (s:armstate) (off:num) : int64#num =
    if bit 0 (read (memory :> bytes8 (word_add conn (word (off + 36)))) s)
    then s2n_fp_blk (read (memory :> bytes64 (word_add conn (word off))) s)
                    (val(read (memory :> bytes32
                           (word_add conn (word (off + 8)))) s))
    else (word 0,0)`;;

let S2N_HCK_E1 = new_definition
 `S2N_HCK_E1 (conn:int64) (s:armstate) : int64#num =
    s2n_fp_blk (read (memory :> bytes64
      (word_add conn (word s2n_connection__prf_space))) s)
      s2n_prf_working_space_size`;;
let S2N_HCK_E2 = new_definition
 `S2N_HCK_E2 (conn:int64) (s:armstate) : int64#num =
    s2n_fp_blk (read (memory :> bytes64
      (word_add conn (word s2n_connection__handshake__hashes))) s)
      s2n_handshake_hashes_size`;;
let S2N_HCK_E3 = new_definition
 `S2N_HCK_E3 (conn:int64) (s:armstate) : int64#num =
    s2n_fp_blk (read (memory :> bytes64
      (word_add conn (word s2n_connection__initial))) s)
      s2n_crypto_parameters_size`;;
let S2N_HCK_E4 = new_definition
 `S2N_HCK_E4 (conn:int64) (s:armstate) : int64#num =
    s2n_fp_blk (read (memory :> bytes64
      (word_add conn (word s2n_connection__secure))) s)
      s2n_crypto_parameters_size`;;
let S2N_HCK_E10 = new_definition
 `S2N_HCK_E10 (conn:int64) (s:armstate) : int64#num =
    s2n_fp_blk (read (memory :> bytes64
      (word_add conn (word s2n_connection__handshake__io))) s)
      (val(read (memory :> bytes32
        (word_add conn (word (s2n_connection__handshake__io + 8)))) s))`;;

let S2N_HCK_MIDL = new_definition
 `S2N_HCK_MIDL (conn:int64) (s:armstate) : (int64#num)list =
    [S2N_HCK_E1 conn s; S2N_HCK_E2 conn s; S2N_HCK_E3 conn s;
     S2N_HCK_E4 conn s;
     S2N_HCK_STF conn s s2n_connection__header_in;
     S2N_HCK_STF conn s s2n_connection__buffer_in;
     S2N_HCK_STF conn s s2n_connection__in;
     S2N_HCK_STF conn s s2n_connection__out;
     S2N_HCK_STF conn s s2n_connection__alert_in;
     S2N_HCK_E10 conn s]`;;

let S2N_HCK_MID_LIST = prove
 (`!conn (s:armstate). BUTLAST(TL(s2n_owned conn s)) = S2N_HCK_MIDL conn s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_owned; S2N_HCK_MIDL; S2N_HCK_E1; S2N_HCK_E2; S2N_HCK_E3;
              S2N_HCK_E4; S2N_HCK_E10; S2N_HCK_STF; LET_DEF; LET_END_DEF; TL;
              BUTLAST; NOT_CONS_NIL; COND_CLAUSES]);;

let S2N_HCK_MIDL_PAIRS = prove
 (`!conn (s:armstate).
     PAIRWISE nonoverlapping (S2N_HCK_MIDL conn s)
     ==> nonoverlapping (S2N_HCK_E3 conn s) (S2N_HCK_E4 conn s) /\
         nonoverlapping (S2N_HCK_STF conn s s2n_connection__buffer_in)
                        (S2N_HCK_E4 conn s) /\
         nonoverlapping (S2N_HCK_STF conn s s2n_connection__out)
                        (S2N_HCK_E4 conn s) /\
         nonoverlapping (S2N_HCK_E10 conn s) (S2N_HCK_E4 conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_MIDL; PAIRWISE; ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_HCK_NOV_SYM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Liveness, the secure crypto parameters, the initial ones, the             *)
(* blobs of the stuffers.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_MIDL_OWNED = prove
 (`!conn (s:armstate) (x:int64#num).
     MEM x (S2N_HCK_MIDL conn s) ==> MEM x (s2n_owned conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_HCK_OWNED_SPLIT) THEN
  DISCH_THEN(fun spl -> ONCE_REWRITE_TAC[spl]) THEN
  REWRITE_TAC[MEM; MEM_APPEND; S2N_HCK_MID_LIST] THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_MID_LIVE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list) (p:int64)
    (m:num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    MEM (p,m) (S2N_HCK_MIDL conn s0) /\ ~(m = 0)
    ==> MEM (p,m) (live h) /\ val p + m <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_ENTRY] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`] S2N_HCK_HEAP_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `MEM (p:int64,m:num) ((live:H->(int64#num)list) (h:H))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\b:int64#num. SND b = 0 \/
                     MEM b ((live:H->(int64#num)list) (h:H))`;
                   `s2n_owned conn (s0:armstate)`; `(p:int64,m:num)`]
                  S2N_HCK_ALL_AT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_HCK_MIDL_OWNED THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SND] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s0:armstate`; `p:int64`; `m:num`] ALLOC_IB_LIVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_ENTRY_SEC_NZ = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL
    ==> ~(read (memory :> bytes64
          (word_add conn (word s2n_connection__secure))) s0 = word 0)`,
  REWRITE_TAC[S2N_HCK_ENTRY] THEN MESON_TAC[]);;

let S2N_HCK_E4_EQ = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL
    ==> S2N_HCK_E4 conn s0 =
        (read (memory :> bytes64
          (word_add conn (word s2n_connection__secure))) s0,
         s2n_crypto_parameters_size)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP S2N_HCK_ENTRY_SEC_NZ th)) THEN
  REWRITE_TAC[S2N_HCK_E4; s2n_fp_blk] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_HCK_NOV_SEC8 = prove
 (`!(p:int64) m (r:int64#num) (sec:int64).
     contained r (p,m) /\ nonoverlapping (p,m) (sec,s2n_crypto_parameters_size)
     ==> nonoverlapping r (sec,8)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(sec:int64,8)`; `(p:int64,m:num)`;
                 `(sec:int64,s2n_crypto_parameters_size)`]
                CONTAINED_NONOVERLAPPING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCK_CONT_PREFIX THEN ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:int64#num`; `(sec:int64,8)`; `(p:int64,m:num)`]
                CONTAINED_NONOVERLAPPING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCK_NOV_SYM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;


let S2N_HCK_SAME_MIDREG = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list)
    (p:int64) (m:num) off l.
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    MEM (p,m) (S2N_HCK_MIDL conn s0) /\ off + l <= m /\
    nonoverlapping (p,m) (read (memory :> bytes64
      (word_add conn (word s2n_connection__secure))) s0,
      s2n_crypto_parameters_size)
    ==> read (memory :> bytes(word_add p (word off),l)) s1 =
        read (memory :> bytes(word_add p (word off),l)) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `p:int64`; `m:num`; `(word_add (p:int64) (word off),(l:num))`]
               S2N_HCK_SAME_OWNED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[S2N_HCK_MID_LIST] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_HCK_CONT_OFF THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_HCK_NOV_SEC8 THEN
      MAP_EVERY EXISTS_TAC [`p:int64`; `m:num`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_HCK_CONT_OFF THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC]);;

(* the secure crypto parameters: the bytes from the 8th *)
let S2N_HCK_SAME_SECOFF = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list)
    off l.
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\ 8 <= off /\
    off + l <= s2n_crypto_parameters_size
    ==> read (memory :> bytes(word_add (read (memory :> bytes64
          (word_add conn (word s2n_connection__secure))) s0) (word off),l))
          s1 =
        read (memory :> bytes(word_add (read (memory :> bytes64
          (word_add conn (word s2n_connection__secure))) s0) (word off),l))
          s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun entry ->
    if (try fst(dest_const(fst(strip_comb(concl entry)))) = "S2N_HCK_ENTRY"
        with Failure _ -> false)
    then MP_TAC(MATCH_MP S2N_HCK_E4_EQ entry) THEN
         MP_TAC(MATCH_MP S2N_HCK_ENTRY_SEC_NZ entry)
    else failwith "no entry") THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `MEM (read (memory :> bytes64
          (word_add conn (word s2n_connection__secure))) (s0:armstate),
         s2n_crypto_parameters_size) (S2N_HCK_MIDL conn s0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_HCK_MIDL; MEM]; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `WL:(int64#num)list`;
                `read (memory :> bytes64
                  (word_add conn (word s2n_connection__secure)))
                  (s0:armstate)`; `s2n_crypto_parameters_size:num`]
               S2N_HCK_MID_LIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `read (memory :> bytes64
                  (word_add conn (word s2n_connection__secure)))
                  (s0:armstate)`; `s2n_crypto_parameters_size:num`;
                `(word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__secure)))
                  (s0:armstate)) (word off),(l:num))`]
               S2N_HCK_SAME_OWNED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[S2N_HCK_MID_LIST] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_HCK_CONT_OFF THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_HCK_NOV_OFF8 THEN
      EXISTS_TAC `s2n_crypto_parameters_size:num` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_MIDL_PW = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL
    ==> PAIRWISE nonoverlapping (S2N_HCK_MIDL conn s0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_ENTRY] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`] S2N_HCK_HEAP_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_comb(concl th) &&
    (try fst(dest_const(rator(rator(concl th)))) = "PAIRWISE"
     with Failure _ -> false))) THEN
  MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_HCK_OWNED_SPLIT) THEN
  DISCH_THEN(fun spl -> ONCE_REWRITE_TAC[spl]) THEN
  REWRITE_TAC[PAIRWISE; PAIRWISE_APPEND; ALL; S2N_HCK_MID_LIST] THEN
  MESON_TAC[]);;

let S2N_HCK_ENTRY_PAGE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL
    ==> ALL (nonoverlapping (word 0:int64,4096)) WL`,
  REWRITE_TAC[S2N_HCK_ENTRY; ALL] THEN MESON_TAC[]);;

let S2N_HCK_SAME_INIOFF = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1
    ==> !off l. off + l <= s2n_crypto_parameters_size
        ==> read (memory :> bytes(word_add (read (memory :> bytes64
              (word_add conn (word s2n_connection__initial))) s0) (word
                  off),l))
              s1 =
            read (memory :> bytes(word_add (read (memory :> bytes64
              (word_add conn (word s2n_connection__initial))) s0) (word
                  off),l))
              s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun entry ->
    if (try fst(dest_const(fst(strip_comb(concl entry)))) = "S2N_HCK_ENTRY"
        with Failure _ -> false)
    then ASSUME_TAC(MATCH_MP S2N_HCK_ENTRY_PAGE entry) THEN
         ASSUME_TAC(MATCH_MP S2N_HCK_E4_EQ entry) THEN
         ASSUME_TAC(MATCH_MP S2N_HCK_MIDL_PW entry)
    else failwith "no entry") THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `read (memory :> bytes64
    (word_add conn (word s2n_connection__initial))) (s0:armstate) = word 0`
        THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCK_SAME_APART THEN
    MAP_EVERY EXISTS_TAC [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                          `WL:(int64#num)list`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCK_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCK_CONT_OFF THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `read (memory :> bytes64
                  (word_add conn (word s2n_connection__initial)))
                  (s0:armstate)`; `s2n_crypto_parameters_size:num`;
                `off:num`; `l:num`] S2N_HCK_SAME_MIDREG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[S2N_HCK_MIDL; MEM; S2N_HCK_E3; s2n_fp_blk] THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_HCK_MIDL_PAIRS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `nonoverlapping (S2N_HCK_E3 conn (s0:armstate))
                                (S2N_HCK_E4 conn s0)` THEN
    ASM_REWRITE_TAC[S2N_HCK_E3; s2n_fp_blk];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_SAME_EMPTY = prove
 (`!(a:int64) (s0:armstate) (s1:armstate).
     read (memory :> bytes(a,0)) s1 = read (memory :> bytes(a,0)) s0`,
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8; LT]);;

let S2N_HCK_SAME_ELT = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list)
    (e:int64#num) (r:int64#num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    MEM e (S2N_HCK_MIDL conn s0) /\ contained r e /\
    nonoverlapping e (read (memory :> bytes64
      (word_add conn (word s2n_connection__secure))) s0,
      s2n_crypto_parameters_size)
    ==> read (memory :> bytes r) s1 = read (memory :> bytes r) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`FST (e:int64#num)`; `SND (e:int64#num)`; `r:int64#num`;
                `read (memory :> bytes64
                  (word_add conn (word s2n_connection__secure)))
                  (s0:armstate)`] S2N_HCK_NOV_SEC8) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `FST (e:int64#num)`; `SND (e:int64#num)`; `r:int64#num`]
               S2N_HCK_SAME_OWNED) THEN
  REWRITE_TAC[S2N_HCK_MID_LIST; PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_ENTRY_SHAPE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL
    ==> s2n_int_shape conn s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_ENTRY; s2n_int_heap] THEN
  MESON_TAC[]);;

let S2N_HCK_SHAPE_OUT = prove
 (`!conn (s:armstate). s2n_int_shape conn s
     ==> bit 0 (read (memory :> bytes8
           (word_add conn (word (s2n_connection__out + 36)))) s) /\
         (read (memory :> bytes64
           (word_add conn (word s2n_connection__out))) s = word 0
          ==> read (memory :> bytes32
           (word_add conn (word (s2n_connection__out + 8)))) s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_shape; ALL] THEN
  MESON_TAC[]);;

let S2N_HCK_SHAPE_BIN = prove
 (`!conn (s:armstate). s2n_int_shape conn s
     ==> bit 0 (read (memory :> bytes8
           (word_add conn (word (s2n_connection__buffer_in + 36)))) s) /\
         (read (memory :> bytes64
           (word_add conn (word s2n_connection__buffer_in))) s = word 0
          ==> read (memory :> bytes32
           (word_add conn (word (s2n_connection__buffer_in + 8)))) s = word
               0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_shape; ALL] THEN
  MESON_TAC[]);;

let S2N_HCK_SHAPE_HIO = prove
 (`!conn (s:armstate). s2n_int_shape conn s
     ==> (read (memory :> bytes64
           (word_add conn (word s2n_connection__handshake__io))) s = word 0
          ==> read (memory :> bytes32
           (word_add conn (word (s2n_connection__handshake__io + 8)))) s =
               word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_shape; ALL] THEN
  MESON_TAC[]);;

let S2N_HCK_SAME_OUTBLOB = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list)
    a n.
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    a + n <= val(read (memory :> bytes32
      (word_add conn (word (s2n_connection__out + 8)))) s0)
    ==> read (memory :> bytes(word_add (read (memory :> bytes64
          (word_add conn (word s2n_connection__out))) s0) (word a),n)) s1 =
        read (memory :> bytes(word_add (read (memory :> bytes64
          (word_add conn (word s2n_connection__out))) s0) (word a),n)) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun entry ->
    if (try fst(dest_const(fst(strip_comb(concl entry)))) = "S2N_HCK_ENTRY"
        with Failure _ -> false)
    then ASSUME_TAC(MATCH_MP S2N_HCK_E4_EQ entry) THEN
         MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HCK_SHAPE_OUT
                      (MATCH_MP S2N_HCK_ENTRY_SHAPE entry))) THEN
         MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HCK_MIDL_PAIRS
                      (MATCH_MP S2N_HCK_MIDL_PW entry)))
    else failwith "no entry") THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[S2N_HCK_SAME_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `~(read (memory :> bytes64
    (word_add conn (word s2n_connection__out))) (s0:armstate) = word 0)`
        ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `read (memory :> bytes32
      (word_add conn (word (s2n_connection__out + 8)))) (s0:armstate) = word 0`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `a + n <= val(read (memory :> bytes32
      (word_add conn (word (s2n_connection__out + 8)))) (s0:armstate))` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `S2N_HCK_STF conn (s0:armstate) s2n_connection__out`;
                `(word_add (read (memory :> bytes64
                   (word_add conn (word s2n_connection__out))) (s0:armstate))
                       (word a),
                  (n:num))`] S2N_HCK_SAME_ELT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[S2N_HCK_MIDL; MEM];
      REWRITE_TAC[S2N_HCK_STF; s2n_fp_blk] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HCK_CONT_OFF THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      UNDISCH_TAC `nonoverlapping (S2N_HCK_STF conn (s0:armstate)
          s2n_connection__out) (S2N_HCK_E4 conn (s0:armstate))` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_SAME_BINBLOB = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list)
    a n.
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    a + n <= val(read (memory :> bytes32
      (word_add conn (word (s2n_connection__buffer_in + 8)))) s0)
    ==> read (memory :> bytes(word_add (read (memory :> bytes64
          (word_add conn (word s2n_connection__buffer_in))) s0) (word a),n))
              s1 =
        read (memory :> bytes(word_add (read (memory :> bytes64
          (word_add conn (word s2n_connection__buffer_in))) s0) (word a),n))
              s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun entry ->
    if (try fst(dest_const(fst(strip_comb(concl entry)))) = "S2N_HCK_ENTRY"
        with Failure _ -> false)
    then ASSUME_TAC(MATCH_MP S2N_HCK_E4_EQ entry) THEN
         MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HCK_SHAPE_BIN
                      (MATCH_MP S2N_HCK_ENTRY_SHAPE entry))) THEN
         MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HCK_MIDL_PAIRS
                      (MATCH_MP S2N_HCK_MIDL_PW entry)))
    else failwith "no entry") THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[S2N_HCK_SAME_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `~(read (memory :> bytes64
    (word_add conn (word s2n_connection__buffer_in))) (s0:armstate) = word
        0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `read (memory :> bytes32
      (word_add conn (word (s2n_connection__buffer_in + 8)))) (s0:armstate) =
          word 0`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `a + n <= val(read (memory :> bytes32
      (word_add conn (word (s2n_connection__buffer_in + 8)))) (s0:armstate))`
          THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `S2N_HCK_STF conn (s0:armstate) s2n_connection__buffer_in`;
                `(word_add (read (memory :> bytes64
                   (word_add conn (word s2n_connection__buffer_in)))
                       (s0:armstate)) (word a),
                  (n:num))`] S2N_HCK_SAME_ELT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[S2N_HCK_MIDL; MEM];
      REWRITE_TAC[S2N_HCK_STF; s2n_fp_blk] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HCK_CONT_OFF THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      UNDISCH_TAC `nonoverlapping (S2N_HCK_STF conn (s0:armstate)
          s2n_connection__buffer_in) (S2N_HCK_E4 conn (s0:armstate))` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_SAME_HIOBLOB = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list)
    a n.
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    a + n <= val(read (memory :> bytes32
      (word_add conn (word (s2n_connection__handshake__io + 8)))) s0)
    ==> read (memory :> bytes(word_add (read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__io))) s0) (word
              a),n)) s1 =
        read (memory :> bytes(word_add (read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__io))) s0) (word
              a),n)) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun entry ->
    if (try fst(dest_const(fst(strip_comb(concl entry)))) = "S2N_HCK_ENTRY"
        with Failure _ -> false)
    then ASSUME_TAC(MATCH_MP S2N_HCK_E4_EQ entry) THEN
         MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HCK_SHAPE_HIO
                      (MATCH_MP S2N_HCK_ENTRY_SHAPE entry))) THEN
         MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HCK_MIDL_PAIRS
                      (MATCH_MP S2N_HCK_MIDL_PW entry)))
    else failwith "no entry") THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[S2N_HCK_SAME_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `~(read (memory :> bytes64
    (word_add conn (word s2n_connection__handshake__io))) (s0:armstate) =
        word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `read (memory :> bytes32
      (word_add conn (word (s2n_connection__handshake__io + 8))))
          (s0:armstate) = word 0`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `a + n <= val(read (memory :> bytes32
      (word_add conn (word (s2n_connection__handshake__io + 8))))
          (s0:armstate))` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `S2N_HCK_E10 conn (s0:armstate)`;
                `(word_add (read (memory :> bytes64
                   (word_add conn (word s2n_connection__handshake__io)))
                       (s0:armstate)) (word a),
                  (n:num))`] S2N_HCK_SAME_ELT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[S2N_HCK_MIDL; MEM];
      REWRITE_TAC[S2N_HCK_E10; s2n_fp_blk] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HCK_CONT_OFF THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      UNDISCH_TAC `nonoverlapping (S2N_HCK_E10 conn (s0:armstate))
          (S2N_HCK_E4 conn (s0:armstate))` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The callbacks.                                                            *)
(* ------------------------------------------------------------------------- *)

(* ---- the callbacks ---- *)
let S2N_HCK_FPL_CB = new_definition
 `S2N_HCK_FPL_CB (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__recv),8;
     word_add conn (word s2n_connection__send),8;
     word_add conn (word s2n_connection__recv_io_context),8;
     word_add conn (word s2n_connection__send_io_context),8]`;;

let S2N_HCK_AGREE_CB = prove
 (`!(conn:int64) recvf sendf rctx sctx (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_CB conn) s s'
     ==> (s2n_srv_cb conn recvf sendf rctx sctx s' <=>
          s2n_srv_cb conn recvf sendf rctx sctx s)`,
  S2N_AGREE_LEAF_TAC [S2N_HCK_FPL_CB] [s2n_srv_cb] []);;

let S2N_HCK_GEOM_CB = prove
 (`!(conn:int64) live (h:H) (WL:(int64#num)list) (s0:armstate) (s1:armstate).
     S2N_HCK_EXIT conn live h WL s0 s1
     ==> s2n_agree (S2N_HCK_FPL_CB conn) s0 s1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_agree; S2N_HCK_FPL_CB; ALL] THEN
  REPEAT CONJ_TAC THEN hck_gap_tac);;

let S2N_HCK_CB = prove(S2N_HCK_CB_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `recvf:int64`; `sendf:int64`; `rctx:int64`;
                `sctx:int64`; `s0:armstate`; `s1:armstate`] S2N_HCK_AGREE_CB)
                    THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_HCK_GEOM_CB THEN
    MAP_EVERY EXISTS_TAC [`live:H->(int64#num)list`; `h:H`;
                          `WL:(int64#num)list`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The secrets.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_SAME_CONN_LE = prove
 (`!(conn:int64) live (h:H) (WL:(int64#num)list) (s0:armstate) (s1:armstate).
    S2N_HCK_EXIT conn live h WL s0 s1
    ==> !k l L. l <= L /\ EX (\(a,b). a <= k /\ k + L <= a + b) S2N_HCP_GAPS
                ==> read (memory :> bytes(word_add conn (word k),l)) s1 =
                    read (memory :> bytes(word_add conn (word k),l)) s0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCK_SAME_CONN2) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`\(a:num,b:num). a <= k /\ k + L <= a + b`;
                 `\(a:num,b:num). a <= k /\ k + l <= a + b`;
                 `S2N_HCP_GAPS`] S2N_HCK_EX_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_ARITH_TAC;
    DISCH_THEN ACCEPT_TAC]);;

(* ---- the secrets ---- *)
let S2N_HCK_FPL_SECRETS = new_definition
 `S2N_HCK_FPL_SECRETS (conn:int64) (ms:(byte list)list) : (int64#num)list =
    let hl = tls_suite_hl (tls_ms_suite ms) in
    [word_add conn (word s2n_connection__secrets__extract_secret_type),4;
     word_add conn (word (s2n_tls13_secret_slot_gcc13_O2 2 0)),hl;
     word_add conn (word (s2n_tls13_secret_slot_gcc13_O2 2 1)),hl;
     word_add conn (word (s2n_tls13_secret_slot_gcc13_O2 3 0)),hl;
     word_add conn (word (s2n_tls13_secret_slot_gcc13_O2 3 1)),hl;
     word_add conn (word s2n_tls13_secret_extract),hl;
     word_add conn (word s2n_tls13_secret_exporter),hl;
     word_add conn (word s2n_tls13_secret_resumption),hl;
     word_add conn (word s2n_connection__handshake__server_finished),hl;
     word_add conn (word s2n_connection__handshake__client_finished),hl]`;;

let S2N_HCK_AGREE_SECRETS = prove
 (`!P (conn:int64) ss ms (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_SECRETS conn ms) s s'
     ==> (s2n_int_secrets P conn ss ms s' <=> s2n_int_secrets P conn ss ms s)`,
  S2N_AGREE_LEAF_TAC [S2N_HCK_FPL_SECRETS] [s2n_int_secrets; s2n_rel_secrets]
      []);;

let S2N_HCK_HL_LE = prove
 (`!c. tls_suite_hl c <= 48`,
  GEN_TAC THEN REWRITE_TAC[tls_suite_hl] THEN COND_CASES_TAC THEN ARITH_TAC);;


let hck_gap_le_tac =
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCK_SAME_CONN_LE) THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `48` THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_HCK_HL_LE] THEN ARITH_TAC;
    REWRITE_TAC[S2N_HCP_GAPS; EX; s2n_tls13_secret_slot_gcc13_O2; ARITH] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV];;

let S2N_HCK_GEOM_SECRETS = prove
 (`!(conn:int64) live (h:H) (WL:(int64#num)list) (s0:armstate) (s1:armstate)
    ms.
     S2N_HCK_EXIT conn live h WL s0 s1
     ==> s2n_agree (S2N_HCK_FPL_SECRETS conn ms) s0 s1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_agree; S2N_HCK_FPL_SECRETS; LET_DEF; LET_END_DEF; ALL] THEN
  REPEAT CONJ_TAC THEN FIRST [hck_gap_tac THEN NO_TAC; hck_gap_le_tac]);;

let S2N_HCK_SECRETS = prove(S2N_HCK_SECRETS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `conn:int64`; `ss:byte list`;
                `ms2:(byte list)list`; `s0:armstate`; `s1:armstate`]
               S2N_HCK_AGREE_SECRETS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_HCK_GEOM_SECRETS THEN
    MAP_EVERY EXISTS_TAC [`live:H->(int64#num)list`; `h:H`;
                          `WL:(int64#num)list`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The record layer.                                                         *)
(* ------------------------------------------------------------------------- *)

(* the bundles as one assumption, and the offset statements with the offsets
   as universal variables *)
let S2N_HCK_SAME_SECOFF2 = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1
    ==> !off l. 8 <= off /\ off + l <= s2n_crypto_parameters_size
        ==> read (memory :> bytes(word_add (read (memory :> bytes64
              (word_add conn (word s2n_connection__secure))) s0) (word off),l))
              s1 =
            read (memory :> bytes(word_add (read (memory :> bytes64
              (word_add conn (word s2n_connection__secure))) s0) (word off),l))
              s0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HCK_SAME_SECOFF THEN
  MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`; `cfg:tls_cfg`;
    `h:H`; `ms:(byte list)list`; `WL:(int64#num)list`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_FPL_REL_REC = new_definition
 `S2N_HCK_FPL_REL_REC (conn:int64) (s:armstate) : (int64#num)list =
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    [word_add conn (word s2n_connection__secure),8;
     word_add sec (word s2n_crypto_parameters__server_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__client_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__server_sequence_number),8;
     word_add sec (word s2n_crypto_parameters__client_sequence_number),8]`;;

let S2N_HCK_AGREE_REL_REC = prove
 (`!P (conn:int64) tr ri ro ss (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_REL_REC conn s) s s'
     ==> (s2n_rel_rec P conn tr ri ro ss s' <=>
          s2n_rel_rec P conn tr ri ro ss s)`,
  S2N_AGREE_LEAF_TAC [S2N_HCK_FPL_REL_REC] [s2n_rel_rec] []);;

let hck_secoff_tac =
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCK_SAME_SECOFF2) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONV_TAC NUM_REDUCE_CONV;;

let S2N_HCK_GEOM_REL_REC = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
     S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
       WL /\
     S2N_HCK_EXIT conn live h WL s0 s1
     ==> s2n_agree (S2N_HCK_FPL_REL_REC conn s0) s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  REWRITE_TAC[s2n_agree; S2N_HCK_FPL_REL_REC; LET_DEF; LET_END_DEF; ALL] THEN
  REPEAT CONJ_TAC THENL
   [hck_gap_tac; hck_secoff_tac; hck_secoff_tac; hck_secoff_tac;
    hck_secoff_tac]);;

let hck_ent_ex =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   `pc:num`; `cfg:tls_cfg`; `h:H`; `ms:(byte list)list`;
   `WL:(int64#num)list`];;
let hck_final agree_args agree geom =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL (agree_args @ [`s0:armstate`; `s1:armstate`]) agree) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC geom THEN MAP_EVERY EXISTS_TAC hck_ent_ex THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]];;

let S2N_HCK_REL_REC = prove(S2N_HCK_REL_REC_STMT,
  hck_final [`P:tls_prims`; `conn:int64`; `tr:tls_ev list`;
             `ri:tls_rec list`; `ro:tls_rec list`; `ss:byte list`]
    S2N_HCK_AGREE_REL_REC S2N_HCK_GEOM_REL_REC);;

(* ------------------------------------------------------------------------- *)
(* The AEAD contexts (with decoders).                                        *)
(* ------------------------------------------------------------------------- *)

(* the part of the read set of s2n_int_aead in the connection and the
   crypto parameters (AWS-LC's region is read through the decoders) *)
let S2N_HCK_FPL_AEAD_C = new_definition
 `S2N_HCK_FPL_AEAD_C (conn:int64) (s:armstate) : (int64#num)list =
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    [word_add conn (word s2n_connection__secure),8;
     word_add conn (word s2n_connection__initial),8;
     word_add sec (word s2n_crypto_parameters__server_key__evp_aead_ctx),8;
     word_add sec (word s2n_crypto_parameters__client_key__evp_aead_ctx),8;
     word_add ini (word s2n_crypto_parameters__server_key__evp_aead_ctx),8;
     word_add ini (word s2n_crypto_parameters__client_key__evp_aead_ctx),8;
     word_add sec (word s2n_crypto_parameters__server_key__evp_cipher_ctx),8;
     word_add sec (word s2n_crypto_parameters__client_key__evp_cipher_ctx),8;
     word_add ini (word s2n_crypto_parameters__server_key__evp_cipher_ctx),8;
     word_add ini
       (word s2n_crypto_parameters__client_key__evp_cipher_ctx),8]`;;

let S2N_HCK_AGREE_AEAD_DEC = prove
 (`!(P:tls_prims) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (conn:int64) (ms:(byte list)list) (ss:byte list)
    (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_AEAD_C conn s) s s' /\
     aeadv (read (memory :> bytes(ka,kl)) s') =
     aeadv (read (memory :> bytes(ka,kl)) s) /\
     blkv (read (memory :> bytes(ka,kl)) s') =
     blkv (read (memory :> bytes(ka,kl)) s) /\
     cipv (read (memory :> bytes(ka,kl)) s') =
     cipv (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s' <=>
          s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s)`,
  S2N_AGREE_LEAF_TAC [S2N_HCK_FPL_AEAD_C] [s2n_int_aead] []);;

let hck_inioff_tac =
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCK_SAME_INIOFF) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONV_TAC NUM_REDUCE_CONV;;

let S2N_HCK_GEOM_AEAD = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
     S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
       WL /\
     S2N_HCK_EXIT conn live h WL s0 s1
     ==> s2n_agree (S2N_HCK_FPL_AEAD_C conn s0) s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  REWRITE_TAC[s2n_agree; S2N_HCK_FPL_AEAD_C; LET_DEF; LET_END_DEF; ALL] THEN
  REPEAT CONJ_TAC THENL
   [hck_gap_tac; hck_gap_tac;
    hck_secoff_tac; hck_secoff_tac; hck_inioff_tac; hck_inioff_tac;
    hck_secoff_tac; hck_secoff_tac; hck_inioff_tac; hck_inioff_tac]);;

let S2N_HCK_AEAD = prove(S2N_HCK_AEAD_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `ka:int64`; `kl:num`;
                `aeadv:num->int64->(num#byte list)option`;
                `blkv:num->int64->num option`;
                `cipv:num->int64->C option`; `conn:int64`;
                `ms2:(byte list)list`; `ss:byte list`;
                `s0:armstate`; `s1:armstate`] S2N_HCK_AGREE_AEAD_DEC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCK_GEOM_AEAD THEN MAP_EVERY EXISTS_TAC hck_ent_ex THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The configuration (with the decoder of the keys of the certificates).     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_AGREE_SUBLIST = prove
 (`!(F:(int64#num)list) (L:(int64#num)list) (s:armstate) (s':armstate).
     s2n_agree F s s' /\ (!r. MEM r L ==> MEM r F)
     ==> s2n_agree L s s'`,
  REWRITE_TAC[s2n_agree; GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_HCK_FOREIGN_AGREE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1
    ==> s2n_agree (s2n_fp_foreign cfg conn ms s0) s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[s2n_agree; GSYM ALL_MEM] THEN X_GEN_TAC `r:int64#num` THEN
  DISCH_TAC THEN MATCH_MP_TAC S2N_HCK_SAME_FOREIGN THEN
  MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`; `cfg:tls_cfg`;
    `conn:int64`; `h:H`; `ms:(byte list)list`; `WL:(int64#num)list`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_CERT_AGREE_DEC = prove
 (`!(s:armstate) (s':armstate) (pkv:num->int64->num option) ka kl schemes t
    (chk:int64) cert.
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> s2n_agree (s2n_fp_cert chk cert s) s s'
     ==> (s2n_cert_rel pkv ka kl schemes t chk cert s' <=>
          s2n_cert_rel pkv ka kl schemes t chk cert s) /\
         s2n_fp_cert chk cert s' = s2n_fp_cert chk cert s`,
  S2N_AGREE_LEAF_TAC [s2n_fp_cert] [s2n_cert_rel; s2n_fp_cert]
    [S2N_CHAIN_AGREE]);;

let S2N_HCK_CERTS_AGREE_DEC = prove
 (`!(s:armstate) (s':armstate) (pkv:num->int64->num option) ka kl schemes ps
    (cs:tls_cert list).
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> s2n_agree (s2n_fp_certs ps cs s) s s'
     ==> (s2n_certs_rel pkv ka kl schemes ps cs s' <=>
          s2n_certs_rel pkv ka kl schemes ps cs s) /\
         s2n_fp_certs ps cs s' = s2n_fp_certs ps cs s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
    REWRITE_TAC[s2n_certs_rel; s2n_fp_certs];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THENL
     [REWRITE_TAC[s2n_certs_rel; s2n_fp_certs];
      REWRITE_TAC[s2n_certs_rel; s2n_fp_certs] THEN
      S2N_AGREE_BODY_TAC [] []
       [S2N_HCK_CERT_AGREE_DEC]]]);;

let S2N_HCK_FPL_CFG_REL_C = new_definition
 `S2N_HCK_FPL_CFG_REL_C (cfg:tls_cfg) (conn:int64) (s:armstate) :
    (int64#num)list =
    APPEND [word_add conn (word s2n_connection__config),8;
            word_add conn (word s2n_connection__security_policy_override),8]
           (s2n_fp_cfg_rel cfg conn s)`;;

let S2N_HCK_AGREE_CFG_REL_DEC = prove
 (`!(pkv:num->int64->num option) (ka:int64) (kl:num) (conn:int64) cfg
    (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_CFG_REL_C cfg conn s) s s' /\
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_cfg_rel pkv ka kl conn cfg s' <=>
          s2n_cfg_rel pkv ka kl conn cfg s)`,
  S2N_AGREE_LEAF_TAC [S2N_HCK_FPL_CFG_REL_C; s2n_fp_cfg_rel] [s2n_cfg_rel]
   [S2N_SUITES_AGREE;
    S2N_CODES_AGREE;
    S2N_READ_CODES_AGREE;
    S2N_HCK_CERTS_AGREE_DEC;
    S2N_AGREE_DEFAULT_CERTS]);;

let S2N_HCK_GEOM_CFG_REL = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
     S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
       WL /\
     S2N_HCK_EXIT conn live h WL s0 s1
     ==> s2n_agree (S2N_HCK_FPL_CFG_REL_C cfg conn s0) s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  REWRITE_TAC[S2N_HCK_FPL_CFG_REL_C; S2N_AGREE_APPEND; S2N_AGREE_CONS;
              S2N_AGREE_NIL] THEN
  REPEAT CONJ_TAC THENL
   [hck_gap_tac; hck_gap_tac; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HCK_AGREE_SUBLIST THEN
  EXISTS_TAC `s2n_fp_foreign cfg (conn:int64) (ms:(byte list)list)
                (s0:armstate)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCK_FOREIGN_AGREE THEN
    MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`; `h:H`;
      `WL:(int64#num)list`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_fp_foreign; MEM_APPEND] THEN MESON_TAC[]]);;

let S2N_HCK_CFG_REL = prove(S2N_HCK_CFG_REL_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `conn:int64`; `cfg:tls_cfg`; `s0:armstate`; `s1:armstate`]
               S2N_HCK_AGREE_CFG_REL_DEC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCK_GEOM_CFG_REL THEN
    MAP_EVERY EXISTS_TAC (filter (fun t -> t <> `cfg:tls_cfg`) hck_ent_ex) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The output buffer.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_STUF_LE = prove
 (`!(st:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_stuffer st live h s
     ==> val(read (memory :> bytes32 (word_add st (word 24))) s) <=
         val(read (memory :> bytes32 (word_add st (word 28))) s) /\
         val(read (memory :> bytes32 (word_add st (word 28))) s) <=
         val(read (memory :> bytes32 (word_add st (word 8))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

let S2N_HCK_BUFS_STUF = prove
 (`!conn (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s
     ==> s2n_int_stuffer (word_add conn (word s2n_connection__header_in))
                         live h s /\
         s2n_int_stuffer (word_add conn (word s2n_connection__buffer_in))
                         live h s /\
         s2n_int_stuffer (word_add conn (word s2n_connection__in))
                         live h s /\
         s2n_int_stuffer (word_add conn (word s2n_connection__out))
                         live h s /\
         s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
                         live h s /\
         (read (memory :> bytes64 (word_add conn
            (word s2n_connection__in))) s = word 0 \/
          read (memory :> bytes64 (word_add conn
            (word s2n_connection__in))) s =
          word_add (read (memory :> bytes64 (word_add conn
            (word s2n_connection__buffer_in))) s) (word 5) /\
          val(read (memory :> bytes32 (word_add conn
            (word (s2n_connection__in + 8)))) s) + 5 <=
          val(read (memory :> bytes32 (word_add conn
            (word (s2n_connection__buffer_in + 8)))) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_bufs; ALL; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN MESON_TAC[]);;

let S2N_HCK_BUFS_OUT = prove
 (`!conn (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s
     ==> val(read (memory :> bytes32
           (word_add conn (word s2n_connection__out__read_cursor))) s) <=
         val(read (memory :> bytes32
           (word_add conn (word s2n_connection__out__write_cursor))) s) /\
         val(read (memory :> bytes32
           (word_add conn (word s2n_connection__out__write_cursor))) s) <=
         val(read (memory :> bytes32
           (word_add conn (word (s2n_connection__out + 8)))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF; LET_END_DEF;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

let S2N_HCK_FPL_OUT = new_definition
 `S2N_HCK_FPL_OUT (conn:int64) (s:armstate) : (int64#num)list =
    let data = read (memory :> bytes64
                (word_add conn (word s2n_connection__out__blob__data))) s
    and rc = val(read (memory :> bytes32
                (word_add conn (word s2n_connection__out__read_cursor))) s)
    and wc = val(read (memory :> bytes32
                (word_add conn (word s2n_connection__out__write_cursor))) s) in
    [word_add conn (word s2n_connection__out__blob__data),8;
     word_add conn (word s2n_connection__out__read_cursor),4;
     word_add conn (word s2n_connection__out__write_cursor),4;
     word_add data (word rc),wc - rc]`;;

let S2N_HCK_AGREE_OUT = prove
 (`!(conn:int64) outb (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_OUT conn s) s s'
     ==> (s2n_srv_out conn outb s' <=> s2n_srv_out conn outb s)`,
  S2N_AGREE_LEAF_TAC [S2N_HCK_FPL_OUT] [s2n_srv_out] []);;

let S2N_HCK_GEOM_OUT = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
     S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
       WL /\
     S2N_HCK_EXIT conn live h WL s0 s1 /\
     s2n_int_bufs conn live h s0
     ==> s2n_agree (S2N_HCK_FPL_OUT conn s0) s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun bufs ->
    if (try fst(dest_const(fst(strip_comb(concl bufs)))) = "s2n_int_bufs"
        with Failure _ -> false)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HCK_BUFS_OUT bufs))
    else failwith "no bufs") THEN
  REWRITE_TAC[s2n_agree; S2N_HCK_FPL_OUT; LET_DEF; LET_END_DEF; ALL] THEN
  REPEAT CONJ_TAC THENL
   [hck_gap_tac; hck_gap_tac; hck_gap_tac;
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `val(read (memory :> bytes32
                  (word_add conn (word s2n_connection__out__read_cursor)))
                  (s0:armstate))`;
                `val(read (memory :> bytes32
                  (word_add conn (word s2n_connection__out__write_cursor)))
                  (s0:armstate)) -
                 val(read (memory :> bytes32
                  (word_add conn (word s2n_connection__out__read_cursor)))
                  (s0:armstate))`] S2N_HCK_SAME_OUTBLOB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]]);;

let S2N_HCK_OUT = prove(S2N_HCK_OUT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `outb:byte list`; `s0:armstate`; `s1:armstate`]
               S2N_HCK_AGREE_OUT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_HCK_GEOM_OUT THEN MAP_EVERY EXISTS_TAC hck_ent_ex THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The record bytes in flight (pending_in_h).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_SHAPE_IN = prove
 (`!conn (s:armstate). s2n_int_shape conn s
     ==> (read (memory :> bytes64
           (word_add conn (word s2n_connection__in))) s = word 0
          ==> read (memory :> bytes32
           (word_add conn (word (s2n_connection__in + 8)))) s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_shape; ALL] THEN
  MESON_TAC[]);;

let S2N_HCK_SHAPE_HIN = prove
 (`!conn (s:armstate). s2n_int_shape conn s
     ==> val(read (memory :> bytes32
           (word_add conn (word (s2n_connection__header_in + 8)))) s) = 5`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_shape; ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCK_FPL_PENDING = new_definition
 `S2N_HCK_FPL_PENDING (conn:int64) (s:armstate) : (int64#num)list =
    let hwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__header_in__write_cursor))) s)
    and bdata = read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__buffer_in__blob__data))) s
    and brc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__buffer_in__read_cursor))) s)
    and bwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__buffer_in__write_cursor))) s)
    and idata = read (memory :> bytes64
                  (word_add conn (word s2n_connection__in__blob__data))) s
    and irc = val(read (memory :> bytes32
                  (word_add conn (word s2n_connection__in__read_cursor))) s)
    and iwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__in__write_cursor))) s) in
    APPEND
     [word_add conn (word s2n_connection__header_in__write_cursor),4;
      word_add conn (word s2n_connection__buffer_in__blob__data),8;
      word_add conn (word s2n_connection__buffer_in__read_cursor),4;
      word_add conn (word s2n_connection__buffer_in__write_cursor),4;
      word_add conn (word s2n_connection__in__blob__data),8;
      word_add conn (word s2n_connection__in__read_cursor),4;
      word_add conn (word s2n_connection__in__write_cursor),4;
      word_add conn (word s2n_connection__header_in_data),hwc]
     (if hwc = 5 then [word_add idata (word irc),iwc - irc]
      else [word_add bdata (word brc),bwc - brc])`;;

let S2N_HCK_AGREE_PENDING_IN_H = prove
 (`!(conn:int64) ri rest (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_PENDING conn s) s s'
     ==> (s2n_srv_pending_in_h conn ri rest s' <=>
          s2n_srv_pending_in_h conn ri rest s)`,
  S2N_AGREE_CASE_TAC
   `val(read (memory :> bytes32
      (word_add conn
        (word s2n_connection__header_in__write_cursor))) (s:armstate)) = 5`
   [S2N_HCK_FPL_PENDING]
   [s2n_srv_pending_in_h; s2n_srv_record_consumed; s2n_srv_pending_in] []);;

let hck_norm th =
  CONV_RULE (DEPTH_CONV NUM_RED_CONV)
    (REWRITE_RULE [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th);;

let hck_binblob_args =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   `pc:num`; `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
   `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`];;

let hck_gap_leN n =
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCK_SAME_CONN_LE) THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC (mk_small_numeral n) THEN
  CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[S2N_HCP_GAPS; EX] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV];;

let hck_ent_tac f =
  FIRST_ASSUM(fun entry ->
    if (try fst(dest_const(fst(strip_comb(concl entry)))) = "S2N_HCK_ENTRY"
        with Failure _ -> false)
    then f entry else failwith "no entry");;

let hck_bufs_tac f =
  FIRST_ASSUM(fun bufs ->
    if (try fst(dest_const(fst(strip_comb(concl bufs)))) = "s2n_int_bufs"
        with Failure _ -> false)
    then f bufs else failwith "no bufs");;

let hck_idata_tm = `read (memory :> bytes64
  (word_add conn (word s2n_connection__in__blob__data))) (s0:armstate)`;;
let hck_irc_tm = `val(read (memory :> bytes32
  (word_add conn (word s2n_connection__in__read_cursor))) (s0:armstate))`;;
let hck_iwc_tm = `val(read (memory :> bytes32
  (word_add conn (word s2n_connection__in__write_cursor))) (s0:armstate))`;;
let hck_brc_tm = `val(read (memory :> bytes32
  (word_add conn (word s2n_connection__buffer_in__read_cursor)))
  (s0:armstate))`;;
let hck_bwc_tm = `val(read (memory :> bytes32
  (word_add conn (word s2n_connection__buffer_in__write_cursor)))
  (s0:armstate))`;;

(* the region of the bytes of the view in when the header is complete *)
let hck_pend_view_tac =
  ASM_CASES_TAC (mk_eq(hck_idata_tm,`word 0:int64`)) THENL
   [SUBGOAL_THEN
      (mk_eq(mk_binop `(-):num->num->num` hck_iwc_tm hck_irc_tm,`0`))
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_imp(concl th) &&
        can (find_term (fun t -> t = `1720`)) (concl th) &&
        not (can (find_term (fun t -> is_const t &&
                                      fst(dest_const t) = "val"))
              (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `val(read (memory :> bytes32
        (word_add conn (word 1740))) (s0:armstate)) <=
        val(read (memory :> bytes32 (word_add conn (word 1720))) s0)` THEN
      ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[S2N_HCK_SAME_EMPTY];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    MP_TAC(SPECL (hck_binblob_args @
      [mk_binop `(+):num->num->num` `5` hck_irc_tm;
       mk_binop `(-):num->num->num` hck_iwc_tm hck_irc_tm])
      S2N_HCK_SAME_BINBLOB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      ASM_ARITH_TAC;
      DISCH_THEN ACCEPT_TAC]];;

let hck_pend_buf_tac =
  MP_TAC(SPECL (hck_binblob_args @
    [hck_brc_tm; mk_binop `(-):num->num->num` hck_bwc_tm hck_brc_tm])
    S2N_HCK_SAME_BINBLOB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    ASM_ARITH_TAC;
    DISCH_THEN ACCEPT_TAC];;

let S2N_HCK_GEOM_PENDING = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
     S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
       WL /\
     S2N_HCK_EXIT conn live h WL s0 s1 /\
     s2n_int_bufs conn live h s0
     ==> s2n_agree (S2N_HCK_FPL_PENDING conn s0) s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  hck_bufs_tac (fun bufs ->
    match CONJUNCTS (MATCH_MP S2N_HCK_BUFS_STUF bufs) with
      [hin;bin;inn;out;hio;view] ->
        MAP_EVERY (fun st ->
          MAP_EVERY ASSUME_TAC
            (CONJUNCTS (hck_norm (MATCH_MP S2N_HCK_STUF_LE st))))
          [hin;bin;inn] THEN
        ASSUME_TAC (hck_norm view)
    | _ -> failwith "bufs shape") THEN
  hck_ent_tac (fun entry ->
    let sh = MATCH_MP S2N_HCK_ENTRY_SHAPE entry in
    ASSUME_TAC (hck_norm (MATCH_MP S2N_HCK_SHAPE_HIN sh)) THEN
    ASSUME_TAC (hck_norm (MATCH_MP S2N_HCK_SHAPE_IN sh))) THEN
  ASM_CASES_TAC `val(read (memory :> bytes32
     (word_add conn (word s2n_connection__header_in__write_cursor)))
     (s0:armstate)) = 5` THENL
   [REWRITE_TAC[s2n_agree; S2N_HCK_FPL_PENDING; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[COND_CLAUSES; ALL; APPEND] THEN REPEAT CONJ_TAC THENL
     [hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac;
      hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_pend_view_tac];
    REWRITE_TAC[s2n_agree; S2N_HCK_FPL_PENDING; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[COND_CLAUSES; ALL; APPEND] THEN REPEAT CONJ_TAC THENL
     [hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac;
      hck_gap_tac; hck_gap_tac; hck_gap_leN 5; hck_pend_buf_tac]]);;

let S2N_HCK_PENDING_IN_H = prove(S2N_HCK_PENDING_IN_H_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `ri:tls_rec list`; `rest:byte list`;
                `s0:armstate`; `s1:armstate`] S2N_HCK_AGREE_PENDING_IN_H) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_HCK_GEOM_PENDING THEN MAP_EVERY EXISTS_TAC hck_ent_ex THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The blocks of the connection at the exit: heap, handshake.io,             *)
(* the cursors that the driver reads.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_MID_ENDS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list)
    (e:int64#num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    MEM e (S2N_HCK_MIDL conn s0)
    ==> nonoverlapping (conn,s2n_connection_size) e /\
        nonoverlapping e (s2n_fp_blk (read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0)
          (val(read (memory :> bytes32
          (word_add conn
            (word s2n_connection__client_hello__raw_message__size))) s0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun entry ->
    if (try fst(dest_const(fst(strip_comb(concl entry)))) = "S2N_HCK_ENTRY"
        with Failure _ -> false)
    then MP_TAC(REWRITE_RULE[S2N_HCK_ENTRY] entry) else failwith "no entry")
        THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`] S2N_HCK_HEAP_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_HCK_OWNED_SPLIT) THEN
  DISCH_THEN(fun spl ->
    FIRST_ASSUM(fun pw ->
      let c = concl pw in
      if is_comb c && is_comb(rator c) &&
         fst(dest_const(rator(rator c))) = "PAIRWISE"
      then MP_TAC(EQ_MP (AP_TERM
             `PAIRWISE nonoverlapping:(int64#num)list->bool` spl) pw)
      else failwith "pw")) THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HCK_MID_LIST]) THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(conn:int64,s2n_connection_size)`;
                 `S2N_HCK_MIDL conn (s0:armstate)`;
                 `s2n_fp_blk (read (memory :> bytes64
            (word_add conn
              (word s2n_connection__client_hello__raw_message__data))) s0)
          (val(read (memory :> bytes32
            (word_add conn
              (word s2n_connection__client_hello__raw_message__size))) s0))`;
                 `e:int64#num`] S2N_HCK_PAIRWISE_ENDS) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_MID_FACTS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list) (p:int64)
    (m:num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    MEM (p,m) (S2N_HCK_MIDL conn s0) /\ ~(m = 0)
    ==> MEM (p,m) (live h) /\ ~(p = conn) /\
        ~(p = read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `WL:(int64#num)list`; `(p:int64,m:num)`]
               S2N_HCK_MID_ENDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `WL:(int64#num)list`; `p:int64`; `m:num`]
               S2N_HCK_MID_LIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`(conn:int64,s2n_connection_size)`; `(p:int64,m:num)`]
                 S2N_HCK_NOV_START) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun entry ->
    if (try fst(dest_const(fst(strip_comb(concl entry)))) = "S2N_HCK_ENTRY"
        with Failure _ -> false)
    then MP_TAC(REWRITE_RULE[S2N_HCK_ENTRY] entry) else failwith "no") THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `read (memory :> bytes64
    (word_add conn
      (word s2n_connection__client_hello__raw_message__data))) (s0:armstate) =
    word 0` THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `s0:armstate`; `p:int64`; `m:num`] S2N_HCK_LIVE_NONNULL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(p:int64,m:num)`;
    `s2n_fp_blk (read (memory :> bytes64
            (word_add conn
              (word s2n_connection__client_hello__raw_message__data))) s0)
          (val(read (memory :> bytes32
            (word_add conn
              (word s2n_connection__client_hello__raw_message__size))) s0))`]
         S2N_HCK_NOV_START) THEN
  ASM_REWRITE_TAC[s2n_fp_blk; FST; SND] THEN
  UNDISCH_TAC `read (memory :> bytes64
    (word_add conn
      (word s2n_connection__client_hello__raw_message__data))) (s0:armstate) =
    word 0 \/
    ~(val(read (memory :> bytes32
        (word_add conn (word s2n_connection__client_hello__raw_message__size)))
        s0) = 0)` THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let hck_head_is (n:string) (th:thm) =
  try fst(dest_const(fst(strip_comb(concl th)))) = n with _ -> false;;
let S2N_HCK_MID_LIVE1 = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) (h1:H) ms (s0:armstate) (WL:(int64#num)list)
    (p:int64) (m:num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_HEAP1 conn live h h1 s0 /\
    MEM (p,m) (S2N_HCK_MIDL conn s0) /\ ~(m = 0)
    ==> MEM (p,m) (live h1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `WL:(int64#num)list`; `p:int64`; `m:num`]
               S2N_HCK_MID_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (hck_head_is "S2N_HCK_HEAP1")) THEN
  REWRITE_TAC[S2N_HCK_HEAP1] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(p:int64,m:num)` o check (fun th ->
    is_forall(concl th))) THEN
  ASM_REWRITE_TAC[FST]);;

let hck_mid_ex =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`; `cfg:tls_cfg`;
   `conn:int64`; `h:H`; `ms:(byte list)list`; `s0:armstate`;
   `WL:(int64#num)list`];;

let hck_entry_tac =
  FIRST_ASSUM(MP_TAC o check (hck_head_is "S2N_HCK_ENTRY")) THEN
  REWRITE_TAC[];;
let hck_heap1_tac =
  FIRST_ASSUM(MP_TAC o check (hck_head_is "S2N_HCK_HEAP1")) THEN
  REWRITE_TAC[];;

(* the reads of a field of the connection at s1 and s0 *)

let hck_fld_tm nb off =
  parse_term ("read (memory :> bytes" ^ nb ^ " (word_add (conn:int64) (word " ^
              off ^ "))) (s1:armstate) = read (memory :> bytes" ^ nb ^
              " (word_add conn (word " ^ off ^ "))) (s0:armstate)");;
let hck_fld_tac nb off =
  SUBGOAL_THEN (hck_fld_tm nb off) ASSUME_TAC THENL
   [REWRITE_TAC[if nb = "64" then S2N_RD64 else if nb = "32" then S2N_RD32
                else S2N_RD8] THEN AP_TERM_TAC THEN hck_gap_tac;
    ALL_TAC];;
let hck_fld_rw nb off =
  FIRST_ASSUM(fun th -> if concl th = hck_fld_tm nb off then REWRITE_TAC[th]
                        else failwith "no");;

(* the middle blocks that are not empty are live at the exit *)

let hck_blk_tac =
  DISCH_TAC THEN MATCH_MP_TAC S2N_HCK_MID_LIVE1 THEN
  MAP_EVERY EXISTS_TAC hck_mid_ex THEN
  REPEAT CONJ_TAC THENL
   [hck_entry_tac; hck_heap1_tac;
    REWRITE_TAC[S2N_HCK_MIDL; MEM; S2N_HCK_E1; S2N_HCK_E2; S2N_HCK_E3;
                S2N_HCK_E4; s2n_fp_blk; PAIR_EQ] THEN ASM_REWRITE_TAC[];
    CONV_TAC NUM_REDUCE_CONV];;

let hck_srv_fields =
  ["64","s2n_connection__prf_space"; "64","s2n_connection__handshake__hashes";
   "64","s2n_connection__initial"; "64","s2n_connection__secure"];;

let S2N_HCK_HEAP = prove(S2N_HCK_HEAP_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MAP_EVERY (fun (nb,off) -> hck_fld_tac nb off) hck_srv_fields THEN
  FIRST_X_ASSUM(MP_TAC o check (hck_head_is "s2n_srv_heap")) THEN
  REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY (fun (nb,off) -> hck_fld_rw nb off) hck_srv_fields THEN
  FIRST_ASSUM(MP_TAC o check (hck_head_is "S2N_HCK_HEAP1")) THEN
  REWRITE_TAC[S2N_HCK_HEAP1] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; hck_blk_tac; hck_blk_tac; hck_blk_tac;
    hck_blk_tac]);;

(* ------------------------------------------------------------------------- *)
(* The stuffer handshake.io: its blob is a middle block (non-empty when it   *)
(* has a pointer and a size).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_E10_MEM = prove
 (`!(conn:int64) (s:armstate).
    ~(read (memory :> bytes64 (word_add conn
        (word s2n_connection__handshake__io__blob__data))) s = word 0) /\
    ~(val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__blob__size))) s) = 0)
    ==> MEM (read (memory :> bytes64 (word_add conn
          (word s2n_connection__handshake__io__blob__data))) s,
             val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__io__blob__size))) s))
            (S2N_HCK_MIDL conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_HCK_MIDL; MEM; S2N_HCK_E10; s2n_fp_blk] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[]);;

let hck_hio_fields =
  ["64","s2n_connection__handshake__io__blob__data";
   "32","s2n_connection__handshake__io__blob__size";
   "32","s2n_connection__handshake__io__blob__allocated";
   "8","s2n_connection__handshake__io__blob__growable";
   "8","s2n_connection__handshake__io__alloced"];;

let hck_hd_s =
  "read (memory :> bytes64 (word_add (conn:int64) (word 1872))) " ^
  "(s0:armstate)";;
let hck_hs_s =
  "val(read (memory :> bytes32 (word_add (conn:int64) (word 1880))) " ^
  "(s0:armstate))";;
let hck_ha_s =
  "val(read (memory :> bytes32 (word_add (conn:int64) (word 1884))) " ^
  "(s0:armstate))";;
let hck_cd_s =
  "read (memory :> bytes64 (word_add (conn:int64) (word " ^
  "s2n_connection__client_hello__raw_message__data))) (s0:armstate)";;
let hck_live_h1 p m =
  parse_term ("MEM (" ^ p ^ "," ^ m ^
              ") ((live:H->(int64#num)list) (h1:H))");;

let hck_mid_facts p m =
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `WL:(int64#num)list`; p; m]
               S2N_HCK_MID_FACTS);;

let hck_hio_ge0 =
  UNDISCH_TAC (parse_term ("17413 <= " ^ hck_hs_s)) THEN ARITH_TAC;;

let S2N_HCK_INT_HIO = prove(S2N_HCK_INT_HIO_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MAP_EVERY (fun (nb,off) -> hck_fld_tac nb off) hck_hio_fields THEN
  FIRST_X_ASSUM(MP_TAC o check (hck_head_is "s2n_int_hio")) THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY (fun (nb,off) -> hck_fld_rw nb off) hck_hio_fields THENL
   [SUBGOAL_THEN (hck_live_h1 hck_hd_s hck_hs_s) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HCK_MID_LIVE1 THEN MAP_EVERY EXISTS_TAC hck_mid_ex THEN
      REPEAT CONJ_TAC THENL
       [hck_entry_tac; hck_heap1_tac;
        MATCH_MP_TAC S2N_HCK_E10_MEM THEN ASM_REWRITE_TAC[] THEN hck_hio_ge0;
        hck_hio_ge0];
      ALL_TAC] THEN
    SUBGOAL_THEN (parse_term ("~(" ^ hck_hd_s ^ " = " ^ hck_cd_s ^ ")"))
      ASSUME_TAC THENL
     [hck_mid_facts (parse_term hck_hd_s) (parse_term hck_hs_s) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [hck_entry_tac;
          MATCH_MP_TAC S2N_HCK_E10_MEM THEN ASM_REWRITE_TAC[] THEN
          hck_hio_ge0;
          hck_hio_ge0];
        ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (hck_live_h1 hck_hd_s hck_ha_s) ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (hck_head_is "S2N_HCK_HEAP1")) THEN
      REWRITE_TAC[S2N_HCK_HEAP1] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC (parse_term
        ("(" ^ hck_hd_s ^ "," ^ hck_ha_s ^ ")")) th)) THEN
      ASM_REWRITE_TAC[FST];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cursors and the message of handshake.io that the driver reads.        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_BUFS_HIO = prove
 (`!conn (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s
     ==> val(read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__io__write_cursor)))
           s) <=
         val(read (memory :> bytes32
           (word_add conn (word (s2n_connection__handshake__io + 8)))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF; LET_END_DEF;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

let hck_kv_fields =
  ["32","s2n_connection__header_in__write_cursor";
   "32","s2n_connection__buffer_in__read_cursor";
   "32","s2n_connection__buffer_in__write_cursor";
   "64","s2n_connection__in__blob__data";
   "32","s2n_connection__in__read_cursor";
   "32","s2n_connection__in__write_cursor";
   "8","s2n_connection__in__alloced";
   "64","s2n_connection__handshake__io__blob__data";
   "32","s2n_connection__handshake__io__write_cursor"];;

let hck_hwc_s =
  "val(read (memory :> bytes32 (word_add (conn:int64) (word 1900))) " ^
  "(s0:armstate))";;

let S2N_HCK_KEEPV = prove(S2N_HCK_KEEPV_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MAP_EVERY (fun (nb,off) -> hck_fld_tac nb off) hck_kv_fields THEN
  REWRITE_TAC[s2n_hsl_keepv; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY (fun (nb,off) -> hck_fld_rw nb off) hck_kv_fields THEN
  REWRITE_TAC[PAIR_EQ; S2N_RDLIST] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`; `0`;
                parse_term hck_hwc_s] S2N_HCK_SAME_HIOBLOB) THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [hck_entry_tac;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ADD_CLAUSES] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCK_BUFS_HIO) THEN REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The environment, the domain-name map and the split of s2n_cfg_ok.         *)
(* ------------------------------------------------------------------------- *)

let hck_ent_ex11 =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   `pc:num`; `cfg:tls_cfg`; `h:H`; `ms:(byte list)list`;
   `WL:(int64#num)list`];;

(* the data segment of the image is apart from the frame *)

let S2N_HCK_ENTRY_DATA_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL
    ==> ALL (nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size))
            WL`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_ENTRY; ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_ENV = prove(S2N_HCK_ENV_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `s0:armstate`; `s1:armstate`] S2N_AGREE_ENV) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[s2n_fpl_env; S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
    MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `WL:(int64#num)list`; `s0:armstate`; `s1:armstate`;
                  `(word(pc + libs2n_data):int64,libs2n_data_size)`]
                 S2N_HCK_SAME_APART) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (hck_head_is "S2N_HCK_EXIT")) THEN
        REWRITE_TAC[];
        MATCH_MP_TAC S2N_HCK_ENTRY_DATA_APART THEN
        MAP_EVERY EXISTS_TAC
          [`regions:(int64#num)list`; `align:num`;
           `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
           `alloc:H->num->int64#H`; `free:H->int64->H`; `cfg:tls_cfg`;
           `conn:int64`; `h:H`; `ms:(byte list)list`; `s0:armstate`] THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_TAC THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The domain-name map of the configuration.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_GEOM_MAP = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
     S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
       WL /\
     S2N_HCK_EXIT conn live h WL s0 s1
     ==> s2n_agree (s2n_fpl_map conn s0) s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  REWRITE_TAC[s2n_fpl_map; S2N_AGREE_APPEND; s2n_fpl_map_c; S2N_AGREE_CONS;
              S2N_AGREE_NIL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[S2N_AGREE_APPEND; S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
    hck_gap_tac;
    MATCH_MP_TAC S2N_HCK_AGREE_SUBLIST THEN
    EXISTS_TAC `s2n_fp_foreign cfg (conn:int64) (ms:(byte list)list)
                  (s0:armstate)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HCK_FOREIGN_AGREE THEN
      MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`; `h:H`;
        `WL:(int64#num)list`] THEN
      ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC (REWRITE_RULE[GSYM ALL_MEM]
          S2N_FPL_MAP_F_IN_FOREIGN)]]);;

let S2N_HCK_MAP = prove(S2N_HCK_MAP_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `conn:int64`; `s0:armstate`; `s1:armstate`]
               S2N_AGREE_MAP) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_HCK_GEOM_MAP THEN MAP_EVERY EXISTS_TAC hck_ent_ex11 THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_HCK_CFG_OK_SPLIT = prove(S2N_HCK_CFG_OK_SPLIT_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_cfg_ok; S2N_HCP_CFG_T; S2N_HCK_CFG_REST; LET_DEF;
              LET_END_DEF] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lists that start at the configuration are those of the entry.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The foreign lists that start at the configuration are those of the entry: *)
(* the roots are the pointer to the configuration and the override of the    *)
(* security policy (the chain writes the other roots of s2n_fpl_roots: the   *)
(* suite, the curve and the scheme).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_ROOTS_CFG = new_definition
 `S2N_HCK_ROOTS_CFG (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__config),8;
     word_add conn (word s2n_connection__security_policy_override),8]`;;

let S2N_HCK_FP_CONFIG_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (S2N_HCK_ROOTS_CFG conn) s s'
     ==> s2n_fp_config conn s' = s2n_fp_config conn s`,
  S2N_AGREE_LEAF_TAC [S2N_HCK_ROOTS_CFG] [s2n_fp_config] []);;

let S2N_HCK_FP_CFG_REL_EQ = prove
 (`!(s:armstate) (s':armstate) cfg (conn:int64).
     s2n_agree (S2N_HCK_ROOTS_CFG conn) s s'
     ==> s2n_agree (s2n_fp_cfg_rel cfg conn s) s s'
     ==> s2n_fp_cfg_rel cfg conn s' = s2n_fp_cfg_rel cfg conn s`,
  S2N_AGREE_LEAF_TAC [S2N_HCK_ROOTS_CFG; s2n_fp_cfg_rel] [s2n_fp_cfg_rel]
   [S2N_SUITES_AGREE;
    S2N_CODES_AGREE;
    S2N_READ_CODES_AGREE;
    S2N_FP_CERTS_AGREE;
    S2N_AGREE_DEFAULT_CERTS]);;

let S2N_HCK_FP_CFG_OK_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (S2N_HCK_ROOTS_CFG conn) s s'
     ==> s2n_agree (s2n_fp_cfg_ok conn s) s s'
     ==> s2n_fp_cfg_ok conn s' = s2n_fp_cfg_ok conn s`,
  S2N_AGREE_CASE_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0`
   [S2N_HCK_ROOTS_CFG; s2n_fp_cfg_ok]
   [s2n_fp_cfg_ok; s2n_fp_default_certs; MAP]
   [S2N_FP_MAP_ONLY_EQ]);;

let S2N_HCK_FPL_POL_OF = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (S2N_HCK_ROOTS_CFG conn) s s'
     ==> s2n_agree (s2n_fp_config conn s) s s'
     ==> s2n_agree (s2n_pol_regions conn s) s s'
     ==> s2n_agree (s2n_fpl_pol conn s) s s'`,
  REPEAT GEN_TAC THEN
  S2N_AGREE_BODY_TAC [S2N_HCK_ROOTS_CFG; s2n_fp_config]
    [s2n_fpl_pol; s2n_fpl_polbase; S2N_AGREE_APPEND; S2N_AGREE_CONS;
     S2N_AGREE_NIL] []);;

let S2N_HCK_POL_REGIONS_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (S2N_HCK_ROOTS_CFG conn) s s'
     ==> s2n_agree (s2n_fp_config conn s) s s'
     ==> s2n_agree (s2n_pol_regions conn s) s s'
     ==> s2n_pol_regions conn s' = s2n_pol_regions conn s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_POL_REGIONS_EQ THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `conn:int64`]
               S2N_HCK_FPL_POL_OF) THEN
  ASM_REWRITE_TAC[]);;


let S2N_HCK_CFG_AP_EQ = prove
 (`!(s:armstate) (s':armstate) cfg (conn:int64).
     s2n_agree (S2N_HCK_ROOTS_CFG conn) s s'
     ==> s2n_agree [word_add (read (memory :> bytes64
           (word_add conn (word s2n_connection__config))) s)
           (word s2n_config__domain_name_to_cert_map),8] s s'
     ==> s2n_agree (S2N_HCP_CFG_AP cfg conn s) s s'
     ==> s2n_agree (s2n_fp_default_certs (read (memory :> bytes64
           (word_add conn (word s2n_connection__config))) s)) s s'
     ==> S2N_HCP_CFG_AP cfg conn s' = S2N_HCP_CFG_AP cfg conn s`,
  S2N_AGREE_CASE_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0`
   [S2N_HCK_ROOTS_CFG; S2N_HCP_CFG_AP; s2n_fp_default_certs]
   [S2N_HCP_CFG_AP]
   [S2N_FP_CERTS_AGREE; S2N_AGREE_DEFAULT_CERTS; S2N_FP_MAP_ONLY_EQ]);;

(* the structs of the default certificates are in the read set s2n_fp_certs *)

let S2N_HCK_FP_CERTS_SLOT = prove
 (`!(ds:(num#int64)list) (cs:tls_cert list) (s:armstate).
     LENGTH ds = LENGTH cs
     ==> ALL (\p. MEM (word_add (SND p)
                         (word s2n_cert_chain_and_key__private_key),8)
                      (s2n_fp_certs ds cs s)) ds`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN GEN_TAC THEN
  REWRITE_TAC[LENGTH; ALL; NOT_SUC; SUC_INJ] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_fp_certs; MEM_APPEND; s2n_fp_cert; LET_DEF;
                LET_END_DEF; MEM; PAIR_EQ];
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `s:armstate`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `p:num#int64` THEN BETA_TAC THEN
    REWRITE_TAC[s2n_fp_certs; MEM_APPEND] THEN MESON_TAC[]]);;

(* the pieces of the foreign list that start at the configuration *)

let S2N_HCK_FOREIGN_MEM = prove
 (`!cfg (conn:int64) ms (s:armstate) (r:int64#num).
     (MEM r (s2n_fp_config conn s) \/ MEM r (s2n_fp_cfg_rel cfg conn s) \/
      MEM r (s2n_fp_cfg_ok conn s) \/ MEM r (s2n_pol_regions conn s))
     ==> MEM r (s2n_fp_foreign cfg conn ms s)`,
  REWRITE_TAC[s2n_fp_foreign; MEM_APPEND] THEN MESON_TAC[]);;

let S2N_HCK_CFG_AP_IN_FOREIGN = prove
 (`!cfg (conn:int64) (s:armstate) (r:int64#num).
     MEM r (S2N_HCP_CFG_AP cfg conn s)
     ==> MEM r (s2n_fp_cfg_rel cfg conn s) \/ MEM r (s2n_fp_cfg_ok conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HCP_CFG_AP; s2n_fp_cfg_rel; s2n_fp_cfg_ok; LET_DEF;
              LET_END_DEF; MEM_APPEND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM_APPEND; MEM] THEN
  MESON_TAC[]);;

let S2N_HCK_DEFAULT_CERTS_IN_CFG_OK = prove
 (`!(conn:int64) (s:armstate) (r:int64#num).
     MEM r (s2n_fp_default_certs (read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s))
     ==> MEM r (s2n_fp_cfg_ok conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fp_cfg_ok; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  MESON_TAC[]);;

let S2N_HCK_FOREIGN_SAME = prove(S2N_HCK_FOREIGN_SAME_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `s2n_agree (S2N_HCK_ROOTS_CFG (conn:int64)) (s0:armstate) s1`
    ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HCK_ROOTS_CFG; S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
    CONJ_TAC THENL [hck_gap_tac; hck_gap_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_foreign cfg (conn:int64) (ms:(byte list)list)
                  (s0:armstate)) s0 s1` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCK_FOREIGN_AGREE THEN
    MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`; `h:H`;
      `WL:(int64#num)list`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* each list that starts at the configuration is a sublist of the foreign *)
  SUBGOAL_THEN `!L:(int64#num)list.
      (!r. MEM r L ==> MEM r (s2n_fp_foreign cfg (conn:int64)
                                (ms:(byte list)list) (s0:armstate)))
      ==> s2n_agree L s0 s1` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HCK_AGREE_SUBLIST THEN
    EXISTS_TAC `s2n_fp_foreign cfg (conn:int64) (ms:(byte list)list)
                  (s0:armstate)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_config (conn:int64) (s0:armstate)) s0 s1`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s2n_fp_config (conn:int64) (s0:armstate)`)
       THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_cfg_rel cfg (conn:int64) (s0:armstate)) s0
      s1`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s2n_fp_cfg_rel cfg (conn:int64)
        (s0:armstate)`) THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_cfg_ok (conn:int64) (s0:armstate)) s0 s1`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s2n_fp_cfg_ok (conn:int64) (s0:armstate)`)
       THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_pol_regions (conn:int64) (s0:armstate)) s0 s1`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s2n_pol_regions (conn:int64) (s0:armstate)`)
       THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (S2N_HCP_CFG_AP cfg (conn:int64) (s0:armstate)) s0
      s1`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `S2N_HCP_CFG_AP cfg (conn:int64)
        (s0:armstate)`) THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN
    MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `s0:armstate`;
                  `r:int64#num`] S2N_HCK_CFG_AP_IN_FOREIGN) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_default_certs (read (memory :> bytes64
      (word_add (conn:int64) (word s2n_connection__config))) (s0:armstate)))
      s0 s1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s2n_fp_default_certs (read (memory :> bytes64
      (word_add (conn:int64) (word s2n_connection__config))) (s0:armstate))`)
          THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN DISJ2_TAC THEN DISJ2_TAC THEN
    DISJ1_TAC THEN
    MATCH_MP_TAC S2N_HCK_DEFAULT_CERTS_IN_CFG_OK THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree [word_add (read (memory :> bytes64
      (word_add (conn:int64) (word s2n_connection__config))) (s0:armstate))
      (word s2n_config__domain_name_to_cert_map),8] s0 s1` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCK_AGREE_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s0:armstate)` THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    REWRITE_TAC[MEM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[s2n_fp_cfg_ok; LET_DEF; LET_END_DEF; MEM_APPEND; MEM];
    ALL_TAC] THEN
  (* the pointer to the configuration is the same *)
  SUBGOAL_THEN `read (memory :> bytes64
      (word_add (conn:int64) (word s2n_connection__config))) (s1:armstate) =
      read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) (s0:armstate)`
    ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN hck_gap_tac; ALL_TAC] THEN
  REWRITE_TAC[S2N_HCP_FOREIGN_SAME] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCK_FP_CONFIG_EQ THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`s0:armstate`; `s1:armstate`; `cfg:tls_cfg`; `conn:int64`]
                 S2N_HCK_FP_CFG_REL_EQ) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`s0:armstate`; `s1:armstate`; `conn:int64`]
                 S2N_HCK_FP_CFG_OK_EQ) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`s0:armstate`; `s1:armstate`; `conn:int64`]
                 S2N_HCK_POL_REGIONS_EQ) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`s0:armstate`; `s1:armstate`; `cfg:tls_cfg`; `conn:int64`]
                 S2N_HCK_CFG_AP_EQ) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`s0:armstate`; `s1:armstate`;
                  `read (memory :> bytes64
                     (word_add (conn:int64) (word s2n_connection__config)))
                     (s0:armstate)`] S2N_AGREE_DEFAULT_CERTS) THEN
    ASM_REWRITE_TAC[];
    (* the private key pointers of the default certificates *)
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`s2n_default_certs (read (memory :> bytes64
      (word_add (conn:int64) (word s2n_connection__config))) (s0:armstate))
      (s0:armstate)`; `tls_cfg_certs cfg`; `s0:armstate`]
      S2N_HCK_FP_CERTS_SLOT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `p:num#int64` THEN BETA_TAC THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
                `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`; `s1:armstate`; `WL:(int64#num)list`;
                `(word_add (SND (p:num#int64))
                    (word s2n_cert_chain_and_key__private_key):int64,8)`]
               S2N_HCK_SAME_FOREIGN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN DISJ2_TAC THEN DISJ1_TAC THEN
    UNDISCH_TAC `MEM (word_add (SND (p:num#int64))
                    (word s2n_cert_chain_and_key__private_key):int64,8)
       (s2n_fp_certs (s2n_default_certs (read (memory :> bytes64
         (word_add (conn:int64) (word s2n_connection__config))) (s0:armstate))
         (s0:armstate)) (tls_cfg_certs cfg) s0)` THEN
    REWRITE_TAC[s2n_fp_cfg_rel; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
    MESON_TAC[];
    REWRITE_TAC[S2N_RD64] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The rest of s2n_cfg_ok: the policy, the default certificates, the         *)
(* fields of the configuration.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_FPL_DC = new_recursive_definition list_RECURSION
 `(S2N_HCK_FPL_DC ([]:(num#int64)list) (s:armstate) = ([]:(int64#num)list)) /\
  (S2N_HCK_FPL_DC (CONS (p:num#int64) ps) s =
     APPEND [SND p,s2n_cert_chain_and_key_size;
             read (memory :> bytes64 (word_add (SND p)
               (word s2n_cert_chain_and_key__private_key))) s,48]
            (S2N_HCK_FPL_DC ps s))`;;

let S2N_HCK_FPL_CFG_REST = new_definition
 `S2N_HCK_FPL_CFG_REST (pc:num) (conn:int64) (s:armstate) :
    (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND
     [word_add conn (word s2n_connection__config),8;
      word_add conn
        (word s2n_connection__client_cert_auth_type_overridden),1;
      word_add conn (word s2n_connection__client_cert_auth_type),4;
      word_add conn (word s2n_connection__psk_params__psk_list__len),4;
      word_add conn (word s2n_connection__key_update_pending),4;
      word_add conn (word s2n_connection__handshake__end_of_messages),4;
      word_add conn (word s2n_connection__secret_cb),8;
      word_add conn (word s2n_connection__async_offload_op__op_data_free),8;
      word_add conn
        (word s2n_connection__our_quic_transport_parameters__size),4;
      word_add conn (word s2n_connection__handshake__async_state),4;
      word_add conn
        (word s2n_connection__application_protocols_overridden__size),4;
      word_add conn (word s2n_connection__reader_warning_out),1;
      word_add conn (word s2n_connection__cookie__data),8;
      word_add conn (word s2n_connection__cookie__size),4]
     (APPEND (s2n_fp_config conn s)
      (APPEND (s2n_fp_cfg_ok conn s)
       (APPEND (s2n_fpl_pol conn s)
        (APPEND [word(pc + libs2n_data),libs2n_data_size]
                (S2N_HCK_FPL_DC (s2n_default_certs config s) s)))))`;;


let S2N_HCK_DC_AGREE = prove
 (`!pc (ds:(num#int64)list) (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_DC ds s) s s'
     ==> (ALL (\p. read (memory :> bytes32
               (word_add (SND p)
                 (word s2n_cert_chain_and_key__ocsp_status__size))) s' =
             word 0 /\
             read (memory :> bytes32
               (word_add (SND p)
                 (word s2n_cert_chain_and_key__sct_list__size))) s' =
             word 0 /\
             (let pkey = read (memory :> bytes64
                           (word_add (SND p)
                             (word s2n_cert_chain_and_key__private_key))) s' in
              ~(read (memory :> bytes64
                   (word_add pkey (word s2n_pkey__pkey))) s' = word 0) /\
              read (memory :> bytes64
                (word_add pkey (word s2n_pkey__size))) s' =
              word(pc + s2n_pkey_evp_size) /\
              read (memory :> bytes64
                (word_add pkey (word s2n_pkey__sign))) s' =
              word(pc + s2n_pkey_evp_sign))) ds <=>
          ALL (\p. read (memory :> bytes32
               (word_add (SND p)
                 (word s2n_cert_chain_and_key__ocsp_status__size))) s =
             word 0 /\
             read (memory :> bytes32
               (word_add (SND p)
                 (word s2n_cert_chain_and_key__sct_list__size))) s =
             word 0 /\
             (let pkey = read (memory :> bytes64
                           (word_add (SND p)
                             (word s2n_cert_chain_and_key__private_key))) s in
              ~(read (memory :> bytes64
                   (word_add pkey (word s2n_pkey__pkey))) s = word 0) /\
              read (memory :> bytes64
                (word_add pkey (word s2n_pkey__size))) s =
              word(pc + s2n_pkey_evp_size) /\
              read (memory :> bytes64
                (word_add pkey (word s2n_pkey__sign))) s =
              word(pc + s2n_pkey_evp_sign))) ds)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ALL];
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
    S2N_AGREE_BODY_TAC [S2N_HCK_FPL_DC] [] [] THEN
    S2N_SUBREG_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCK_DC_AGREE_N =
  REWRITE_RULE (S2N_RD_NORM @ [LET_DEF; LET_END_DEF]) S2N_HCK_DC_AGREE;;

let S2N_HCK_AGREE_CFG_REST = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (S2N_HCK_FPL_CFG_REST pc conn s) s s'
     ==> (S2N_HCK_CFG_REST pc conn s' <=> S2N_HCK_CFG_REST pc conn s)`,
  GEN_TAC THEN
  S2N_AGREE_CASE_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0`
   [S2N_HCK_FPL_CFG_REST; s2n_fp_config; s2n_fp_cfg_ok]
   [S2N_HCK_CFG_REST]
   [S2N_AGREE_DEFAULT_CERTS; S2N_MAP_ONLY_AGREE; S2N_HCK_AGREE_POL;
    S2N_HCK_AGREE_ECDHE; S2N_HCK_AGREE_TLS13_EQ; S2N_HCK_DC_AGREE_N;
    S2N_AGREE_POL_ECC_LE4] THEN
  S2N_SUBREG_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_FPL_DC_IN_CERTS = prove
 (`!(ds:(num#int64)list) (cs:tls_cert list) (s:armstate) (r:int64#num).
     LENGTH ds = LENGTH cs /\ MEM r (S2N_HCK_FPL_DC ds s)
     ==> MEM r (s2n_fp_certs ds cs s)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN GEN_TAC THEN
  GEN_TAC THEN
  REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; S2N_HCK_FPL_DC; MEM; MEM_APPEND;
              s2n_fp_certs] THEN
  STRIP_TAC THEN
  FIRST
   [ASM_REWRITE_TAC[] THEN NO_TAC;
    DISJ1_TAC THEN
    REWRITE_TAC[s2n_fp_cert; LET_DEF; LET_END_DEF; MEM_APPEND; MEM;
                PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    DISJ2_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`;
                   `s:armstate`; `r:int64#num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCK_CERTS_IN_CFG_REL = prove
 (`!cfg (conn:int64) (s:armstate) (r:int64#num).
     MEM r (s2n_fp_certs (s2n_default_certs (read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s) s)
       (tls_cfg_certs cfg) s)
     ==> MEM r (s2n_fp_cfg_rel cfg conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fp_cfg_rel; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  MESON_TAC[]);;

let S2N_HCK_GEOM_CFG_REST = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) (WL:(int64#num)list).
     S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
       WL /\
     S2N_HCK_EXIT conn live h WL s0 s1 /\
     LENGTH (s2n_default_certs (read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s0) s0) =
     LENGTH (tls_cfg_certs cfg)
     ==> s2n_agree (S2N_HCK_FPL_CFG_REST pc conn s0) s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `s2n_agree (S2N_HCK_ROOTS_CFG (conn:int64)) (s0:armstate) s1`
    ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HCK_ROOTS_CFG; S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
    CONJ_TAC THENL [hck_gap_tac; hck_gap_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_foreign cfg (conn:int64) (ms:(byte list)list)
                  (s0:armstate)) s0 s1` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCK_FOREIGN_AGREE THEN
    MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`; `h:H`;
      `WL:(int64#num)list`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!L:(int64#num)list.
      (!r. MEM r L ==> MEM r (s2n_fp_foreign cfg (conn:int64)
                                (ms:(byte list)list) (s0:armstate)))
      ==> s2n_agree L s0 s1` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HCK_AGREE_SUBLIST THEN
    EXISTS_TAC `s2n_fp_foreign cfg (conn:int64) (ms:(byte list)list)
                  (s0:armstate)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_config (conn:int64) (s0:armstate)) s0 s1`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s2n_fp_config (conn:int64) (s0:armstate)`)
       THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_cfg_ok (conn:int64) (s0:armstate)) s0 s1`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s2n_fp_cfg_ok (conn:int64) (s0:armstate)`)
       THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_pol_regions (conn:int64) (s0:armstate)) s0 s1`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s2n_pol_regions (conn:int64) (s0:armstate)`)
       THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_HCK_FPL_CFG_REST; LET_DEF; LET_END_DEF; S2N_AGREE_APPEND;
              S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  REPEAT CONJ_TAC THENL
   [hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac;
    hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac;
    hck_gap_tac; hck_gap_tac; hck_gap_tac; hck_gap_tac;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`s0:armstate`; `s1:armstate`; `conn:int64`]
                 S2N_HCK_FPL_POL_OF) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `WL:(int64#num)list`; `s0:armstate`; `s1:armstate`;
                  `(word(pc + libs2n_data):int64,libs2n_data_size)`]
                 S2N_HCK_SAME_APART) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCK_ENTRY_DATA_APART THEN
      MAP_EVERY EXISTS_TAC
        [`regions:(int64#num)list`; `align:num`;
         `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`; `cfg:tls_cfg`;
         `conn:int64`; `h:H`; `ms:(byte list)list`; `s0:armstate`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    FIRST_X_ASSUM(MP_TAC o SPEC `S2N_HCK_FPL_DC (s2n_default_certs
        (read (memory :> bytes64
          (word_add (conn:int64) (word s2n_connection__config)))
          (s0:armstate)) s0) s0`) THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_FOREIGN_MEM THEN DISJ2_TAC THEN DISJ1_TAC THEN
    MATCH_MP_TAC S2N_HCK_CERTS_IN_CFG_REL THEN
    MATCH_MP_TAC S2N_HCK_FPL_DC_IN_CERTS THEN ASM_REWRITE_TAC[]]);;

let S2N_HCK_CFG_OK = prove(S2N_HCK_CFG_OK_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HCK_CFG_OK_SPLIT]) THEN
  REWRITE_TAC[S2N_HCK_CFG_OK_SPLIT] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`pc:num`; `conn:int64`; `s0:armstate`; `s1:armstate`]
                 S2N_HCK_AGREE_CFG_REST) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC S2N_HCK_GEOM_CFG_REST THEN
      MAP_EVERY EXISTS_TAC
        (filter (fun t -> t <> `pc:num`) hck_ent_ex) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;
