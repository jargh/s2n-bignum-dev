(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ------------------------------------------------------------------------- *)
(* THE GLUE of the lift of the handler of the ClientHello (message type 1 of *)
(* the state machine of the server, s2n_establish_session): the lemmas and  *)
(* the functions of the proof of S2N_HSL_CH_RECV_CONTRACT of                 *)
(* s2n_contracts_discharged_ch.ml (package D5 of the lift). The proof        *)
(* applies the statement of s2n_establish_session (with the carved model of  *)
(* the connection and the configuration) at the entry state, takes the post  *)
(* of the call at the exit state s' and builds the POOL of its facts (the    *)
(* conjuncts of the post, the closure facts of the extension callbacks, the  *)
(* facts of the kept parts of the transport lemmas); the lemmas of the       *)
(* layers (s2n_hsl_ch_*_spec.ml: the choices, the key exchange, the parts    *)
(* of the invariant, the retry) are instantiated on the pool by a matcher    *)
(* (hcd_match_inst), each conclusion extending the pool, and the invariant   *)
(* at the exit is assembled from it. The names of the lemmas are S2N_HCD_*,  *)
(* of the functions hcd_*.                                                   *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kept_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_keptp_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_instance.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_esd2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_a_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_append_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_choices_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_retry_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kex_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_pres_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_transport_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_transport2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_hrr_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kemb_spec.ml";;

let hcd_short (n:int) (s:string) : string =
  if String.length s > n then String.sub s 0 n ^ "..." else s;;

let hcd_head_is (n:string) (th:thm) : bool =
  try fst(dest_const(fst(strip_comb(concl th)))) = n with _ -> false;;


let rec hcd_size (tm:term) : int =
  match tm with
    Comb(a,b) -> hcd_size a + hcd_size b
  | Abs(_,b) -> 1 + hcd_size b
  | _ -> 1;;

(* the matcher tries the variants of a conjunct (ghost variables and their
   definitions, folded numerals) only when this flag is set *)
let hcd_variants = ref false;;

(* a bound on the number of nodes of the search of the matcher *)
let hcd_node_limit = ref 30000;;

let S2N_HCD_MAP_KEEPS = prove
 (`!(l:(int64#num)list) a b.
     MAYCHANGE (MAP (\r. memory :> bytes r) l) a b
     ==> read X19 b = read X19 a /\ read X20 b = read X20 a /\
         read X29 b = read X29 a /\ read X30 b = read X30 a /\
         read SP b = read SP a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
      let c = rand(rator(lhs w)) in
      MP_TAC(ISPECL [c; `MAP (\r. memory :> bytes r) (l:(int64#num)list)`;
                     `a:armstate`; `b:armstate`]
                    MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ALL_MAP; o_DEF] THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN
        REPEAT STRIP_TAC THEN CONV_TAC ORTHOGONAL_COMPONENTS_CONV;
        DISCH_THEN ACCEPT_TAC]));;
let hcd_seq_tac =
  MATCH_MP_TAC(prove
   (`!(c:(armstate,A)component) R1 R2.
       (!s s'. R1 s s' ==> read c s' = read c s) /\
       (!s s'. R2 s s' ==> read c s' = read c s)
       ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
    REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC;;

let hcd_keep_tac (asl,w) =
  let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
  let mth = find (fun th -> match concl th with
      Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
    | _ -> false) (map snd asl) in
  let cs = rand(rator(rator(concl mth))) in
  let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
  let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
  ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w);;

let S2N_HCD_ABI_KEEPS = prove
 (`!a b. MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI a b
         ==> read X19 b = read X19 a /\ read X20 b = read X20 a /\
             read X29 b = read X29 a /\ read X30 b = read X30 a /\
             read SP b = read SP a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  UNDISCH_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI a b` THEN
  SPEC_TAC(`b:armstate`,`b:armstate`) THEN
  SPEC_TAC(`a:armstate`,`a:armstate`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT hcd_seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN hcd_keep_tac);;
let S2N_HCD_ID_SUB = prove
 (`!(L:(int64#num)list).
     (=) subsumed MAYCHANGE (MAP (\r. memory :> bytes r) L)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE; SUBSUMED_REFL] THEN
  MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV);;

let S2N_HCD_MAYCHANGE_SUB = prove
 (`!(L2:(int64#num)list) (L1:(int64#num)list).
     ALL (\r. EX (contained r) L2) L1
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) L1) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP; MAYCHANGE] THENL
   [MATCH_ACCEPT_TAC S2N_HCD_ID_SUB; ALL_TAC] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(SPEC `L2:(int64#num)list` MAYCHANGE_REGIONS_IDEMPOT)] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
let S2N_HCD_SUBSUME_APPLY = prove
 (`!(R:armstate->armstate->bool) R' s s'. R s s' /\ R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_HCD_MC_APPEND = prove
 (`!(L1:(int64#num)list) (L2:(int64#num)list).
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND L1 L2)) =
     MAYCHANGE (MAP (\r. memory :> bytes r) L1) ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; MAP; MAYCHANGE; SEQ_ID] THEN
  ASM_REWRITE_TAC[SEQ_ASSOC]);;

let S2N_HCD_MC_EQ5 = prove
 (`!(a1:int64#num) a2 a3 a4 a5 (L:(int64#num)list).
     MAYCHANGE [memory :> bytes a1; memory :> bytes a2; memory :> bytes a3;
                memory :> bytes a4; memory :> bytes a5] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L) =
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND [a1;a2;a3;a4;a5] L))`,
  REWRITE_TAC[S2N_HCD_MC_APPEND] THEN REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID]);;

let S2N_HCD_MC_EQ4 = prove
 (`!(a1:int64#num) a2 a3 a4 (L:(int64#num)list).
     MAYCHANGE [memory :> bytes a1; memory :> bytes a2; memory :> bytes a3;
                memory :> bytes a4] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L) =
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND [a1;a2;a3;a4] L))`,
  REWRITE_TAC[S2N_HCD_MC_APPEND] THEN REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID]);;

let S2N_HCD_EX_APPEND = prove
 (`!(P:A->bool) l1 l2. EX P (APPEND l1 l2) <=> EX P l1 \/ EX P l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; EX] THEN
  ASM_REWRITE_TAC[DISJ_ASSOC] THEN CONV_TAC TAUT);;

let S2N_HCD_ALL_EX_APPEND = prove
 (`!(L3:(int64#num)list) (regions:(int64#num)list) (l:(int64#num)list).
     ALL (\r. EX (contained r) regions) l
     ==> ALL (\r. EX (contained r) (APPEND L3 regions)) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_HCD_EX_APPEND] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the frame of the contract from that of s2n_establish_session *)

let S2N_HCD_FRAME_STMT =
 `!(sp:int64) (sk:num) (nw:num) (conn:int64) (config:int64) (sec:int64)
   (tlsb:int64) (ka:int64) (kl:num) (eloc:int64) (regions:(int64#num)list)
   (s0:armstate) (s1:armstate).
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
     MAYCHANGE [memory :> bytes(word_sub sp (word(sk + nw)),sk + nw);
                memory :> bytes(conn,s2n_connection_size);
                memory :> bytes(sec,8);
                memory :> bytes(tlsb,libs2n_tls_size);
                memory :> bytes(ka,kl)] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       (s2n_hsee_carves [conn,s2n_connection_size;
                         config,s2n_config_size] regions))) s0 s1 /\
    read X19 s1 = read X19 s0 /\ read X20 s1 = read X20 s0 /\
    read X29 s1 = read X29 s0 /\ read X30 s1 = read X30 s0 /\
    read SP s1 = read SP s0 /\
    EX (contained (conn,s2n_connection_size)) regions /\
    EX (contained (sec,8)) regions /\
    ALL (\r. EX (contained r) regions)
        (s2n_hsee_carves [conn,s2n_connection_size;
                          config,s2n_config_size] regions)
    ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
         MAYCHANGE [memory :> bytes(word_sub sp (word(sk + nw)),sk + nw);
                    memory :> bytes(tlsb,libs2n_tls_size);
                    memory :> bytes(ka,kl);
                    memory :> bytes(eloc,4)] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) regions)) s0 s1`;;

let S2N_HCD_FRAME = prove(S2N_HCD_FRAME_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCD_MC_EQ5; S2N_HCD_MC_EQ4] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_HCD_SUBSUME_APPLY THEN
  EXISTS_TAC
   `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r)
      (APPEND [word_sub (sp:int64) (word(sk + nw)),sk + nw;
               conn:int64,s2n_connection_size; sec:int64,8;
               tlsb:int64,libs2n_tls_size; ka:int64,kl]
       (s2n_hsee_carves [conn,s2n_connection_size;
                         config:int64,s2n_config_size] regions)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCH_FRAME_REGS THEN REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC S2N_HCD_ABI_KEEPS;
      MATCH_ACCEPT_TAC S2N_HCD_MAP_KEEPS;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
    MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
    MATCH_MP_TAC S2N_HCD_MAYCHANGE_SUB THEN
    REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[ALL; S2N_HCD_EX_APPEND; EX; CONTAINED_REFL] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_HCD_ALL_EX_APPEND THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Facts of the entry state about the blocks of the heap.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_EX_MONO = prove
 (`!(a:int64#num) (b:int64#num) (L:(int64#num)list).
     EX (contained a) L /\ contained b a ==> EX (contained b) L`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`FST(b:int64#num)`; `SND(b:int64#num)`;
                   `FST(a:int64#num)`; `SND(a:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`] CONTAINED_TRANS)
                     THEN
    REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCD_CONTAINED_PREFIX = prove
 (`!(a:int64) k n. k <= n ==> contained (a,k) (a,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC);;

(* a live block lies in a region of the model *)

let S2N_HCD_LIVE_EX = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) alloc free (h:H) (s:armstate) (b:int64) (n:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (b,n) (live h)
     ==> EX (contained (b,n)) regions`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`h:H`; `s:armstate`]
    (CONJUNCT1(REWRITE_RULE[allocator_model] th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(b:int64,n:num)` o
    REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "ALL"
                     with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the connection and the crypto parameters are live blocks *)

let S2N_HCD_HEAP_FACTS = prove
 (`!(conn:int64) (sec:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_srv_heap conn live h s /\ ~(sec = word 0) /\
     read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) s = sec
     ==> MEM (conn,s2n_connection_size) (live h) /\
         MEM (sec,s2n_crypto_parameters_size) (live h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `sec:int64`)) THEN
  ASM_MESON_TAC[]);;

(* the configuration is a live block *)

let S2N_HCD_INT_HEAP_CONFIG = prove
 (`!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> MEM (read (memory :> bytes64 (word_add conn
                (word s2n_connection__config))) s,s2n_config_size) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCD_ALL_SUB = prove
 (`!(A:int64#num) (W:int64#num) (L:(int64#num)list).
     contained A W /\ ALL (nonoverlapping W) L
     ==> ALL (nonoverlapping A) L`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`FST(W:int64#num)`; `SND(W:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`;
                   `FST(A:int64#num)`; `SND(A:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`]
                  NONOVERLAPPING_SUBREGIONS) THEN
     REWRITE_TAC[PAIR; CONTAINED_REFL] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCD_P0_SUB = prove
 (`contained (word 0:int64,1) (word 0:int64,4096)`,
  REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The facts of the entry bundle of the kept parts (S2N_HCK_ENTRY) at the    *)
(* regions written by the chain: the stack window, the connection, the       *)
(* first 8 bytes of the crypto parameters, the thread-local block, AWS-LC's  *)
(* region, and the regions of the carved model.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_ALL_EX_NOV = prove
 (`!(x:int64#num) (b:int64#num) (R:(int64#num)list).
     ALL (nonoverlapping x) R /\ EX (contained b) R
     ==> nonoverlapping x b`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; EX] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`FST(x:int64#num)`; `SND(x:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`;
                   `FST(x:int64#num)`; `SND(x:int64#num)`;
                   `FST(b:int64#num)`; `SND(b:int64#num)`]
                  NONOVERLAPPING_SUBREGIONS) THEN
     REWRITE_TAC[PAIR; CONTAINED_REFL] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCD_NOV_SYM = prove
 (`!A B:int64#num. nonoverlapping A B <=> nonoverlapping B A`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_HCD_PAIRWISE_NOV = prove
 (`!(L:(int64#num)list) a b.
     PAIRWISE nonoverlapping L /\ MEM a L /\ MEM b L /\ ~(a = b)
     ==> nonoverlapping a b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[ALL_MEM; S2N_HCD_NOV_SYM]);;

let S2N_HCD_NOV_SUB = prove
 (`!(a:int64) (k:num) (n:num) (y:int64#num).
     k <= n /\ nonoverlapping (a,n) y ==> nonoverlapping (a,k) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `FST(y:int64#num)`; `SND(y:int64#num)`;
                 `a:int64`; `k:num`; `FST(y:int64#num)`; `SND(y:int64#num)`]
                NONOVERLAPPING_SUBREGIONS) THEN
  REWRITE_TAC[PAIR; CONTAINED_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCD_CONTAINED_PREFIX THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_ENTRY_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (config:int64) (sec:int64) (sp:int64) (sk:num) (nw:num)
   (tlsb:int64) (ea:int64) (el:num) (ka:int64) (kl:num) (blocked:int64)
   (io:int64) (iol:num) (eloc:int64).
    allocator_model regions align heap_repr live alloc free /\
    heap_repr h s0 /\
    s2n_int_heap pc cfg conn live h ms s0 /\
    config = read (memory :> bytes64
               (word_add conn (word s2n_connection__config))) s0 /\
    sec = read (memory :> bytes64
             (word_add conn (word s2n_connection__secure))) s0 /\
    ~(sec = word 0) /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__client_hello__raw_message__data)))
       s0 = word 0 \/
     ~(val(read (memory :> bytes32
        (word_add conn (word s2n_connection__client_hello__raw_message__size)))
        s0) = 0)) /\
    s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
    s2n_srv_apart_stack pc sk nw sp tlsb ea el ka kl blocked io iol eloc
      regions /\
    MEM (conn,s2n_connection_size) (live h) /\
    MEM (sec,s2n_crypto_parameters_size) (live h) /\
    nonoverlapping (conn,s2n_connection_size) (config,s2n_config_size) /\
    val conn + s2n_connection_size <= 2 EXP 64 /\
    val config + s2n_config_size <= 2 EXP 64
    ==> S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h
          ms s0
          (APPEND [word_sub sp (word(sk + nw)),sk + nw;
                   conn,s2n_connection_size; sec,8;
                   tlsb,libs2n_tls_size; ka,kl]
                  (s2n_hsee_carves [conn,s2n_connection_size;
                                    config,s2n_config_size] regions))`;;

let hcd_liveex_tac b n =
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
     `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
     `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`;
     b; n] S2N_HCD_LIVE_EX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];;

let hcd_novr_tac : tactic = FIRST
  [FIRST_ASSUM ACCEPT_TAC;
   (ONCE_REWRITE_TAC[S2N_HCD_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
   (MATCH_MP_TAC S2N_HCD_ALL_EX_NOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN
    ASM_REWRITE_TAC[] THEN NO_TAC);
   (ONCE_REWRITE_TAC[S2N_HCD_NOV_SYM] THEN MATCH_MP_TAC S2N_HCD_ALL_EX_NOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
   (ONCE_REWRITE_TAC[S2N_HCD_NOV_SYM] THEN MATCH_MP_TAC S2N_HCD_NOV_SUB THEN
    EXISTS_TAC `952` THEN CONJ_TAC THENL [ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    NO_TAC);
   (MATCH_MP_TAC S2N_HCD_NOV_SUB THEN
    EXISTS_TAC `952` THEN CONJ_TAC THENL [ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    NO_TAC)];;

let hcd_carved_tm =
  `s2n_hsee_carves [conn:int64,s2n_connection_size;
                    config:int64,s2n_config_size] regions`;;

let hcd_carved_apart_tac x =
  SUBGOAL_THEN
    (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
       mk_comb(`nonoverlapping:int64#num->int64#num->bool`,x)),hcd_carved_tm))
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_HCD_ENTRY = prove(S2N_HCD_ENTRY_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th -> if hcd_head_is "s2n_srv_apart_fixed" th then
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[s2n_srv_apart_fixed; ALLPAIRS; ALL] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hcd_head_is "s2n_srv_apart_stack" th then
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[s2n_srv_apart_stack; ALL_APPEND; ALL] th))
    else NO_TAC) THEN
  SUBGOAL_THEN `EX (contained (conn:int64,s2n_connection_size)) regions`
    ASSUME_TAC THENL
   [hcd_liveex_tac `conn:int64` `(s2n_connection_size:num)`; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (config:int64,s2n_config_size) (live (h:H))`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if hcd_head_is "s2n_int_heap" th then
      MP_TAC(MATCH_MP S2N_HCD_INT_HEAP_CONFIG th) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `config:int64` then
        (fun t -> ASM_REWRITE_TAC[GSYM th] THEN NO_TAC) th
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (config:int64,s2n_config_size)) regions`
    ASSUME_TAC THENL
   [hcd_liveex_tac `config:int64` `(s2n_config_size:num)`; ALL_TAC] THEN
  SUBGOAL_THEN
    `EX (contained (sec:int64,s2n_crypto_parameters_size)) regions`
    ASSUME_TAC THENL
   [hcd_liveex_tac `sec:int64` `(s2n_crypto_parameters_size:num)`; ALL_TAC]
     THEN
  SUBGOAL_THEN `EX (contained (sec:int64,8)) regions` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(sec:int64,s2n_crypto_parameters_size)`;
                   `(sec:int64,8)`; `regions:(int64#num)list`]
                  S2N_HCD_EX_MONO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCD_CONTAINED_PREFIX THEN
      ARITH_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,1)) regions` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`(word 0:int64,1)`; `(word 0:int64,4096)`;
                         `regions:(int64#num)list`] S2N_HCD_ALL_SUB) THEN
    ASM_REWRITE_TAC[S2N_HCD_P0_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_hsee_carves_ok [conn:int64,s2n_connection_size;
                                    config:int64,s2n_config_size]`
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsee_carves_ok] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
    `ALL (nonoverlapping (config:int64,s2n_config_size))
         (s2n_hsee_carves [conn:int64,s2n_connection_size;
                           config:int64,s2n_config_size] regions)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_CARVES_BLOCK THEN ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  hcd_carved_apart_tac `(word 0:int64,4096)` THEN
  hcd_carved_apart_tac `(word pc:int64,846976)` THEN
  hcd_carved_apart_tac `(word (pc + 1016080):int64,205832)` THEN
  SUBGOAL_THEN
    `nonoverlapping (sec:int64,s2n_crypto_parameters_size)
                    (config:int64,s2n_config_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCD_PAIRWISE_NOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> if hcd_head_is "allocator_model" th then
        MP_TAC(SPECL [`h:H`; `s0:armstate`]
                (CONJUNCT1(REWRITE_RULE[allocator_model] th)))
        else NO_TAC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_HCK_ENTRY] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `sec:int64`
    then REWRITE_TAC[GSYM th] else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `config:int64`
    then REWRITE_TAC[GSYM th] else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN hcd_novr_tac;
    REWRITE_TAC[ALL; ALL_APPEND] THEN REPEAT CONJ_TAC THEN hcd_novr_tac]);;
let () = Printf.printf "ENTRY ok hyps=%d\n%!" (length (hyp S2N_HCD_ENTRY));;

(* ------------------------------------------------------------------------- *)
(* The frame of the chain as the frame of the kept parts: the registers that *)
(* the chain keeps are those of the ABI and X18, the memory is that of the   *)
(* regions written (WL). *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_FRAME_A_STMT =
 `!(sp:int64) (sk:num) (nw:num) (conn:int64) (config:int64) (sec:int64)
   (tlsb:int64) (ka:int64) (kl:num) (regions:(int64#num)list)
   (s0:armstate) (s1:armstate).
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
     MAYCHANGE [memory :> bytes(word_sub sp (word(sk + nw)),sk + nw);
                memory :> bytes(conn,s2n_connection_size);
                memory :> bytes(sec,8);
                memory :> bytes(tlsb,libs2n_tls_size);
                memory :> bytes(ka,kl)] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       (s2n_hsee_carves [conn,s2n_connection_size;
                         config,s2n_config_size] regions))) s0 s1 /\
    read X19 s1 = read X19 s0 /\ read X20 s1 = read X20 s0 /\
    read X29 s1 = read X29 s0 /\ read X30 s1 = read X30 s0 /\
    read SP s1 = read SP s0
    ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r)
           (APPEND [word_sub sp (word(sk + nw)),sk + nw;
                    conn,s2n_connection_size; sec,8;
                    tlsb,libs2n_tls_size; ka,kl]
                   (s2n_hsee_carves [conn,s2n_connection_size;
                                     config,s2n_config_size] regions))))
        s0 s1`;;

let S2N_HCD_FRAME_A = prove(S2N_HCD_FRAME_A_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCD_MC_EQ5] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCH_FRAME_REGS THEN REPEAT CONJ_TAC THENL
   [MATCH_ACCEPT_TAC S2N_HCD_ABI_KEEPS;
    MATCH_ACCEPT_TAC S2N_HCD_MAP_KEEPS;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]);;

(* the exit bundle of the kept parts (S2N_HCK_EXIT) from its literal facts *)

let S2N_HCD_EXIT_OF = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (config:int64)
    (cdata:int64) (sec:int64) (WL:(int64#num)list) (s0:armstate)
    (s1:armstate).
    read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) s0 = config /\
    read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s0 = cdata /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__secure))) s0 = sec /\
    S2N_HCP_AGREE conn s0 s1 /\
    S2N_HCK_BLOCKS_KEPT
      (FILTER (\b. ~(FST b = cdata))
              (s2n_hsee_carves_live live [conn,s2n_connection_size;
                                          config,s2n_config_size] h))
      sec s0 s1 /\
    (!a. ALL (nonoverlapping (a,1)) WL
         ==> read (memory :> bytes8 a) s1 = read (memory :> bytes8 a) s0)
    ==> S2N_HCK_EXIT conn live h WL s0 s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_HCK_EXIT; S2N_HCK_FACTS; S2N_HCH_BLOCKS_OF] THEN
  ASM_REWRITE_TAC[]);;

(* the heap at the exit of the kept parts (S2N_HCK_HEAP1) *)

let S2N_HCD_HEAP1_OF = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (cdata:int64)
    (s0:armstate).
    read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s0 = cdata /\
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
    MEM (conn,s2n_connection_size) (live h1)
    ==> S2N_HCK_HEAP1 conn live h h1 s0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_HCK_HEAP1] THEN
  ASM_REWRITE_TAC[]);;

(* a region apart from the frame of the chain is kept *)

let S2N_HCD_REGION_KEPT = prove
 (`!(conn:int64) (blocks:(int64#num)list) (sec:int64) (WL:(int64#num)list)
    (a:int64) (k:num).
    ALL (nonoverlapping (a,k)) WL
    ==> S2N_HCK_KEPT conn blocks sec WL (a,k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCK_KEPT; S2N_HCK_KB] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN
  MATCH_MP_TAC(ISPECL [`(word_add (a:int64) (word i),1)`; `(a:int64,k:num)`;
                       `WL:(int64#num)list`] S2N_HCD_ALL_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONTAINED] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `i:num` THEN
  SUBGOAL_THEN `i':num = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC);;

(* a region apart from the regions of the allocator, the stack window, the   *)
(* thread-local block and AWS-LC's region is apart from the frame WL of the  *)
(* chain                                                                     *)

let S2N_HCD_APART_WL = prove
 (`!(c:int64) (k:num) (sp:int64) (sk:num) (nw:num) (conn:int64)
    (config:int64) (sec:int64) (tlsb:int64) (ka:int64) (kl:num)
    (regions:(int64#num)list).
    nonoverlapping (c,k) (word_sub sp (word(sk + nw)),sk + nw) /\
    ALL (nonoverlapping (c,k)) regions /\
    EX (contained (conn,s2n_connection_size)) regions /\
    EX (contained (sec,8)) regions /\
    nonoverlapping (c,k) (tlsb,libs2n_tls_size) /\
    nonoverlapping (c,k) (ka,kl) /\
    s2n_hsee_carves_ok [conn,s2n_connection_size; config,s2n_config_size] /\
    ALL (nonoverlapping (word 0,1)) regions
    ==> ALL (nonoverlapping (c,k))
          (APPEND [word_sub sp (word(sk + nw)),sk + nw;
                   conn,s2n_connection_size; sec,8;
                   tlsb,libs2n_tls_size; ka,kl]
                  (s2n_hsee_carves [conn,s2n_connection_size;
                                    config,s2n_config_size] regions))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HCD_ALL_EX_NOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_HCD_ALL_EX_NOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN ASM_REWRITE_TAC[]]);;

(* the bytes of a region apart from the frame are those of the entry *)

let S2N_HCD_IO_SAME = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (WL:(int64#num)list)
    (s0:armstate) (s1:armstate) (a:int64) (k:num).
    S2N_HCK_EXIT conn live h WL s0 s1 /\ ALL (nonoverlapping (a,k)) WL
    ==> read (memory :> bytes(a,k)) s1 = read (memory :> bytes(a,k)) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_EXIT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`;
     `S2N_HCH_BLOCKS_OF (live:H->(int64#num)list) conn
        (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s0)
        (read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0)
        (h:H)`;
     `read (memory :> bytes64
        (word_add conn (word s2n_connection__secure))) s0`;
     `WL:(int64#num)list`; `s0:armstate`; `s1:armstate`;
     `(a:int64,k:num)`] S2N_HCK_FACTS_SAME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCD_REGION_KEPT THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* the ghost state with no events in flight is its fields *)

let S2N_HCD_GHOST_ETA = prove
 (`!(g:tls_ghost). tls_g_fl g = []
     ==> g = TlsGhost (tls_g_ss g) (tls_g_tr g) [] (tls_g_ri g) (tls_g_ro g)
                      (tls_g_R g) (tls_g_rest g) (tls_g_S g) (tls_g_inp g)`,
  MATCH_MP_TAC tls_ghost_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R;
              tls_g_rest; tls_g_S; tls_g_inp] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;
let () = Printf.printf "IO glue loaded\n%!";;

(* ------------------------------------------------------------------------- *)
(* The live blocks of the model are non-NULL, at distinct addresses, apart.  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_LIVE_FACTS = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) alloc free (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> ALL (\(p:int64,n:num). ~(p = word 0)) (live h) /\
         PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) (live h) /\
         PAIRWISE nonoverlapping (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`h:H`; `s:armstate`] o CONJUNCT1) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\(p:int64,n:num). ~(p = word 0) /\ aligned align p /\
                        EX (contained (p,n)) regions)
                          ((live:H->(int64#num)list) h)` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

(* a pointer that is NULL or has a size of at least 32 bytes has a size *)
let S2N_HCD_NULL_OR_SIZE = prove
 (`!(a:int64) (n:num). (~(a = word 0) ==> 32 <= n) ==> (a = word 0 \/ ~(n =
   0))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* x = y as y = x for the reads of the configuration and the secure block *)
let hcd_sym_eq (name:string) (pool:thm list) : thm list =
  let tm = (match name with
     "config" -> `read (memory :> bytes64 (word_add (conn:int64) (word 8)))
       (s0:armstate)`
   | "sec" -> `read (memory :> bytes64 (word_add (conn:int64) (word 176)))
     (s0:armstate)`
   | _ -> failwith "hcd_sym_eq") in
  map SYM (filter (fun th -> let c = concl th in is_eq c && aconv (lhs c) tm)
             pool);;

(* ------------------------------------------------------------------------- *)
(* The numeric functions of the kept part (s2n_hsl_ch_kept_spec.ml) are
   those *)
(* of the statements of the chain.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_ELP_EQ = prove
 (`!x k l. S2N_HCK_ELP x k l = s2n_elp_bytes_gcc13_O2 x k l`,
  REWRITE_TAC[S2N_HCK_ELP; s2n_elp_bytes_gcc13_O2]);;

let S2N_HCD_SPLICE_EQ = prove
 (`!(ws:(num#num#num)list) c k0 n.
     S2N_HCK_SPLICE c k0 n ws = s2n_prch_splice_gcc13_O2 c k0 n ws`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[S2N_HCK_SPLICE; s2n_prch_splice_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* The agreement of the connection from the literal facts of the posts of    *)
(* the chain: the parse keeps the pieces of the entry, the two stores of the *)
(* parse, the callbacks keep the ranges of the list, the pieces of the three *)
(* functions with the splices of the writes, and the pieces that s2n_        *)
(* establish_session leaves as the post of s2n_client_hello_recv has them.   *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_AGREE_LIT = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate) c0e c0 cci ccx ccp cn c1 c2
    v u a1 b1 d1 e1 f1 g1.
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                 s2n_elp_bytes_gcc13_O2 c0e k l) S2N_CHV2_PARSE_KEEP /\
    (cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v]) /\
    ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,u] /\
    s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp /\
    c1 = s2n_elp_bytes_gcc13_O2 ccp 4 900 /\
    c2 = s2n_elp_bytes_gcc13_O2 ccp 912 3368 /\
    s2n_elp_bytes_gcc13_O2 cn 4 900 =
    s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,a1; 660,16,b1; 748,8,d1] /\
    s2n_elp_bytes_gcc13_O2 cn 912 504 =
    s2n_elp_bytes_gcc13_O2
      (s2n_prch_splice_gcc13_O2 c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 0 504 /\
    s2n_elp_bytes_gcc13_O2 cn 1506 351 =
    s2n_elp_bytes_gcc13_O2
      (s2n_prch_splice_gcc13_O2 c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 594 351 /\
    s2n_elp_bytes_gcc13_O2 cn 1858 2422 =
    s2n_elp_bytes_gcc13_O2
      (s2n_prch_splice_gcc13_O2 c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 946 2422 /\
    S2N_CHV2_ES_PIECES conn cn s1
    ==> S2N_HCP_AGREE conn s0 s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `s1:armstate`; `c0e:num`;
                `cn:num`] S2N_HCK_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      UNDISCH_TAC `S2N_CHV2_ES_PIECES (conn:int64) cn (s1:armstate)` THEN
      REWRITE_TAC[S2N_CHV2_ES_PIECES; S2N_CHV2_ES_KEEP; S2N_HCD_ELP_EQ];
      MP_TAC(SPECL [`c0e:num`; `c0:num`; `cci:num`; `ccx:num`; `ccp:num`;
                    `cn:num`; `c1:num`; `c2:num`; `v:num`; `u:num`; `a1:num`;
                    `b1:num`; `d1:num`; `e1:num`; `f1:num`; `g1:num`]
                   S2N_HCK_AGREE_NUM) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[S2N_HCK_EQ; S2N_HCD_ELP_EQ; S2N_HCD_SPLICE_EQ] THEN
        UNDISCH_TAC `s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp` THEN
        UNDISCH_TAC `ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                                  s2n_elp_bytes_gcc13_O2 c0e k l)
                         S2N_CHV2_PARSE_KEEP` THEN
        REWRITE_TAC[s2n_erg_keeps_gcc13_O2; S2N_CHV2_KEEPS_LIST;
                    S2N_CHV2_PARSE_KEEP] THEN
        STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The classification facts from the post of the chain: the kept blocks      *)
(* (S2N_CHV2_KEPT of the chain at the exit, the contents of the live blocks  *)
(* at the entry).                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_READ_DIV8 = prove
 (`!(a:int64) (k:num) (s:armstate).
    read (memory :> bytes(word_add a (word 8),k - 8)) s =
    read (memory :> bytes(a,k)) s DIV 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `8`; `read memory (s:armstate)`]
               READ_BYTES_DIV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let S2N_HCD_BLOCKS_KEPT_OF = prove
 (`!(blocks:(int64#num)list) (cont:int64#num->num) (sec:int64)
    (s0:armstate) (s1:armstate).
    S2N_CHV2_KEPT blocks cont sec s1 /\
    ALL (\b. read (memory :> bytes b) s0 = cont b) blocks
    ==> S2N_HCK_BLOCKS_KEPT blocks sec s0 s1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_KEPT; S2N_HCK_BLOCKS_KEPT] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\b. ~(FST b = sec)
                          ==> read (memory :> bytes b) (s1:armstate) = cont b)
                     (blocks:(int64#num)list)` THEN
    UNDISCH_TAC `ALL (\b. read (memory :> bytes b) (s0:armstate) = cont b)
                     (blocks:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[S2N_HCD_READ_DIV8] THEN
    UNDISCH_TAC `ALL (\b. read (memory :> bytes b) (s0:armstate) = cont b)
                     (blocks:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(sec:int64,k:num)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let S2N_HCD_BLOCKS_KEPT_OF2 = prove
 (`!(blocks:(int64#num)list) (cont:int64#num->num) (sec:int64)
    (s0:armstate) (s1:armstate).
    (\b. read (memory :> bytes b) s0) = cont /\
    S2N_CHV2_KEPT blocks cont sec s1
    ==> S2N_HCK_BLOCKS_KEPT blocks sec s0 s1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HCD_BLOCKS_KEPT_OF THEN
  EXISTS_TAC `cont:int64#num->num` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[]);;

let S2N_HCD_CERTS_REL_LENGTH = prove
 (`!pkv ka kl schemes (ds:(num#int64)list) (cs:tls_cert list) (s:armstate).
     s2n_certs_rel pkv ka kl schemes ds cs s ==> LENGTH ds = LENGTH cs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
  GEN_TAC THEN REWRITE_TAC[s2n_certs_rel; LENGTH] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_HCD_CARVES_OK = prove
 (`!(conn:int64) (config:int64).
    val conn + s2n_connection_size <= 2 EXP 64 /\
    val config + s2n_config_size <= 2 EXP 64
    ==> s2n_hsee_carves_ok [conn,s2n_connection_size; config,s2n_config_size]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hsee_carves_ok] THEN ARITH_TAC);;

let S2N_HCD_COND_DISJ = prove
 (`!(x:A) (b:bool) y z. x = (if b then y else z) ==> x = y \/ x = z`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[]);;

(* the abstract side of the entry: the shape of the trace at a ClientHello  *)

let S2N_HCD_RECV_EV_CH = prove
 (`s2n_hsl_recv_ev (word 1:byte) = HandshakeEvent RecvClientHello`,
  REWRITE_TAC[s2n_hsl_recv_ev; tls_msg_client_hello]);;

let S2N_HCD_SHAPE_OF_VIEW = prove
 (`!P cfg (ss:byte list) (tr:tls_ev list) (ri:tls_rec list)
    (ro:tls_rec list) (R:byte list) (rest:byte list) (S:byte list)
    (m:byte list) (conn:int64) (s0:armstate).
    (?st. tls_srv_view P cfg ss tr ri ro R rest S m st F) /\
    s2n_srv_fields_in conn tr s0 /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello)
    ==> S2N_HCP_TR_SHAPE tr /\ S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
        ~tls_sent_sh (tls_ev_msgs tr)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `st:tls_server_state` MP_TAC)
                             STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tls_srv_view; LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC S2N_HCP_SHAPE_FIELDS THEN
  MAP_EVERY EXISTS_TAC [`conn:int64`; `st:tls_server_state`;
                        `s0:armstate`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "tls_srv_trace"
    with _ -> false)) THEN
  REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the decoded hello is the message of the RFC *)
let S2N_HCD_MSG_CH = prove
 (`!(l:byte list) (body:byte list) h r.
    l = body /\ tls_handshake_wf (word 1:byte,body) /\
    s2n_get_client_hello_gcc13_O2 l = SOME(h,r)
    ==> tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME(tls_ch_repair h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ACCEPT_TAC(MP (SPECL [`body:byte list`; `h:tls_client_hello`;
                          `r:byte list`] S2N_CHB_MSG_CH_HS)
      (CONJ (CONJUNCT1(CONJUNCT2 th))
            (REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2(CONJUNCT2 th)))))));;

(* the message in handshake.io, from the ghosts of the cursors and the      *)
(* pointer of the blob: the bytes read are the body, and the body is a      *)
(* handshake message of the RFC                                              *)

let S2N_HCD_WSUB = prove
 (`!(r:int32) (n:num). word_sub (word(val r + n):int32) r = word n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD; WORD_VAL] THEN
  CONV_TAC WORD_RULE);;

let S2N_HCD_BODY_EQ = prove
 (`!(conn:int64) (body:byte list) (s:armstate) (rc:int32) (wc:int32)
    (bdata:int64) (l:byte list).
    s2n_srv_io_body conn body s /\
    read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__io__read_cursor))) s
      = rc /\
    read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__io__write_cursor))) s
      = wc /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__handshake__io__blob__data))) s
      = bdata /\
    read (memory :> bytelist
      (word_add bdata (word(val rc)),val(word_sub wc rc))) s = l
    ==> l = body /\ val(word_sub wc rc) = LENGTH body /\
        LENGTH body < 2 EXP 24 /\ tls_handshake_wf (word 1:byte,body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_io_body; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && rand(concl th) = v)))
    [`l:byte list`; `bdata:int64`; `wc:int32`; `rc:int32`] THEN
  ASM_REWRITE_TAC[S2N_HCD_WSUB; VAL_WORD; DIMINDEX_32; tls_handshake_wf;
                  tls_bounded] THEN
  SUBGOAL_THEN `LENGTH (body:byte list) MOD 2 EXP 32 = LENGTH body`
  ASSUME_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the numbers of the chain, S2N_HCPA_CHAIN of the layer A, from the literal *)
(* facts of the post                                                         *)
let S2N_HCD_CHAIN_LIT = prove
 (`!(c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num) (c1:num)
    (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num) (f1:num)
    (g1:num).
    ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                 s2n_elp_bytes_gcc13_O2 c0e k l) S2N_CHV2_PARSE_KEEP /\
    (cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v]) /\
    ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,u] /\
    s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp /\
    c1 = s2n_elp_bytes_gcc13_O2 ccp 4 900 /\
    c2 = s2n_elp_bytes_gcc13_O2 ccp 912 3368 /\
    s2n_elp_bytes_gcc13_O2 cn 4 900 =
    s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,a1; 660,16,b1; 748,8,d1] /\
    s2n_elp_bytes_gcc13_O2 cn 1858 2422 =
    s2n_elp_bytes_gcc13_O2
      (s2n_prch_splice_gcc13_O2 c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 946 2422
    ==> S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCPA_CHAIN] THEN DISCH_THEN ACCEPT_TAC);;

(* the flags that the hello leaves clear: bits 2 and 5 of the byte at 3586   *)
let S2N_HCD_FRESH_FLAGS = prove
 (`!(conn:int64) (ms:(byte list)list) (s:armstate).
    s2n_int_fresh conn ms s
    ==> ~bit 2 (read (memory :> bytes8
          (word_add conn
            (word s2n_connection__client_hello__callback_invoked))) s) /\
        ~bit 5 (read (memory :> bytes8
          (word_add conn
            (word s2n_connection__client_hello__callback_invoked))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                        (ms:(byte list)list) = []` THEN
  ASM_MESON_TAC[]);;

(* D1b-xv, item 4: the blobs of the client's KEM groups (conn + 784) and the *)
(* key slot of its group (conn + 864) are zero at the entry of the two      *)
(* hellos, and so is the key object of the curve of the server's KEM group   *)
(* (conn + 760): the premise of the last conjunct of s2n_int_fresh, that the *)
(* messages of the trace without the last one have no ServerHello, holds     *)
(* for the two shapes of the trace (empty, or ClientHello and HelloRetry    *)
(* Request)                                                                  *)
let S2N_HCD_DEC_SH_CH = prove
 (`!c:byte list. ~(c = []) /\ HD c = tls_msg_client_hello
     ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello c = NONE`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_dec_typed] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake c` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[tls_dec_typed_aux];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte`
      (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)) THEN
    UNDISCH_TAC `tls_decode tls_get_handshake c = SOME (u,body)` THEN
    REWRITE_TAC[HS_DEC] THEN STRIP_TAC THEN
    UNDISCH_TAC `HD (c:byte list) = tls_msg_client_hello` THEN
    ASM_REWRITE_TAC[tls_handshake; HD] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[tls_dec_typed_aux; tls_msg_client_hello;
                    tls_msg_server_hello] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]]);;

let S2N_HCD_SENT_SH_BUTLAST = prove
 (`!ms:(byte list)list. S2N_HCP_MS_SHAPE ms ==> ~tls_sent_sh (BUTLAST ms)`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
      STRIP_ASSUME_TAC))) THENL
   [REWRITE_TAC[BUTLAST; tls_sent_sh; tls_ms_sh; tls_last_dec;
                option_DISTINCT];
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      try fst(dest_var(lhs(concl th))) = "ms" with _ -> false)) THEN
    REWRITE_TAC[BUTLAST_CLAUSES] THEN
    MP_TAC(SPEC `c:byte list` S2N_HCD_DEC_SH_CH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; tls_orelse] THEN
    ASM_REWRITE_TAC[tls_orelse; option_DISTINCT]]);;

let S2N_HCD_FRESH_KEM = prove
 (`!(conn:int64) (ms:(byte list)list) (s:armstate).
     s2n_int_fresh conn ms s /\ S2N_HCP_MS_SHAPE ms
     ==> read (memory :> bytes64 (word_add conn (word s2n_kem_srv_pkey))) s =
         word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `ms:(byte list)list` S2N_HCD_SENT_SH_BUTLAST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `s2n_int_fresh conn (ms:(byte list)list) s` THEN
  REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_MESON_TAC[]);;

let S2N_HCD_FRESH_KEMB = prove
 (`!(conn:int64) (ms:(byte list)list) (s:armstate).
     s2n_int_fresh conn ms s /\ S2N_HCP_MS_SHAPE ms
     ==> read (memory :> bytes (word_add conn (word 784),72)) s = 0 /\
         read (memory :> bytes64 (word_add conn (word 864))) s = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `ms:(byte list)list` S2N_HCD_SENT_SH_BUTLAST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `s2n_int_fresh conn (ms:(byte list)list) s` THEN
  REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_MESON_TAC[]);;

(* the initial crypto parameters are a live block *)
let S2N_HCD_HEAP_INI = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_srv_heap conn live h s /\
     ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__initial))) s = word 0)
     ==> MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s,
              s2n_crypto_parameters_size) (live h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

(* the handshake hashes are a live block, in the middle of the owned list *)
let S2N_HCD_OWNED_HASH_MEM = prove
 (`!(conn:int64) (s:armstate).
     ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__handshake__hashes))) s = word 0)
     ==> MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s,
              s2n_handshake_hashes_size)
             (BUTLAST(TL(s2n_owned conn s)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; TL; BUTLAST; NOT_CONS_NIL;
              COND_CLAUSES; MEM; s2n_fp_blk; PAIR_EQ] THEN
  ASM_REWRITE_TAC[]);;

(* the initial block is not the stored hello *)
let S2N_HCD_NOV_SAME = prove
 (`!(a:int64) m n. nonoverlapping (a,m) (a,n) <=> m = 0 \/ n = 0`,
  REWRITE_TAC[nonoverlapping; NONOVERLAPPING_MODULO_REFL]);;

let S2N_HCD_INI_LOGIC = prove
 (`!(ini:int64) (cd:int64) (n:num).
     ~(ini = word 0) /\ (cd = word 0 \/ ~(n = 0)) /\ ini = cd
     ==> ~nonoverlapping (ini,(if ini = word 0 then 0 else 952))
                         (cd,(if cd = word 0 then 0 else n))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ini:int64`)) THEN
  REWRITE_TAC[S2N_HCD_NOV_SAME] THEN
  ASM_CASES_TAC `cd:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_disj(concl th) then
    DISJ_CASES_THEN2 MP_TAC MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HCD_INI_CDATA = prove
 (`!(conn:int64) (s:armstate).
     PAIRWISE nonoverlapping (s2n_owned conn s) /\
     ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__initial))) s = word 0) /\
     (read (memory :> bytes64
        (word_add conn
          (word s2n_connection__client_hello__raw_message__data))) s = word 0
      \/ ~(val(read (memory :> bytes32
         (word_add conn
           (word s2n_connection__client_hello__raw_message__size))) s) = 0))
     ==> ~(read (memory :> bytes64
             (word_add conn (word s2n_connection__initial))) s =
           read (memory :> bytes64
             (word_add conn
               (word s2n_connection__client_hello__raw_message__data))) s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th -> if hcd_head_is "PAIRWISE" th then MP_TAC th
                          else NO_TAC) THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; PAIRWISE; ALL; s2n_fp_blk;
              NONOVERLAPPING_MODULO_REFL] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  (fun (asl,w) ->
    let logic = SPECL
      [`read (memory :> bytes64 (word_add (conn:int64) (word 168)))
          (s:armstate)`;
       `read (memory :> bytes64 (word_add (conn:int64) (word 2752)))
          (s:armstate)`;
       `val(read (memory :> bytes32 (word_add (conn:int64) (word 2760)))
             (s:armstate))`] S2N_HCD_INI_LOGIC in
    let get t = snd(find (fun (_,th) -> aconv (concl th) t) asl) in
    let ant = map get (conjuncts(lhand(concl logic))) in
    let nov = snd(find (fun (_,th) ->
        let c = concl th in
        (try fst(dest_const(rator(rator c))) = "nonoverlapping"
         with _ -> false) &&
        free_in `word 168:int64` (lhand c) &&
        free_in `word 2752:int64` (rand c)) asl) in
    ACCEPT_TAC (MP (NOT_ELIM (MP logic (end_itlist CONJ ant))) nov) (asl,w)));;
(* the handshake hashes block is apart from the first 8 bytes of the secure *)
(* parameters (the owned blocks are pairwise apart)                          *)

let S2N_HCD_HASH_LOGIC = prove
 (`!(hs:int64) (sec:int64).
     ~(hs = word 0) /\ ~(sec = word 0)
     ==> nonoverlapping (hs,(if hs = word 0 then 0 else 496))
                        (sec,(if sec = word 0 then 0 else 952))
         ==> nonoverlapping (hs,496) (sec,8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_HCD_NOV_SYM] THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HCD_NOV_SUB THEN EXISTS_TAC `952` THEN
  CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HCD_HASH_SEC_APART = prove
 (`!(conn:int64) (s:armstate).
     PAIRWISE nonoverlapping (s2n_owned conn s) /\
     ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__handshake__hashes))) s = word 0)
           /\
     ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__secure))) s = word 0)
     ==> nonoverlapping
           (read (memory :> bytes64
             (word_add conn (word s2n_connection__handshake__hashes))) s,
            s2n_handshake_hashes_size)
           (read (memory :> bytes64
             (word_add conn (word s2n_connection__secure))) s,8)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th -> if hcd_head_is "PAIRWISE" th then MP_TAC th
                          else NO_TAC) THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; PAIRWISE; ALL; s2n_fp_blk;
              NONOVERLAPPING_MODULO_REFL] THEN
  STRIP_TAC THEN
  (fun (asl,w) ->
    let logic = SPECL
      [`read (memory :> bytes64 (word_add (conn:int64) (word 1912)))
          (s:armstate)`;
       `read (memory :> bytes64 (word_add (conn:int64) (word 176)))
          (s:armstate)`] S2N_HCD_HASH_LOGIC in
    let get t = snd(find (fun (_,th) -> aconv (concl th) t) asl) in
    let ant = map get (conjuncts(lhand(concl logic))) in
    let nov = snd(find (fun (_,th) ->
        let c = concl th in
        (try fst(dest_const(rator(rator c))) = "nonoverlapping"
         with _ -> false) &&
        free_in `word 1912:int64` (lhand c) &&
        free_in `word 176:int64` (rand c)) asl) in
    ACCEPT_TAC (MP (MP logic (end_itlist CONJ ant)) nov) (asl,w)));;
(* a region inside an owned block (not the connection, not the stored hello) *)
(* and apart from the first 8 bytes of the secure parameters is read the     *)
(* same at the exit as at the entry                                          *)

let S2N_HCD_OWNED_SAME = prove
 (`!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
    (s0:armstate) (s1:armstate) (WL:(int64#num)list) (p:int64) (m:num)
    (a:int64) (k:num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    MEM (p,m) (BUTLAST(TL(s2n_owned conn s0))) /\
    contained (a,k) (p,m) /\
    nonoverlapping (a,k)
      (read (memory :> bytes64
        (word_add conn (word s2n_connection__secure))) s0,8)
    ==> read (memory :> bytes(a,k)) s1 = read (memory :> bytes(a,k)) s0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`;
     `S2N_HCH_BLOCKS_OF (live:H->(int64#num)list) conn
        (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s0)
        (read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0)
        (h:H)`;
     `read (memory :> bytes64
        (word_add conn (word s2n_connection__secure))) s0`;
     `WL:(int64#num)list`; `s0:armstate`; `s1:armstate`;
     `(a:int64,k:num)`] S2N_HCK_FACTS_SAME) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> if hcd_head_is "S2N_HCK_EXIT" th
                              then MP_TAC th else NO_TAC) THEN
      REWRITE_TAC[S2N_HCK_EXIT];
      MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
         `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`; `pc:num`;
         `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
         `s0:armstate`; `WL:(int64#num)list`;
         `read (memory :> bytes64
            (word_add conn (word s2n_connection__config))) s0`;
         `read (memory :> bytes64
            (word_add conn
              (word s2n_connection__client_hello__raw_message__data))) s0`;
         `read (memory :> bytes64
            (word_add conn (word s2n_connection__secure))) s0`;
         `p:int64`; `m:num`; `(a:int64,k:num)`] S2N_HCK_OWNED_KEPT) THEN
      FIRST_X_ASSUM(fun th -> if hcd_head_is "S2N_HCK_ENTRY" th
                              then MP_TAC th else NO_TAC) THEN
      REWRITE_TAC[S2N_HCK_ENTRY] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;
(* a region inside a static region (apart from the frame) is kept *)
let S2N_HCD_STATIC_SAME = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (WL:(int64#num)list)
    (s0:armstate) (s1:armstate) (X:int64#num) (a:int64) (k:num).
    S2N_HCK_EXIT conn live h WL s0 s1 /\ ALL (nonoverlapping X) WL /\
    contained (a,k) X
    ==> read (memory :> bytes(a,k)) s1 = read (memory :> bytes(a,k)) s0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCD_IO_SAME THEN
  MAP_EVERY EXISTS_TAC [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                        `WL:(int64#num)list`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(a:int64,k:num)`; `X:int64#num`; `WL:(int64#num)list`]
                S2N_HCD_ALL_SUB) THEN
  ASM_REWRITE_TAC[]);;

(* the live blocks inside the static regions are empty *)
let S2N_HCD_CONT_NOV_EMPTY = prove
 (`!(p:int64) (n:num) (S:int64#num).
     contained (p,n) S /\ nonoverlapping S (p,n) ==> n = 0`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?b:int64 m:num. S = (b,m)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[CONTAINED] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "contained"
                     with _ -> false)) THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NONOVERLAPPING] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
      "nonoverlapping"
                     with _ -> false)) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY EXISTS_TAC [`j:num`; `0`] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ACCEPT_TAC o SYM));;

let S2N_HCD_LIVE_STATIC = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) alloc free (h:H) (s:armstate)
    (S1:int64#num) (S2:int64#num) (S3:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     ALL (nonoverlapping S1) regions /\ ALL (nonoverlapping S2) regions /\
     ALL (nonoverlapping S3) regions
     ==> ALL (\b. EX (contained b) [S1; S2; S3] ==> SND b = 0) (live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `n:num`] THEN DISCH_TAC THEN
  REWRITE_TAC[EX; SND] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
     `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
     `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
     `p:int64`; `n:num`] S2N_HCD_LIVE_EX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  STRIP_TAC THENL
   (map (fun st ->
      MATCH_MP_TAC S2N_HCD_CONT_NOV_EMPTY THEN
      EXISTS_TAC `p:int64` THEN EXISTS_TAC st THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HCD_ALL_EX_NOV THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[])
    [`S1:int64#num`; `S2:int64#num`; `S3:int64#num`]));;

(* a numeral offset inside a region at a numeral address *)
let S2N_HCD_CONT_WORD = prove
 (`!(a:num) (b:num) (k:num) (n:num).
     a <= b /\ b + k <= a + n
     ==> contained (word b:int64,k) (word a:int64,n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `d:num` o REWRITE_RULE[LE_EXISTS])
                              ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `d + i:num` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC WORD_RULE]);;

(* the disjunction of the invariant about the stored hello *)
let S2N_HCD_OR_FROM_IMP = prove
 (`!(c:int64) (v:num). (~(c = word 0) ==> 32 <= v) ==> c = word 0 \/ ~(v = 0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* the contents function of the entry holds for all the live blocks *)
let S2N_HCD_ALL_CONT = prove
 (`!(l:(int64#num)list) (cont:int64#num->num) (s0:armstate).
    (\b. read (memory :> bytes b) s0) = cont
    ==> ALL (\blk. read (memory :> bytes blk) s0 = cont blk) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[] THEN SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL]);;

(* a block with another form of its size *)
let S2N_HCD_MEM_LEN = prove
 (`!(p:int64) (n:num) (m:num) (l:(int64#num)list).
    n = m /\ MEM (p,n) l ==> MEM (p,m) l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> SUBST1_TAC(SYM(CONJUNCT1 th)) THEN
                       ACCEPT_TAC(CONJUNCT2 th)));;

let S2N_HCD_NEWBLOCK = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) alloc free (h:H) (s:armstate) (n:num) (h1:H)
    (s1:armstate).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ heap_repr h1 s1 /\
     MEM (FST (alloc h n),n) (live h1)
     ==> !b. MEM b (live h) ==> nonoverlapping b (FST (alloc h n),n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(fun th ->
    let model = CONJUNCT1 th and r1 = CONJUNCT1 (CONJUNCT2 th)
    and r2 = CONJUNCT1 (CONJUNCT2 (CONJUNCT2 th))
    and mem = CONJUNCT2 (CONJUNCT2 (CONJUNCT2 th)) in
    let cs = CONJUNCTS model in
    let c1 = el 0 cs and c3 = el 2 cs in
    let alive = CONJUNCT1 (MP (SPECL [`h1:H`; `s1:armstate`] c1) r2) in
    let nzfull = MP (SPEC `(FST ((alloc:H->num->int64#H) h n),n)`
                       (REWRITE_RULE[GSYM ALL_MEM] alive)) mem in
    let nz = CONJUNCT1 (CONV_RULE(DEPTH_CONV GEN_BETA_CONV) nzfull) in
    let pair_eq = SYM (ISPEC `(alloc:H->num->int64#H) h n` PAIR) in
    let all3 = CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (MP (SPECL
      [`h:H`; `s:armstate`; `n:num`; `FST ((alloc:H->num->int64#H) h n)`;
       `SND ((alloc:H->num->int64#H) h n)`] c3)
      (CONJ r1 (CONJ pair_eq nz))))) in
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN DISCH_TAC THEN
    MP_TAC(SPEC `(q:int64,m:num)` (REWRITE_RULE[GSYM ALL_MEM] all3)) THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[S2N_HCD_NOV_SYM] THEN SIMP_TAC[]));;

(* the new block is apart from the old live blocks (but a few), with the
   length of the body *)
let S2N_HCD_NB_FINAL = prove
 (`!(l:(int64#num)list) (p:int64) (n:num) (m:num) (P:int64#num->bool).
     n = m /\ (!b. MEM b l ==> nonoverlapping b (p,n))
     ==> (!b. MEM b l /\ P b ==> nonoverlapping b (p,m))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> SUBST1_TAC(SYM(CONJUNCT1 th)) THEN
                       ASSUME_TAC(CONJUNCT2 th)) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let () = Printf.printf "DERIVED lemmas loaded\n%!";;

(* ---- the lemmas on the old curves (hrr and policy chain) ---- *)

(* a list of the form  h ++ b  read from the position of the end of h *)
let S2N_HCD_SUB_LIST_APPEND_RIGHT = prove
 (`!(h:A list) b k. SUB_LIST(LENGTH h,k) (APPEND h b) = SUB_LIST(0,k) b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND; SUB_LIST_CLAUSES] THEN
  ASM_REWRITE_TAC[]);;

(* the framing of a handshake message: the body is what follows the header *)
let S2N_HCD_FRAMED = prove
 (`!m t body. tls_decode tls_get_handshake m = SOME(t,body)
              ==> SUB_LIST(4,LENGTH m - 4) m = body`,
  REPEAT GEN_TAC THEN
  MP_TAC(MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE) THEN
  DISCH_THEN(MP_TAC o SPECL [`m:byte list`; `(t:byte,body:byte list)`]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tls_handshake; tls_vector] THEN
  SUBGOAL_THEN
   `CONS (t:byte) (APPEND (tls_uint 3 (LENGTH (body:byte list))) body) =
    APPEND (CONS t (tls_uint 3 (LENGTH (body:byte list)))) body`
   SUBST1_TAC THENL
   [REWRITE_TAC[APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH (CONS (t:byte) (tls_uint 3 (LENGTH (body:byte list)))) = 4`
    ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH; LENGTH_TLS_UINT] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`CONS (t:byte) (tls_uint 3 (LENGTH (body:byte list)))`;
                 `body:byte list`; `LENGTH (body:byte list)`]
                S2N_HCD_SUB_LIST_APPEND_RIGHT) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; SUB_LIST_LENGTH] THEN
  REWRITE_TAC[ARITH_RULE `(4 + n) - 4 = n`] THEN DISCH_THEN ACCEPT_TAC);;

(* the hello of a message that decodes, from the library's decode of its
   body *)
let S2N_HCD_CH_OF_MSG = prove
 (`!m ch hello hrest.
     tls_msg_ch m = SOME ch /\
     s2n_get_client_hello_gcc13_O2 (SUB_LIST(4,LENGTH m - 4) m) =
       SOME(hello,hrest)
     ==> ch = tls_ch_repair hello`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_msg_ch] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake m` (cases "option")) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[tls_msg_ch_aux; option_DISTINCT]; ALL_TAC] THEN
  MP_TAC(ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte`
    (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)) THEN
  MP_TAC(SPECL [`m:byte list`; `t:byte`; `body:byte list`] S2N_HCD_FRAMED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tls_msg_ch_aux] THEN
  ASM_CASES_TAC `t = tls_msg_client_hello` THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`body:byte list`; `hello:tls_client_hello`;
                `hrest:byte list`] S2N_CHB_LENIENT_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `tls_ch_dec (tls_get_client_hello_lenient body) = SOME ch` THEN
  ASM_REWRITE_TAC[tls_ch_dec; option_INJ] THEN MESON_TAC[]);;

(* the groups of the first hello (when they decode) are those of the second,
   which decode too (S2N_HCR_GROUPS1 of s2n_hsl_ch_retry_spec.ml) *)
let S2N_HCD_GROUPS1 = S2N_HCR_GROUPS1;;

(* a curve recorded for the first hello is among the groups of the second *)
let S2N_HCD_OLDC_CORE = prove
 (`!m hello1 hrest1 hello2 code test.
     tls_opt_all (\ch. tls_opt_all (\gs. MEM (code:int16) gs)
                                    (tls_ch_groups ch)) (tls_msg_ch m) /\
     s2n_get_client_hello_gcc13_O2 (SUB_LIST(4,LENGTH m - 4) m) =
       SOME(hello1,hrest1) /\
     s2n_pch_retry_ok_gcc13_O2 test (s2n_pch_hview hello1)
       (s2n_pch_hview hello2)
     ==> ?gs2. tls_ch_groups (tls_ch_repair hello2) = SOME gs2 /\
               MEM code gs2`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ch1:tls_client_hello` ASSUME_TAC)
    (ISPEC `tls_msg_ch m` (cases "option")) THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `gs1:int16 list` ASSUME_TAC)
    (ISPEC `tls_ch_groups ch1` (cases "option")) THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `ch1:tls_client_hello`;
                `hello1:tls_client_hello`; `hrest1:byte list`]
               S2N_HCD_CH_OF_MSG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `hello1:tls_client_hello` (cases "tls_client_hello")) THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:int16` (X_CHOOSE_THEN `r1:byte list`
    (X_CHOOSE_THEN `s1:byte list` (X_CHOOSE_THEN `c1:int16 list`
    (X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `e1:tls_exts option`
      SUBST_ALL_TAC)))))) THEN
  MP_TAC(ISPEC `hello2:tls_client_hello` (cases "tls_client_hello")) THEN
  DISCH_THEN(X_CHOOSE_THEN `v2:int16` (X_CHOOSE_THEN `r2:byte list`
    (X_CHOOSE_THEN `s2:byte list` (X_CHOOSE_THEN `c2:int16 list`
    (X_CHOOSE_THEN `m2:byte list` (X_CHOOSE_THEN `e2:tls_exts option`
      SUBST_ALL_TAC)))))) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && (try fst(dest_var(lhs(concl th))) = "ch1"
                           with _ -> false)
    then SUBST_ALL_TAC th else NO_TAC) THEN
  MP_TAC(SPECL [`test:bool`; `v1:int16`; `r1:byte list`; `s1:byte list`;
    `c1:int16 list`; `m1:byte list`; `e1:tls_exts option`; `v2:int16`;
    `r2:byte list`; `s2:byte list`; `c2:int16 list`; `m2:byte list`;
    `e2:tls_exts option`; `gs1:int16 list`]
    S2N_HCD_GROUPS1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `gs1:int16 list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HCD_FRESH_NIL = prove
 (`!(conn:int64) (ms:(byte list)list) (s:armstate).
     s2n_int_fresh conn ms s
     ==> (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = []
          ==> ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s
                         = word 0)
              [s2n_connection__kex_params__server_ecc_evp_params;
               s2n_connection__kex_params__mutually_supported_curves;
               s2n_connection__kex_params__mutually_supported_curves + 8;
               s2n_connection__kex_params__mutually_supported_curves + 16;
               s2n_connection__kex_params__mutually_supported_curves + 24;
               s2n_connection__kex_params__client_ecc_evp_params;
               s2n_connection__kex_params__client_ecc_evp_params +
               s2n_ecc_evp_params__evp_pkey])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MP_TAC (CONJUNCT1 th)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun h -> MP_TAC(MP th h))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* with a ClientHello received, a curve in the slots (616 + 8 * j, that is
   s2n_connection__kex_params__mutually_supported_curves) is the j-th of the
   policy's list and among the groups of that hello *)
let S2N_HCD_FRESH_CONS = prove
 (`!(conn:int64) (ms:(byte list)list) (s:armstate) (c:byte list).
     s2n_int_fresh conn ms s /\
     FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [c]
     ==> !j. j < 4
             ==> read (memory :> bytes64
                    (word_add conn
                      (word(616 + 8 * j)))) s = word 0 \/
                 (j < LENGTH (s2n_pol_curve_list conn s) /\
                  read (memory :> bytes64
                    (word_add conn
                      (word(616 + 8 * j)))) s =
                  EL j (s2n_pol_curve_list conn s) /\
                  tls_opt_all
                   (\ch. tls_opt_all
                          (\gs. MEM (read (memory :> bytes16
                                      (read (memory :> bytes64
                                        (word_add conn
                                          (word(616 + 8 * j)))) s)) s) gs)
                          (tls_ch_groups ch))
                   (tls_msg_ch c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> MP_TAC (el 4 (CONJUNCTS th)))
                             ASSUME_TAC) THEN
  ASM_REWRITE_TAC[LAST; NOT_CONS_NIL; ALL] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` MP_TAC THENL
   [ASM_ARITH_TAC;
    DISCH_THEN(REPEAT_TCL STRIP_THM_THEN SUBST_ALL_TAC) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCD_INT_CH_FIRST = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate) (c:byte list).
     s2n_int_ch conn live h ms s /\
     FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [c]
     ==> ?hello hrest.
           s2n_get_client_hello_gcc13_O2 (SUB_LIST(4,LENGTH c - 4) c) =
             SOME(hello,hrest) /\
           s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) (read memory s) =
           s2n_pch_hview hello /\
           tls_msg_ch c = SOME (tls_ch_repair hello)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> MP_TAC (CONJUNCT2 th)) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[LAST; NOT_CONS_NIL] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th -> if is_exists(concl th) then ACCEPT_TAC th
                          else NO_TAC));;

let S2N_HCD_HELLO_GROUPS = prove
 (`!l hv hr hsid hcs hcm hes hrest (gs2:int16 list) (ig:int16).
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     tls_ch_groups (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) =
       SOME gs2 /\
     ig = tls_ext_supported_groups
     ==> S2N_KT_GROUPS (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                         ig) = gs2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `ClientHello hv hr hsid hcs hcm hes`;
                `hrest:byte list`] S2N_HSL_CH_HELLO_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[S2N_HSL_CH_EXTS] THEN
  MP_TAC(SPECL [`tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)`;
                `gs2:int16 list`] S2N_CHB_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:byte list` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
                          tls_ext_supported_groups = SOME d` THEN
  REWRITE_TAC[tls_ch_repair] THEN
  STRUCT_CASES_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[tls_ch_ext; option_DISTINCT; option_INJ] THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[S2N_CHV2_EXTD; option_DISTINCT] THEN
  SUBGOAL_THEN `(@d':byte list. SOME d = SOME d') = d` SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:byte list` THEN BETA_TAC THEN
    REWRITE_TAC[option_INJ] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_GROUPS] THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:int16 list` THEN BETA_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_HCD_POL_ARR_EL = prove
 (`!n (a:int64) (s:armstate) i. i < n
     ==> EL i (s2n_pol_arr a n s) =
         read (memory :> bytes64 (word_add a (word (8 * i)))) s`,
  INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `s:armstate`; `i:num`] THEN
  REWRITE_TAC[s2n_pol_arr] THEN
  STRUCT_CASES_TAC(ISPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[EL; HD; MULT_CLAUSES; WORD_ADD_0];
    REWRITE_TAC[EL; TL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add (a:int64) (word 8)`;
                                  `s:armstate`; `n':num`]) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC n' = n \/ SUC n' < n` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `word_add (word_add (a:int64) (word 8)) (word (8 * n')) =
                  word_add a (word (8 * SUC n'))` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_SUC; ADD_SYM] THEN CONV_TAC WORD_RULE;
      REWRITE_TAC[]]]);;

let S2N_HCD_POL_ARR_LENGTH = prove
 (`!n (a:int64) (s:armstate). LENGTH (s2n_pol_arr a n s) = n`,
  INDUCT_TAC THEN REWRITE_TAC[s2n_pol_arr; LENGTH] THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_READ64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HCD_ELP64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> word(s2n_elp_bytes_gcc13_O2 d k 8):int64 =
         read (memory :> bytes64(word_add a (word k))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `k:num`; `s:armstate`]
               S2N_HCD_READ64) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; ARITH_RULE `8 * 8 = 64`] THEN
  MP_TAC(INST_TYPE [`:64`,`:N`]
          (SPEC `d DIV 2 EXP (8 * k)` WORD_MOD_SIZE)) THEN
  REWRITE_TAC[DIMINDEX_64]);;

let S2N_HCD_CURVE_LIST = prove
 (`!(conn:int64) (s0:armstate) (config:int64) (override:int64)
    (cpolicy:int64) (eccp:int64) (nc:byte) (ecurves:int64).
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    read (memory :> bytes64
      (word_add (if override = word 0 then cpolicy else override)
                (word 40))) s0 = eccp /\
    ~(eccp = word 0) /\
    read (memory :> bytes8 eccp) s0 = nc /\
    read (memory :> bytes64 (word_add eccp (word 8))) s0 = ecurves
    ==> s2n_pol_curve_list conn s0 = s2n_pol_arr ecurves (val nc) s0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_pol_curve_list; s2n_pol_ep; s2n_policy_of; LET_DEF;
              LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_CHS = prove
 (`!ms. S2N_HCP_MS_SHAPE ms
        ==> FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [] \/
            (?c. FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms =
                 [c])`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `hh:byte list`
       STRIP_ASSUME_TAC))) THENL
   [DISJ1_TAC THEN REWRITE_TAC[FILTER];
    DISJ2_TAC THEN EXISTS_TAC `c:byte list` THEN
    SUBGOAL_THEN `HD (hh:byte list) = tls_msg_server_hello` ASSUME_TAC THENL
     [UNDISCH_TAC `tls_hello_retry_request hh` THEN
      REWRITE_TAC[tls_hello_retry_request] THEN
      DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[tls_handshake; HD];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(tls_msg_server_hello = tls_msg_client_hello)`
      ASSUME_TAC THENL
     [REWRITE_TAC[tls_msg_server_hello; tls_msg_client_hello] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FILTER]]);;

let S2N_HCD_HEXT_EXTENT = prove
 (`!(e:tls_exts option) (k:num). s2n_pch_hext e k = S2N_CHV2_EXTENT e k`,
  GEN_TAC THEN GEN_TAC THEN
  MP_TAC(ISPEC `e:tls_exts option` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_pch_hext; S2N_CHV2_EXTENT]);;

let S2N_HCD_HVIEW_EQ = prove
 (`!h. s2n_pch_hview h = S2N_CHV2_HVIEW h`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_client_hello` (cases "tls_client_hello")) THEN
  REWRITE_TAC[s2n_pch_hview; S2N_CHV2_HVIEW; S2N_HCD_HEXT_EXTENT]);;

let S2N_HCD_TUP6 = prove
 (`!(v:A#B#C#D#E#F) a b c d e f.
     FST v = a /\ FST (SND v) = b /\ FST (SND (SND v)) = c /\
     FST (SND (SND (SND v))) = d /\ FST (SND (SND (SND (SND v)))) = e /\
     SND (SND (SND (SND (SND v)))) = f
     ==> (a,b,c,d,e,f) = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN REWRITE_TAC[PAIR]);;

let S2N_HCD_OLDC_STMT =
 `!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s0:armstate) (c0e:num) (nc:byte) (ecv:num->int64) (eids:num->int16)
    (ecurves:int64) (eccp:int64) (config:int64) (override:int64)
    (cpolicy:int64) (ig:int16) (l:byte list) (hv:int16)
    (hr:byte list) (hsid:byte list) (hcs:int16 list) (hcm:byte list)
    (hes:tls_exts option) (hrest:byte list) (test:bool)
    (lv0:byte) (r0:byte list) (sid0:int32#byte list) (cs0:int32#byte list)
    (cm0:int32#byte list) (e0:num->(int32#byte list)#int16).
    s2n_int_fresh conn ms s0 /\ s2n_int_ch conn live h ms s0 /\
    S2N_HCP_MS_SHAPE ms /\
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    read (memory :> bytes64
      (word_add (if override = word 0 then cpolicy else override)
                (word 40))) s0 = eccp /\
    ~(eccp = word 0) /\
    read (memory :> bytes8 eccp) s0 = nc /\
    read (memory :> bytes64 (word_add eccp (word 8))) s0 = ecurves /\
    (\i. read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s0) =
    ecv /\
    (\i. read (memory :> bytes16 (ecv i)) s0) = eids /\
    ig = tls_ext_supported_groups /\
    s2n_get_client_hello_gcc13_O2 l =
      SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
    (~(ms = [])
     ==> s2n_pch_retry_ok_gcc13_O2 test (lv0,r0,sid0,cs0,cm0,e0)
           (S2N_CHV2_HVIEW (ClientHello hv hr hsid hcs hcm hes))) /\
    FST (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
                               (read memory s0)) = lv0 /\
    FST (SND (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
                                    (read memory s0))) = r0 /\
    FST (SND (SND (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
                                         (read memory s0)))) = sid0 /\
    FST (SND (SND (SND (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
                                              (read memory s0))))) = cs0 /\
    FST (SND (SND (SND (SND (s2n_pch_view_gcc13_O2
                              (word_add conn (word 2752))
                              (read memory s0)))))) = cm0 /\
    SND (SND (SND (SND (SND (s2n_pch_view_gcc13_O2
                              (word_add conn (word 2752))
                              (read memory s0)))))) = e0
    ==> S2N_KT_CURS (val nc) ecv eids
          (S2N_KT_GROUPS (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                                        ig)) c0e`;;


let S2N_HCD_IS_RETRY_IMP th =
  let c = concl th in
  is_imp c &&
  (try fst(dest_const(fst(strip_comb(snd(dest_imp c)))))
         = "s2n_pch_retry_ok_gcc13_O2"
   with _ -> false);;

let S2N_HCD_OLDC = prove(S2N_HCD_OLDC_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KT_CURS] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `word(s2n_elp_bytes_gcc13_O2 c0e (616 + 8 * k) 8):int64 =
    read (memory :> bytes64 (word_add conn (word (616 + 8 * k)))) s0`
   SUBST1_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `616 + 8 * k`;
                  `s0:armstate`] S2N_HCD_ELP64) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ecv:num->int64) k =
    read (memory :> bytes64 (word_add ecurves (word (8 * k)))) s0`
   (LABEL_TAC "ECVK") THENL
   [MP_TAC(AP_THM (SYM (ASSUME
      `(\i. read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s0) =
       (ecv:num->int64)`)) `k:num`) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(eids:num->int16) k = read (memory :> bytes16 (ecv k)) s0`
   (LABEL_TAC "EIDK") THENL
   [MP_TAC(AP_THM (SYM (ASSUME
      `(\i. read (memory :> bytes16 (ecv i)) s0) = (eids:num->int16)`))
      `k:num`) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `ms:(byte list)list` S2N_HCD_CHS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:byte list` ASSUME_TAC)) THENL
   [(* the case of no ClientHello: the curve slots are zero *)
    MP_TAC(SPECL [`conn:int64`; `ms:(byte list)list`; `s0:armstate`]
                 S2N_HCD_FRESH_NIL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(MP th (ASSUME
      `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = []`))) THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    SUBGOAL_THEN `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL
     [UNDISCH_TAC `k < 4` THEN ARITH_TAC;
      DISCH_THEN(REPEAT_TCL STRIP_THM_THEN SUBST_ALL_TAC) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* the case of one ClientHello: its curves are among the new groups *)
    SUBGOAL_THEN `~(ms:(byte list)list = [])` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) [] = [c]` THEN
      REWRITE_TAC[FILTER] THEN DISCH_THEN(MP_TAC o SYM) THEN
      REWRITE_TAC[NOT_CONS_NIL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s2n_pol_curve_list conn s0 = s2n_pol_arr ecurves (val (nc:byte)) s0`
     (LABEL_TAC "CL") THENL
     [MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `config:int64`;
                    `override:int64`; `cpolicy:int64`; `eccp:int64`;
                    `nc:byte`; `ecurves:int64`] S2N_HCD_CURVE_LIST) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `ms:(byte list)list`; `s0:armstate`; `c:byte list`]
                 S2N_HCD_INT_CH_FIRST) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `hello:tls_client_hello`
      (X_CHOOSE_THEN `hrest1:byte list` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `s2n_pch_retry_ok_gcc13_O2 test (s2n_pch_hview hello)
        (s2n_pch_hview (ClientHello hv hr hsid hcs hcm hes))`
     (LABEL_TAC "RET") THENL
     [MP_TAC(ISPEC `s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
                      (read memory s0)` S2N_HCD_TUP6) THEN
      DISCH_THEN(MP_TAC o SPECL [`lv0:byte`; `r0:byte list`;
        `sid0:int32#byte list`; `cs0:int32#byte list`;
        `cm0:int32#byte list`; `e0:num->(int32#byte list)#int16`]) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      ALL_TAC] THEN
      DISCH_THEN(fun th ->
        SUBST1_TAC(SYM(TRANS th (ASSUME
          `s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
             (read memory s0) = s2n_pch_hview hello`)))) THEN
      REWRITE_TAC[S2N_HCD_HVIEW_EQ] THEN
      FIRST_ASSUM(fun th -> if S2N_HCD_IS_RETRY_IMP th
                  then ACCEPT_TAC(MP th (ASSUME `~(ms:(byte list)list = [])`))
                  else NO_TAC);
      ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `ms:(byte list)list`; `s0:armstate`;
                  `c:byte list`] S2N_HCD_FRESH_CONS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
      (CONJUNCTS_THEN2 (LABEL_TAC "A1")
        (CONJUNCTS_THEN2 (LABEL_TAC "A2") (LABEL_TAC "A3")))) THEN
    DISJ2_TAC THEN
    SUBGOAL_THEN `k < val (nc:byte)` (LABEL_TAC "F1") THENL
     [USE_THEN "A1" (fun a1 -> USE_THEN "CL" (fun cl ->
        MP_TAC(PURE_REWRITE_RULE[cl; S2N_HCD_POL_ARR_LENGTH] a1) THEN
        DISCH_THEN ACCEPT_TAC));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64 (word_add conn (word (616 + 8 * k)))) s0 =
      (ecv:num->int64) k` (LABEL_TAC "SLOT") THENL
     [USE_THEN "A2" (fun a2 -> USE_THEN "CL" (fun cl ->
       USE_THEN "F1" (fun f1 -> USE_THEN "ECVK" (fun ek ->
        REWRITE_TAC[a2; cl; MP (SPECL [`val (nc:byte)`; `ecurves:int64`;
                                        `s0:armstate`; `k:num`]
                                 S2N_HCD_POL_ARR_EL) f1] THEN
        ACCEPT_TAC(SYM ek)))));
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "F1" ACCEPT_TAC;
      USE_THEN "SLOT" ACCEPT_TAC;
      MP_TAC(SPECL [`c:byte list`; `hello:tls_client_hello`;
                    `hrest1:byte list`; `ClientHello hv hr hsid hcs hcm hes`;
                    `(eids:num->int16) k`; `test:bool`]
                   S2N_HCD_OLDC_CORE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "A3" (fun a3 -> USE_THEN "SLOT" (fun s ->
            USE_THEN "EIDK" (fun e ->
              ACCEPT_TAC(PURE_REWRITE_RULE[s; SYM e] a3))));
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "RET" ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `gs:int16 list` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`;
        `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
        `hes:tls_exts option`; `hrest:byte list`; `gs:int16 list`;
        `ig:int16`] S2N_HCD_HELLO_GROUPS) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* a retry: the messages are not empty, so one ClientHello has been received *)
let S2N_HCD_CHS_NE = prove
 (`!ms. S2N_HCP_MS_SHAPE ms /\ ~(ms = [])
        ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [])`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (DISJ_CASES_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `hh:byte list`
          STRIP_ASSUME_TAC)))
    ASSUME_TAC) THENL
   [ASM_MESON_TAC[];
    SUBGOAL_THEN `HD (hh:byte list) = tls_msg_server_hello` ASSUME_TAC THENL
     [UNDISCH_TAC `tls_hello_retry_request hh` THEN
      REWRITE_TAC[tls_hello_retry_request] THEN
      DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[tls_handshake; HD];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(tls_msg_server_hello = tls_msg_client_hello)`
      ASSUME_TAC THENL
     [REWRITE_TAC[tls_msg_server_hello; tls_msg_client_hello] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FILTER; NOT_CONS_NIL]]);;

(* with a message in the trace (the handler is in the retry) the state of    *)
(* the connection is that of a HelloRetryRequest sent: version 1.3 and the   *)
(* flag of the handshake type                                                *)
let S2N_HCD_HRR_TRUTH = prove
 (`!(conn:int64) (tr:tls_ev list) (s0:armstate).
     s2n_srv_fields_in conn tr s0 /\ S2N_HCP_TR_SHAPE tr /\
     s2n_int_fresh conn (tls_ev_msgs tr) s0 /\
     S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\ ~(tls_ev_msgs tr = [])
     ==> s2n_pch_hrr_gcc13_O2
           (read (memory :> bytes8 (word_add conn
              (word s2n_connection__actual_protocol_version))) s0)
           (read (memory :> bytes32 (word_add conn
              (word s2n_connection__mode))) s0)
           (read (memory :> bytes8 (word_add conn
              (word s2n_connection__client_protocol_version))) s0)
           (read (memory :> bytes8 (word_add conn
              (word s2n_connection__server_protocol_version))) s0)
           (read (memory :> bytes32 (word_add conn
              (word s2n_connection__handshake__handshake_type))) s0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `tr:tls_ev list`; `s0:armstate`]
               S2N_HCC_RETRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `tls_ev_msgs tr` S2N_HCD_CHS_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__actual_protocol_version))) s0 = word 34`
   ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_int_fresh conn (tls_ev_msgs tr) s0` THEN
    REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN(fun th -> MP_TAC(el 5 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_pch_hrr_gcc13_O2;
              s2n_connection_protocol_version_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[]);;

(* the same with the ghost variables of the pool *)
let S2N_HCD_HRR_TRUTH2 = prove
 (`!(conn:int64) (tr:tls_ev list) (s0:armstate) (actual0:byte) (mode:int32)
    (cv0:byte) (sv0:byte) (htype0:int32).
     s2n_srv_fields_in conn tr s0 /\ S2N_HCP_TR_SHAPE tr /\
     s2n_int_fresh conn (tls_ev_msgs tr) s0 /\
     S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
     read (memory :> bytes8 (word_add conn
        (word s2n_connection__actual_protocol_version))) s0 = actual0 /\
     read (memory :> bytes32 (word_add conn
        (word s2n_connection__mode))) s0 = mode /\
     read (memory :> bytes8 (word_add conn
        (word s2n_connection__client_protocol_version))) s0 = cv0 /\
     read (memory :> bytes8 (word_add conn
        (word s2n_connection__server_protocol_version))) s0 = sv0 /\
     read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__handshake_type))) s0 = htype0
     ==> (~(tls_ev_msgs tr = [])
          ==> s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `tr:tls_ev list`; `s0:armstate`]
               S2N_HCD_HRR_TRUTH) THEN
  ASM_REWRITE_TAC[]);;

(* the facts about the static table of the types of the extensions: the
   derivation of S2N_KT_STATIC from the facts of the library (copies of the
   helpers of the K/T instance) *)


(* tactics for joining equations about the same read (tests) *)

let hcd_kt_is_read_eq th =
  let c = concl th in
  is_eq c &&
  (try (match lhand c with
          Comb(Comb(Const("read",_),_),_) -> true | _ -> false)
   with Failure _ -> false);;

(* for assumptions L = R1 and L = R2 (L a read of the state) add R1 = R2     *)

let HCD_KT_JOIN_TAC : tactic = fun (asl,w) ->
  let eqs = filter hcd_kt_is_read_eq (map snd asl) in
  let rec groups l acc =
    match l with
      [] -> acc
    | th::rest ->
        let lhs0 = lhand(concl th) in
        let same,others = partition (fun t -> lhand(concl t) = lhs0) rest in
        groups others ((th::same)::acc) in
  let gs = filter (fun g -> length g >= 2) (groups eqs []) in
  let news = flat(map (fun g ->
      let th0 = hd g in
      map (fun th ->
        let r1 = rand(concl th0) and r2 = rand(concl th) in
        if r1 = r2 then TRUTH else TRANS (SYM th0) th) (tl g)) gs) in
  let news = filter (fun th -> concl th <> `T`) news in
  MAP_EVERY ASSUME_TAC news (asl,w);;

(* replace each conjunctive assumption by its conjuncts (keep the original) *)

let HCD_KT_SPLIT_ASMS_TAC : tactic = fun (asl,w) ->
  let cs = flat(map (fun (_,th) -> if is_conj(concl th) then CONJUNCTS th else
    [])
                    asl) in
  MAP_EVERY ASSUME_TAC cs (asl,w);;


let S2N_HCD_STATIC_DERIVE = prove
 (`!pc s n arr (tys:num->int64) (iana:num->int16) (resp:num->byte)
    (minv:num->int16).
     S2N_KT_STATIC_CH pc s /\ S2N_KT_LIST_RELOC pc s /\
     read (memory :> bytes64(word(pc + data_extension_lists))) s = arr /\
     read (memory :> bytes8(word(pc + 1048896))) s = word n /\ n < 256 /\
     (!j. j < n
          ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
              tys j /\
              read (memory :> bytes16(tys j)) s = iana j /\
              read (memory :> bytes8(word_add (tys j) (word 2))) s =
              resp j /\
              read (memory :> bytes16(word_add (tys j) (word 4))) s =
              minv j)
     ==> S2N_KT_STATIC n iana resp minv`,
  REPEAT GEN_TAC THEN
    REWRITE_TAC[S2N_KT_STATIC_CH; S2N_KT_LIST_RELOC] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `n = 20` ASSUME_TAC THENL
     [SUBGOAL_THEN `(word n:byte) = word 20` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(arr:int64) = word(pc + 1028416)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 20`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `(arr:int64) = word(pc + 1028416)`)) THEN
    REWRITE_TAC[S2N_KT_STATIC] THEN
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV EXPAND_CASES_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_KT_EXTT; ALL; GSYM WORD_ADD; GSYM
      ADD_ASSOC]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(GEN_BETA_CONV))) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV EL_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    HCD_KT_SPLIT_ASMS_TAC THEN HCD_KT_JOIN_TAC THEN HCD_KT_JOIN_TAC THEN
    ASSUM_LIST(fun ths ->
      let tyseqs = filter (fun th -> is_eq(concl th) &&
        (try rator(rhs(concl th)) = `tys:num->int64` &&
             fst(dest_const(rator(lhs(concl th)))) = "word"
         with Failure _ -> false)) ths in
      RULE_ASSUM_TAC(REWRITE_RULE(map SYM tyseqs))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    HCD_KT_JOIN_TAC THEN
    ASSUM_LIST(fun ths ->
      let isv t = (try mem (fst(dest_var(rator t))) ["iana";"resp";"minv"]
                   with Failure _ -> false) in
      let isw t = (try fst(dest_const(rator t)) = "word" with Failure _ ->
        false) in
      let keep = mapfilter (fun th ->
        if not(is_eq(concl th)) then failwith "no"
        else if isv(lhs(concl th)) && isw(rhs(concl th)) then th
        else if isv(rhs(concl th)) && isw(lhs(concl th)) then SYM th
        else failwith "no") ths in
      POP_ASSUM_LIST(K ALL_TAC) THEN MAP_EVERY ASSUME_TAC keep) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    REWRITE_TAC[S2N_KT_IANA; S2N_KT_RESP; S2N_KT_MINV] THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
    REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[]);;

(* the same with the count as the value of the byte (the form of the ghost
   equation of the entry) *)
let S2N_HCD_STATIC_DERIVE2 = prove
 (`!pc s n arr (tys:num->int64) (iana:num->int16) (resp:num->byte)
    (minv:num->int16).
     S2N_KT_STATIC_CH pc s /\ S2N_KT_LIST_RELOC pc s /\
     read (memory :> bytes64(word(pc + data_extension_lists))) s = arr /\
     n = val(read (memory :> bytes8(word(pc + 1048896))) s) /\
     (!j. j < n
          ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
              tys j /\
              read (memory :> bytes16(tys j)) s = iana j /\
              read (memory :> bytes8(word_add (tys j) (word 2))) s =
              resp j /\
              read (memory :> bytes16(word_add (tys j) (word 4))) s =
              minv j)
     ==> S2N_KT_STATIC n iana resp minv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_HCD_STATIC_DERIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        concl th = `n = val(read (memory :> bytes8(word(pc + 1048896))) s)`))
      THEN REWRITE_TAC[WORD_VAL];
      MP_TAC(ISPEC `read (memory :> bytes8(word(pc + 1048896))) s` VAL_BOUND)
      THEN REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        concl th = `n = val(read (memory :> bytes8(word(pc + 1048896))) s)`))
      THEN REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* the IANA value of the supported groups in the static table *)
let S2N_HCD_IANA1 = prove
 (`!n (iana:num->int16) resp minv.
     S2N_KT_STATIC n iana resp minv ==> iana 1 = tls_ext_supported_groups`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_STATIC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_IANA; tls_ext_supported_groups] THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the TLS 1.3 test of the policy in the ghosts of the entry (the cases of
   the version of the connection after the parse) *)
(* the TLS 1.3 test of the policy only reads mrv below the count *)
let S2N_HCD_SPS_EXT = prove
 (`!pol n (p:num->int64) (f:num->byte) cp (cnt:int16) (mrv:num->byte)
    (mrv':num->byte).
     (!j. j < val cnt ==> mrv j = mrv' j)
     ==> s2n_sps_supports_tls13_gcc13_O2 pol n p f cp cnt mrv =
         s2n_sps_supports_tls13_gcc13_O2 pol n p f cp cnt mrv'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sps_supports_tls13_gcc13_O2] THEN
  SUBGOAL_THEN
   `(?j. j < val(cnt:int16) /\ 33 < val((mrv:num->byte) j)) <=>
    (?j. j < val(cnt:int16) /\ 33 < val((mrv':num->byte) j))`
   SUBST1_TAC THENL
   [EQ_TAC THEN STRIP_TAC THEN EXISTS_TAC `j:num` THEN ASM_MESON_TAC[];
    REFL_TAC]);;

(* the policy supports TLS 1.3, in the ghosts of the entry *)
let S2N_HCD_TLS13_GHOST = prove
 (`!pc conn s (config:int64) (override:int64) (cpolicy:int64) (cp:int64)
    (ncs:int16) (suites:int64) (ptab:num->int64) (ftab:num->byte)
    (cs:num->int64) (mrv:num->byte).
     s2n_pol_tls13 pc conn s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__config))) s = config /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__security_policy_override))) s = override /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__security_policy))) s = cpolicy /\
     read (memory :> bytes64 (word_add
       (if override = word 0 then cpolicy else override)
       (word s2n_security_policy__cipher_preferences))) s = cp /\
     read (memory :> bytes16 cp) s = ncs /\
     read (memory :> bytes64 (word_add cp
       (word s2n_cipher_preferences__suites))) s = suites /\
     (\i. read (memory :> bytes64(word(pc + data_security_policy_selection +
              24 * i + 8))) s) = ptab /\
     (\i. read (memory :> bytes8(word(pc + data_security_policy_selection +
              24 * i + 16))) s) = ftab /\
     (\j. read (memory :> bytes64 (word_add suites (word (8 * j)))) s) = cs /\
     (\j. read (memory :> bytes8 (word_add (cs j)
            (word s2n_cipher_suite__minimum_required_tls_version))) s) = mrv
     ==> s2n_sps_supports_tls13_gcc13_O2
           (if override = word 0 then cpolicy else override) 216
           ptab ftab cp ncs mrv`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_pol_tls13] THEN
  DISCH_THEN(MAP_EVERY (LABEL_TAC "H") o CONJUNCTS) THEN
  SUBGOAL_THEN
   `s2n_policy_of (conn:int64) (s:armstate) =
    (if (override:int64) = word 0 then (cpolicy:int64) else override)`
   (LABEL_TAC "PO") THENL
   [REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_cp (conn:int64) (s:armstate) = (cp:int64)`
   (LABEL_TAC "PC") THENL
   [REWRITE_TAC[s2n_pol_cp] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_pol_suite_list (conn:int64) (s:armstate) =
    s2n_pol_arr (suites:int64) (val (ncs:int16)) s`
   (LABEL_TAC "SL") THENL
   [REWRITE_TAC[s2n_pol_suite_list; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < val (ncs:int16)
        ==> (mrv:num->byte) j =
            read (memory :> bytes8 (word_add
              (EL j (s2n_pol_suite_list (conn:int64) (s:armstate)))
              (word s2n_cipher_suite__minimum_required_tls_version))) s`
   (LABEL_TAC "MJ") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "SL" (fun sl ->
      MP_TAC(SPECL [`val (ncs:int16)`; `suites:int64`; `s:armstate`;
                    `j:num`] S2N_HCD_POL_ARR_EL) THEN
      ASM_REWRITE_TAC[sl] THEN DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if rand(concl th) = `mrv:num->byte`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if rand(concl th) = `cs:num->int64`
      then ASSUME_TAC th else NO_TAC) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    FIRST_X_ASSUM(fun th ->
      if rand(concl th) = `cs:num->int64`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(if override = word 0 then cpolicy else override):int64`;
                `216`; `ptab:num->int64`; `ftab:num->byte`; `cp:int64`;
                `ncs:int16`; `mrv:num->byte`;
                `\j. read (memory :> bytes8 (word_add
                   (EL j (s2n_pol_suite_list conn s))
                   (word s2n_cipher_suite__minimum_required_tls_version))) s`]
               S2N_HCD_SPS_EXT) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    USE_THEN "MJ" (fun mj ->
      ACCEPT_TAC(MP (SPEC `j:num` mj) (ASSUME `j < val(ncs:int16)`)));
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "H" (fun _ -> ALL_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hcd_head_is "s2n_sps_supports_tls13_gcc13_O2" th
                          then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* the bytes of the application protocol of the final connection are those
   of the connection after the callbacks: the splices of the chain write
   elsewhere *)
let S2N_HCD_CN_AP = prove
 (`!c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1.
     S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1
     ==> s2n_elp_bytes_gcc13_O2 cn 2384 256 =
         s2n_elp_bytes_gcc13_O2 ccp 2384 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCPA_CHAIN] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[GSYM S2N_HCD_ELP_EQ] THEN
  FIRST_X_ASSUM(fun th -> if (try lhand(concl th) = `c2:num` with _ -> false)
    then SUBST_ALL_TAC th else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM S2N_HCD_ELP_EQ;
                              GSYM S2N_HCD_SPLICE_EQ]) THEN
  MP_TAC(SPECL [`cn:num`; `1858`; `2422`; `526`; `256`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`S2N_HCK_SPLICE (S2N_HCK_ELP ccp 912 3368) 0 3368
       [1116,4,(e1:num); 1148,4,(f1:num); 3208,4,(g1:num)]`;
    `946`; `2422`; `526`; `256`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`[1116,4,(e1:num); 1148,4,(f1:num); 3208,4,(g1:num)]`;
    `S2N_HCK_ELP ccp 912 3368`; `3368`; `1472`; `256`]
   S2N_HCK_SPLICE_OUT0) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ccp:num`; `912`; `3368`; `1472`; `256`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun f4 -> DISCH_THEN(fun f3 -> DISCH_THEN(fun f2 ->
    DISCH_THEN(fun f1 ->
      FIRST_ASSUM(fun h2 ->
        if (try lhs(concl h2) = `S2N_HCK_ELP cn 1858 2422` with _ -> false)
        then REWRITE_TAC[GSYM f1; h2; f2; f3; f4]
        else NO_TAC))))));;

(* the application protocol is NUL terminated after the chain too (the NUL
   is in the connection after the callbacks) *)
let S2N_HCD_AP_NUL = prove
 (`!c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1.
     S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
     (?q. q < 256 /\
          (s2n_elp_bytes_gcc13_O2 ccp 2384 256 DIV 2 EXP (8 * q)) MOD 256 = 0)
     ==> ?i. i < 256 /\
             (s2n_elp_bytes_gcc13_O2 cn 2384 256 DIV 2 EXP (8 * i)) MOD 256 =
             0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c0e:num`; `c0:num`; `cci:num`; `ccx:num`; `ccp:num`;
                `cn:num`; `c1:num`; `c2:num`; `v:num`; `u:num`; `a1:num`;
                `b1:num`; `d1:num`; `e1:num`; `f1:num`; `g1:num`]
               S2N_HCD_CN_AP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* the curve slots of the connection after the two stores of the chain are *)
(* those of the entry (the stores are at 162 and 600, the parse keeps them) *)
let S2N_HCD_SLOTS_CCX = prove
 (`!c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 k.
     S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\ k < 4
     ==> S2N_KT_SLOTS ccx k = S2N_KT_SLOTS c0e k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCPA_CHAIN; S2N_KT_SLOTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MAP_EVERY ASSUME_TAC o CONJUNCTS) ASSUME_TAC)
    THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM S2N_HCD_ELP_EQ] THEN
  SUBGOAL_THEN `S2N_HCK_ELP ccx (616 + 8 * k) 8 =
                S2N_HCK_ELP cci (616 + 8 * k) 8` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if (try lhand(concl th) = `ccx:num` with _ ->
                                false)
                    then SUBST1_TAC(REWRITE_RULE[GSYM S2N_HCD_SPLICE_EQ] th)
                    else NO_TAC) THEN
    MATCH_MP_TAC S2N_HCK_SPLICE_OUT0 THEN
    REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
    UNDISCH_TAC `k < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_HCK_ELP cci (616 + 8 * k) 8 =
                S2N_HCK_ELP c0 (616 + 8 * k) 8` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_disj(concl th) then
      DISJ_CASES_THEN MP_TAC th else NO_TAC) THENL
     [DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      DISCH_THEN(fun th -> SUBST1_TAC(REWRITE_RULE[GSYM S2N_HCD_SPLICE_EQ] th))
        THEN
      MATCH_MP_TAC S2N_HCK_SPLICE_OUT0 THEN
      REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
      UNDISCH_TAC `k < 4` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_HCK_ELP c0 (616 + 8 * k) 8 =
                S2N_HCK_ELP c0e (616 + 8 * k) 8` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCK_EQ_SUB THEN
    MAP_EVERY EXISTS_TAC [`162`; `1734`] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> if hcd_head_is "ALL" th then
        MP_TAC th else NO_TAC) THEN
      REWRITE_TAC[S2N_CHV2_PARSE_KEEP; ALL] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[GSYM S2N_HCD_ELP_EQ] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `k < 4` THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* the old curves in the form of the lemma of the group *)
let S2N_HCD_GROUP_OLDC = prove
 (`!c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 nc (ecv:num->int64)
    (eids:num->int16) (gs:int16 list).
     S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
     S2N_KT_CURS nc ecv eids gs c0e
     ==> !j. j < 4
             ==> S2N_KT_SLOTS ccx j = word 0 \/
                 (j < nc /\ S2N_KT_SLOTS ccx j = ecv j /\ MEM (eids j) gs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c0e:num`; `c0:num`; `cci:num`; `ccx:num`; `ccp:num`;
                `cn:num`; `c1:num`; `c2:num`; `v:num`; `u:num`; `a1:num`;
                `b1:num`; `d1:num`; `e1:num`; `f1:num`; `g1:num`; `j:num`]
               S2N_HCD_SLOTS_CCX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `S2N_KT_CURS nc ecv eids (gs:int16 list) c0e` THEN
  REWRITE_TAC[S2N_KT_CURS; S2N_KT_SLOTS] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_NOT_NONE = prove
 (`!(x:A option). ~(x = NONE) ==> ?l. x = SOME l`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:A option` (cases "option")) THEN
  REWRITE_TAC[option_DISTINCT] THEN MESON_TAC[]);;

(* the suites of the hello: the count that the parse stores is the number of
   the suites of the decoded hello (the list is at most 32767 long) *)
let S2N_HCD_SUITES = prove
 (`!l hv hr hsid hcs hcm hes hrest.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\ ~(hes = NONE)
     ==> LENGTH (tls_ch_suites
           (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))) =
         val (word_subword
           (if s2n_get_client_hello_gcc13_O2 l = NONE then word 0
            else word (2 * LENGTH (tls_ch_suites (S2N_HSL_CH_HELLO l))):int32)
           (1,16):int16) /\
         (!i. i < val (word_subword
                (if s2n_get_client_hello_gcc13_O2 l = NONE then word 0
                 else word (2 * LENGTH (tls_ch_suites (S2N_HSL_CH_HELLO l))):
                      int32) (1,16):int16)
              ==> (\k. EL k (tls_ch_suites (S2N_HSL_CH_HELLO l))) i =
                  EL i (tls_ch_suites
                    (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `hes:tls_exts option` S2N_HCD_NOT_NONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `es:tls_exts` SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`; `hsid:byte list`;
                `hcs:int16 list`; `hcm:byte list`; `es:tls_exts`;
                `hrest:byte list`] S2N_CHB_HELLO_BYTES_SOME) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tls_bounded; S2N_CHB_LENGTH_LIST_U16] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `ClientHello hv hr hsid hcs hcm (SOME es)`;
                `hrest:byte list`] S2N_HSL_CH_HELLO_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; COND_CLAUSES; S2N_CHB_REPAIR_ACCESSORS;
                  tls_ch_suites] THEN
  SUBGOAL_THEN
   `val (word_subword (word (2 * LENGTH (hcs:int16 list)):int32) (1,16):int16)
    = LENGTH hcs` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; DIMINDEX_16] THEN
    SUBGOAL_THEN `2 * LENGTH (hcs:int16 list) <= 65534` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `2 * LENGTH (hcs:int16 list) <= 2 EXP 16 - 2`)) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `(2 * LENGTH (hcs:int16 list)) MOD 4294967296 =
                  2 * LENGTH hcs` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `2 * LENGTH (hcs:int16 list) <= 65534` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(2 * LENGTH (hcs:int16 list)) DIV 2 = LENGTH hcs`
      SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `2 * LENGTH (hcs:int16 list) <= 65534` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* a slot of the connection that the chain keeps (the piece of the gaps that *)
(* contains it) is read the same at the exit *)
let S2N_HCD_RD64 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes64; asword; through; read]);;

let S2N_HCD_RD32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes32; asword; through; read]);;

let S2N_HCD_RD16 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes16; asword; through; read]);;

let S2N_HCD_RD8 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes8; asword; through; read]);;

let S2N_HCD_KEPT64 = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate) (k:num).
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k 8
     ==> read (memory :> bytes64 (word_add conn (word k))) s1 =
         read (memory :> bytes64 (word_add conn (word k))) s0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCD_RD64] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_HCT_CONN_KEPT THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_KEPT32 = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate) (k:num).
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k 4
     ==> read (memory :> bytes32 (word_add conn (word k))) s1 =
         read (memory :> bytes32 (word_add conn (word k))) s0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCD_RD32] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_HCT_CONN_KEPT THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_KEPT16 = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate) (k:num).
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k 2
     ==> read (memory :> bytes16 (word_add conn (word k))) s1 =
         read (memory :> bytes16 (word_add conn (word k))) s0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCD_RD16] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_HCT_CONN_KEPT THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_KEPT8 = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate) (k:num).
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k 1
     ==> read (memory :> bytes8 (word_add conn (word k))) s1 =
         read (memory :> bytes8 (word_add conn (word k))) s0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCD_RD8] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_HCT_CONN_KEPT THEN ASM_REWRITE_TAC[]);;

(* two different live blocks have different starts (the live blocks of the   *)
(* model are pairwise apart, and the starts are the same only for an empty   *)
(* block)                                                                    *)
let S2N_HCD_PAIRWISE_MEM = prove
 (`!(l:(int64#num)list) x y.
     PAIRWISE nonoverlapping l /\ MEM x l /\ MEM y l /\ ~(x = y)
     ==> nonoverlapping x y`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(x:int64#num = y)`))
    THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[S2N_HCD_NOV_SYM];
    ASM_MESON_TAC[S2N_HCD_NOV_SYM];
    ASM_MESON_TAC[S2N_HCD_NOV_SYM]]);;

let S2N_HCD_LIVE_NE = prove
 (`!(l:(int64#num)list) (a:int64) m (b:int64) n.
     PAIRWISE nonoverlapping l /\ MEM (a,m) l /\ MEM (b,n) l /\
     ~(m = n) /\ ~(m = 0) /\ ~(n = 0)
     ==> ~(a = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:(int64#num)list`; `(a:int64,m:num)`; `(b:int64,n:num)`]
               S2N_HCD_PAIRWISE_MEM) THEN
  ASM_REWRITE_TAC[PAIR_EQ; S2N_HCD_NOV_SAME]);;

(* the contents of the blocks of a sublist *)
let S2N_HCD_ALL_FILTER = prove
 (`!(P:A->bool) (Q:A->bool) l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* the blocks of the carved model but the stored hello, as a filter of the   *)
(* live blocks of the entry model                                            *)
let S2N_HCD_FILTER3 = prove
 (`!(P:A->bool) Q R l.
     FILTER P (FILTER Q (FILTER R l)) = FILTER (\b. P b /\ Q b /\ R b) l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `(R:A->bool) h` THEN ASM_CASES_TAC `(Q:A->bool) h` THEN
  ASM_CASES_TAC `(P:A->bool) h` THEN ASM_REWRITE_TAC[FILTER]);;

let S2N_HCD_FILTER_CARVE = prove
 (`!(live:H->(int64#num)list) (conn:int64) (config:int64) (cdata:int64) h.
     FILTER (\b. ~(FST b = cdata))
       (s2n_hsee_carves_live live [conn,4280; config,552] h) =
     FILTER (\b. ~(FST b = cdata) /\ ~(FST b = conn) /\ ~(FST b = config))
       (live h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsee_carves_live; alloc_ib_live] THEN
  SUBGOAL_THEN `!c. (\(q:int64,n:num). ~(q = c)) =
                    (\b:int64#num. ~(FST b = c))`
   (fun th -> REWRITE_TAC[th; FST]) THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; FST]; ALL_TAC] THEN
  REWRITE_TAC[S2N_HCD_FILTER3]);;

(* the messages of a trace with a message appended are not empty *)
let S2N_HCD_MSGS_APPEND_NE = prove
 (`!(tr:tls_ev list) b m. ~(tls_ev_msgs (APPEND tr [EvMsg b m]) = [])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_msgs; NOT_CONS_NIL] THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `m:byte list`] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[APPEND; tls_ev_msgs; NOT_CONS_NIL] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts for the lemma of the group (S2N_HCC_GROUP) at the exit state: the   *)
(* curve list has at most four entries, the policy is not NULL, the first    *)
(* piece of the connection at the exit, and the congruence of the key share  *)
(* selection in the slots (the closure of the callbacks gives the slots as   *)
(* the function S2N_KT_SLOTS of the bytes, the lemma has them as the slot    *)
(* function of the groups).                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_ECC_LE4 = prove
 (`!(conn:int64) (s:armstate) (config:int64) (override:int64)
    (cpolicy:int64) (pol:int64) (eccp:int64) (ecnt:byte).
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
    ~(eccp = word 0) /\
    read (memory :> bytes8 eccp) s = ecnt /\
    s2n_pol_ecc_le4 conn s
    ==> val ecnt <= 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "pol"
    then SUBST_ALL_TAC th else failwith "no") THEN
  UNDISCH_TAC `s2n_pol_ecc_le4 conn s` THEN
  REWRITE_TAC[s2n_pol_ecc_le4; s2n_pol_ep; s2n_policy_of; LET_DEF;
              LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCD_STATIC_POL = prove
 (`!(pc:num) (conn:int64) (s:armstate).
    s2n_pol_static pc conn s ==> ~(s2n_policy_of conn s = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_pol_static; s2n_pol_regions; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ALL_APPEND] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ALL] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let S2N_HCD_POL_NN = prove
 (`!(pc:num) (conn:int64) (s:armstate) (config:int64) (override:int64)
    (cpolicy:int64).
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    s2n_pol_static pc conn s
    ==> ~(override = word 0 /\ cpolicy = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`] S2N_HCD_STATIC_POL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_HCD_ES_FIRST = prove
 (`!(conn:int64) (cn:num) (s:armstate).
    S2N_CHV2_ES_PIECES conn cn s
    ==> read (memory :> bytes(word_add conn (word 4),900)) s =
        s2n_elp_bytes_gcc13_O2 cn 4 900`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CHV2_ES_PIECES; S2N_CHV2_ES_KEEP; ALL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add conn (word 4),900)) s =
     (read (memory :> bytes(conn,1920)) s DIV 2 EXP (8 * 4)) MOD
     2 EXP (8 * 900)` SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
    REWRITE_TAC[ARITH_RULE `1920 - 4 = 1916`;
                ARITH_RULE `MIN 1916 900 = 900`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM S2N_HCK_ELP; GSYM S2N_HCD_ELP_EQ] THEN
  MP_TAC(SPECL [`cn:num`; `0`; `1920`; `4`; `900`] S2N_HCK_ELP_ELP) THEN
  REWRITE_TAC[ARITH_RULE `0 + 4 = 4`; ARITH_RULE `4 + 900 <= 1920`]);;

(* the selection of the curve of the key shares depends on the first nc      *)
(* slots only (a copy of the congruence lemmas of the callbacks)            *)

let S2N_HCD_FIRST_CONG = prove
 (`!n (P:num->bool) (Q:num->bool).
     (!i. i < n ==> (P i <=> Q i))
     ==> s2n_key_share_first_gcc13_O2 n P = s2n_key_share_first_gcc13_O2 n Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_key_share_first_gcc13_O2] THEN
  SUBGOAL_THEN `!i. i < n /\ (P:num->bool) i <=> i < n /\ (Q:num->bool) i`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_HCD_KSC_STEP_CONG = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (f:num->int64)
    (g:num->int64) (cc:int64) (g0:int16) (k:byte list) (b:bool).
     (!j. j < nc ==> f j = g j)
     ==> s2n_key_share_curve_step_gcc13_O2 nc cp cid csz f cc (g0,k,b) =
         s2n_key_share_curve_step_gcc13_O2 nc cp cid csz g cc (g0,k,b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `s2n_key_share_first_gcc13_O2 nc
      (\j. (cp:num->int64) j = (cc:int64) \/
           ~((f:num->int64) j = word 0) /\ (cid:num->int16) j = (g0:int16)) =
    s2n_key_share_first_gcc13_O2 nc
      (\j. (cp:num->int64) j = (cc:int64) \/
           ~((g:num->int64) j = word 0) /\ (cid:num->int16) j = (g0:int16))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCD_FIRST_CONG THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_HCD_KSC_CONG = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (f:num->int64)
    (g:num->int64) l cc.
     (!j. j < nc ==> f j = g j)
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz f cc l =
         s2n_key_share_curve_gcc13_O2 nc cp cid csz g cc l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC (`cc:int64`,`cc:int64`) THEN
  SPEC_TAC (`l:(int16#byte list#bool)list`,`l:(int16#byte list#bool)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_key_share_curve_gcc13_O2] THEN
  GEN_TAC THEN
  SUBGOAL_THEN
   `s2n_key_share_curve_step_gcc13_O2 nc cp cid csz (f:num->int64) cc
      (h:int16#byte list#bool) =
    s2n_key_share_curve_step_gcc13_O2 nc cp cid csz (g:num->int64) cc h`
  ASSUME_TAC THENL
   [SPEC_TAC (`h:int16#byte list#bool`,`h:int16#byte list#bool`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_HCD_KSC_STEP_CONG THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_HCD_CHOICE_CONG = prove
 (`!nc (f:num->int64) (g:num->int64).
     (!j. j < nc ==> f j = g j)
     ==> s2n_sg_curve_choice_gcc13_O2 nc f = s2n_sg_curve_choice_gcc13_O2 nc
       g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sg_curve_choice_gcc13_O2] THEN
  SUBGOAL_THEN `!j. j < nc /\ ~((f:num->int64) j = word 0) <=>
                    j < nc /\ ~((g:num->int64) j = word 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_CASES_TAC `j:num < nc` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPEC `\j:num. j < nc /\ ~((g:num->int64) j = word 0)` MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[] THEN MESON_TAC[]);;

(* the groups extension of the hello, as the callbacks see it *)

let S2N_HCD_EXTD_EQ = prove
 (`!l hv hr hsid hcs hcm hes hrest (d:byte list) (ig:int16).
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) ig =
       SOME d
     ==> S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l)) ig = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `ClientHello hv hr hsid hcs hcm hes`;
                `hrest:byte list`] S2N_HSL_CH_HELLO_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[S2N_HSL_CH_EXTS] THEN
  UNDISCH_TAC `tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
                          ig = SOME d` THEN
  REWRITE_TAC[tls_ch_repair] THEN
  STRUCT_CASES_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[tls_ch_ext; option_DISTINCT; option_INJ] THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[S2N_CHV2_EXTD; option_DISTINCT] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:byte list` THEN BETA_TAC THEN
  REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_HCD_HELLO_GROUPS2 = prove
 (`!l hv hr hsid hcs hcm hes hrest (gs2:int16 list) (ig:int16).
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     tls_ch_groups (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) =
       SOME gs2 /\
     ig = tls_ext_supported_groups
     ==> (?gs r. s2n_get_supported_groups_gcc13_O2
                  (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l)) ig) =
                 SOME(gs,r)) /\
         ~(tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
                      ig = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_var(lhs(concl th)) &&
                              fst(dest_var(lhs(concl th))) = "ig"
                          then SUBST_ALL_TAC th else failwith "no") THEN
  MP_TAC(SPECL [`tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)`;
                `gs2:int16 list`] S2N_CHB_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`;
                `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                `hes:tls_exts option`; `hrest:byte list`; `d:byte list`;
                `tls_ext_supported_groups`] S2N_HCD_EXTD_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  MAP_EVERY EXISTS_TAC [`gs2:int16 list`; `[]:byte list`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCD_LT_WEAKEN = prove
 (`!n (P:num->bool). n <= 4 /\ (!k. k < 4 ==> P k)
                     ==> (!j. j < n ==> P j)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* the entry choice fixes the suite of the ServerHello of the messages *)
let S2N_HCD_CHOICE_SH = prove
 (`!cfg conn (ms:(byte list)list) (s:armstate).
    s2n_int_choice cfg conn ms s /\ ~(ms = [])
    ==> !sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = s2n_conn_suite conn
      s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) then
    MP_TAC(CONJUNCT1(MP th (ASSUME `~(ms:(byte list)list = [])`)))
    else NO_TAC) THEN
  REWRITE_TAC[GSYM EX_MEM; s2n_rel_choice] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:tls_cert` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     is_exists(snd(dest_imp(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

(* the suite of the ServerHello of the messages, from the entry choice *)
let S2N_HCD_SH_ALL = prove
 (`!cfg conn (ms:(byte list)list) (s:armstate).
    s2n_int_choice cfg conn ms s
    ==> !sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = s2n_conn_suite conn
      s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THENL
   [ASM_REWRITE_TAC[tls_ms_sh; tls_last_dec; option_DISTINCT];
    MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                  `s:armstate`] S2N_HCD_CHOICE_SH) THEN
    ASM_REWRITE_TAC[]]);;

(* the suite chosen for the version TLS 1.3 is the suite of the preferences *)
let S2N_HCD_EFF34 = prove
 (`!(av:byte) (cs:num->int64) (csv:num->num) (j:num).
    val av = 34 ==> s2n_sca_eff_gcc13_O2 av cs csv j = cs j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_sca_eff_gcc13_O2] THEN
  SUBGOAL_THEN `~(av = word 30:byte)` (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `val (word 30:byte) = 34` THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* the bytes of the connection at the entry *)
let S2N_HCD_WADD2 = prove
 (`!(a:int64) p d.
    word_add (word_add a (word p)) (word d) = word_add a (word (p + d))`,
  REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;

let S2N_HCD_ES_SUB = prove
 (`!(conn:int64) (cn:num) (s:armstate) p m d l.
    read (memory :> bytes(word_add conn (word p),m)) s =
      s2n_elp_bytes_gcc13_O2 cn p m /\
    d + l <= m
    ==> read (memory :> bytes(word_add conn (word (p + d)),l)) s =
        s2n_elp_bytes_gcc13_O2 cn (p + d) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add conn (word (p + d)),l)) s =
     (read (memory :> bytes(word_add conn (word p),m)) s DIV 2 EXP (8 * d))
     MOD 2 EXP (8 * l)` SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD;
                S2N_HCD_WADD2] THEN
    SUBGOAL_THEN `MIN (m - d) l = l` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM S2N_HCK_ELP; GSYM S2N_HCD_ELP_EQ] THEN
  MP_TAC(SPECL [`cn:num`; `p:num`; `m:num`; `d:num`; `l:num`]
         S2N_HCK_ELP_ELP) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCD_ENTRY_SUB = prove
 (`!(conn:int64) (c0e:num) (s:armstate) k l.
    read (memory :> bytes(conn,4280)) s = c0e /\ k + l <= 4280
    ==> read (memory :> bytes(word_add conn (word k),l)) s =
        s2n_elp_bytes_gcc13_O2 c0e k l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add conn (word k),l)) s =
     (read (memory :> bytes(conn,4280)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
    SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
    SUBGOAL_THEN `MIN (4280 - k) l = l` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM S2N_HCK_ELP; GSYM S2N_HCD_ELP_EQ]);;

let S2N_HCD_EQ_SUB = prove
 (`!x y p m k l.
    s2n_elp_bytes_gcc13_O2 x p m = s2n_elp_bytes_gcc13_O2 y p m /\
    p <= k /\ k + l <= p + m
    ==> s2n_elp_bytes_gcc13_O2 x k l = s2n_elp_bytes_gcc13_O2 y k l`,
  REWRITE_TAC[GSYM S2N_HCD_ELP_EQ; S2N_HCK_EQ_SUB]);;

(* the bytes of the entry state at 784 and 864 as numbers *)
let S2N_HCD_WORD64_ZERO = prove
 (`!x. x < 2 EXP 64 /\ word x = word 0:int64 ==> x = 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SIMP_TAC[MOD_0; EXP_EQ_0; ARITH_EQ]);;

let S2N_HCD_KEMB_ENTRY = prove
 (`!(conn:int64) (c0e:num) (s:armstate).
    read (memory :> bytes(conn,4280)) s = c0e /\
    read (memory :> bytes (word_add conn (word 784),72)) s = 0 /\
    read (memory :> bytes64 (word_add conn (word 864))) s = word 0
    ==> s2n_elp_bytes_gcc13_O2 c0e 784 72 = 0 /\
        s2n_elp_bytes_gcc13_O2 c0e 864 8 = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `c0e:num`; `s:armstate`; `784`; `72`]
                  S2N_HCD_ENTRY_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`conn:int64`; `4280`; `c0e:num`; `864`; `s:armstate`]
                  S2N_HCD_ELP64) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCD_WORD64_ZERO THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[s2n_elp_bytes_gcc13_O2; ARITH_RULE `8 * 8 = 64`] THEN
    REWRITE_TAC[MOD_LT_EQ_LT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_HCD_HT_PURE = prove
 (`!(e:num) (g:num) (r:int32) (h:int32).
    (e = g \/ e = val (word_or (word g:int32) (word 16))) /\
    word g = r /\ word e = h
    ==> h = r \/ h = word_or r (word 16)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    check (fun th -> is_disj(concl th))) THEN
  ASM_MESON_TAC[WORD_VAL]);;

(* the bytes of ccx that are those of the entry (the parse keeps, the *)
(* callbacks of the extensions write elsewhere)                              *)
let S2N_HCD_CCX_C0E = prove
 (`!c0e c0 cci ccx v u.
    ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                 s2n_elp_bytes_gcc13_O2 c0e k l) S2N_CHV2_PARSE_KEEP /\
    (cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v]) /\
    ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,u]
    ==> ALL (\(k,l). s2n_elp_bytes_gcc13_O2 ccx k l =
                     s2n_elp_bytes_gcc13_O2 c0e k l)
        [(0,128); (164,436); (608,1288); (1900,852); (3592,688)]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM S2N_HCD_ELP_EQ; GSYM S2N_HCD_SPLICE_EQ;
              S2N_CHV2_PARSE_KEEP] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `S2N_HCK_EQ ccx cci [(0,600); (608,3672)]` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCK_EQ_SPLICE THEN
    REWRITE_TAC[S2N_HCK_SORTED; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[S2N_HCK_OUTSIDE; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_HCK_EQ cci c0 [(0,162); (164,4116)]` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o
      check (fun th -> is_disj(concl th))) THENL
     [REWRITE_TAC[S2N_HCK_EQ_REFL];
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HCK_EQ_SPLICE THEN
      REWRITE_TAC[S2N_HCK_SORTED; ALL] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[S2N_HCK_OUTSIDE; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_HCK_EQ c0 c0e [(0,128); (162,1734); (1900,852);
                                   (3592,688)]` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HCK_EQ] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S2N_HCK_EQ ccx c0e
    [(0,128); (164,436); (608,1288); (1900,852); (3592,688)]` MP_TAC THENL
   [MATCH_MP_TAC S2N_HCK_EQ_TRANS THEN EXISTS_TAC `cci:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HCK_EQ_COVER THEN
      EXISTS_TAC `[(0,600); (608,3672)]` THEN
      ASM_REWRITE_TAC[S2N_HCK_COVER; ALL; EX] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC S2N_HCK_EQ_TRANS THEN EXISTS_TAC `c0:num` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_HCK_EQ_COVER THEN
        EXISTS_TAC `[(0,162); (164,4116)]` THEN
        ASM_REWRITE_TAC[S2N_HCK_COVER; ALL; EX] THEN
        CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC S2N_HCK_EQ_COVER THEN
        EXISTS_TAC `[(0,128); (162,1734); (1900,852); (3592,688)]` THEN
        ASM_REWRITE_TAC[S2N_HCK_COVER; ALL; EX] THEN
        CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV]];
    REWRITE_TAC[S2N_HCK_EQ]]);;

(* the messages of a retry have a ServerHello (the HelloRetryRequest) *)
let S2N_HCD_MS_SH_EX = prove
 (`!ms:(byte list)list.
    S2N_HCP_MS_SHAPE ms /\ ~(ms = []) ==> ?sh. tls_ms_sh ms = SOME sh`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THENL
   [UNDISCH_TAC `~(ms:(byte list)list = [])` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(X_CHOOSE_THEN `c:byte list`
      (X_CHOOSE_THEN `h:byte list` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> t = `tls_hello_retry_request`)) (concl th)))
        THEN
    REWRITE_TAC[TLS_HRR_EVAL] THEN
    MP_TAC(ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello h`
           (cases "option")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tls_opt_all] THEN
    REWRITE_TAC[tls_ms_sh; tls_last_dec; tls_orelse] THEN
    ASM_REWRITE_TAC[tls_orelse] THEN MESON_TAC[]]);;

let S2N_HCD_SUITE_EQ = prove
 (`!(ms:(byte list)list) (a:int16) (b:int16).
    (?sh. tls_ms_sh ms = SOME sh) /\
    (!sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = a) /\
    (!sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = b)
    ==> a = b`,
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the derivation of the inputs of the lemmas of the layers at    *)
(* the exit state (windows of the connection, the hello, the exit classes).  *)
(* ------------------------------------------------------------------------- *)

(* a sub-read of a region read as a number *)
let S2N_HCD_WIN_SUB = prove
 (`!(a:int64) (n:num) (s:armstate) (d:num) k l.
    read (memory :> bytes(a,n)) s = d /\ k + l <= n
    ==> read (memory :> bytes(word_add a (word k),l)) s =
        s2n_elp_bytes_gcc13_O2 d k l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add a (word k),l)) s =
     (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
    SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
    SUBGOAL_THEN `MIN (n - k) l = l` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM S2N_HCK_ELP; GSYM S2N_HCD_ELP_EQ]);;

(* the exit class of a message: the hello is not in an exit class *)
let S2N_HCD_NOEXIT = prove
 (`!P cfg (ms:(byte list)list) (m:byte list) (ch:tls_client_hello).
     ~tls_exit_msg P cfg ms m /\ tls_msg_ch m = SOME ch
     ==> ~tls_exit_ch P cfg ms ch`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_exit_msg] THEN MESON_TAC[]);;

(* the match pointers of the server name are NULL or default certificates *)
let S2N_HCD_ALL8 = prove
 (`!P:num->bool. ALL P [0;1;2;3;4;5;6;7] <=> (!k. k < 8 ==> P k)`,
  GEN_TAC THEN REWRITE_TAC[ALL] THEN EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/
                  k = 6 \/ k = 7` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC]);;

let S2N_HCD_SNI_PTR = prove
 (`!(conn:int64) (s:armstate) (win:num) k.
     read (memory :> bytes(word_add conn (word 1440),66)) s = win /\ k < 8
     ==> s2n_sni_ptr conn k s = word (s2n_elp_bytes_gcc13_O2 win (8 * k) 8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sni_ptr] THEN
  MP_TAC(SPECL [`word_add conn (word 1440):int64`; `66`; `win:num`; `8 * k`;
    `s:armstate`] S2N_HCD_ELP64) THEN
  ASM_REWRITE_TAC[S2N_HCD_WADD2] THEN
  SUBGOAL_THEN `8 * k + 8 <= 66` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; DISCH_THEN(ACCEPT_TAC o SYM)]);;

let S2N_HCD_SNI_WIN_STMT =
 `!(conn:int64) (s:armstate) (win:num) (fem:num->int64) (fwm:num->int64)
   (dc:num->int64).
   read (memory :> bytes(word_add conn (word 1440),66)) s = win /\
   (!t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win (8 * t) 8) = fem t) /\
   (!t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win (32 + 8 * t) 8) = fwm t) /\
   ALL (\k. s2n_sni_ptr conn k s = word 0 \/
            s2n_sni_ptr conn k s =
            read (memory :> bytes64
              (word_add (read (memory :> bytes64 (word_add conn (word 8))) s)
                        (word (24 + 8 * k MOD 4)))) s)
       [0;1;2;3;4;5;6;7] /\
   (!t. t < 4 ==> read (memory :> bytes64
          (word_add (read (memory :> bytes64 (word_add conn (word 8))) s)
                    (word (24 + 8 * t)))) s = dc t)
   ==> !t. t < 4 ==> (fem t = word 0 \/ fem t = dc t) /\
                     (fwm t = word 0 \/ fwm t = dc t)`;;
let S2N_HCD_SNI_WIN_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [w; fe; fw; sn; dcf] ->
     X_GEN_TAC `t:num` THEN DISCH_TAC THEN
     SUBGOAL_THEN `s2n_sni_ptr conn t s = fem t` ASSUME_TAC THENL
      [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `win:num`; `t:num`]
                S2N_HCD_SNI_PTR) THEN
       ANTS_TAC THENL [CONJ_TAC THENL [ACCEPT_TAC w; ASM_ARITH_TAC]; ALL_TAC]
         THEN
       DISCH_THEN SUBST1_TAC THEN
       ACCEPT_TAC(MP (SPEC `t:num` fe) (ASSUME `t < 4`)); ALL_TAC] THEN
     SUBGOAL_THEN `s2n_sni_ptr conn (t + 4) s = fwm t` ASSUME_TAC THENL
      [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `win:num`; `t + 4`]
                S2N_HCD_SNI_PTR) THEN
       ANTS_TAC THENL [CONJ_TAC THENL [ACCEPT_TAC w; ASM_ARITH_TAC]; ALL_TAC]
         THEN
       DISCH_THEN SUBST1_TAC THEN
       SUBGOAL_THEN `8 * (t + 4) = 32 + 8 * t` SUBST1_TAC THENL
        [ARITH_TAC; ALL_TAC] THEN
       ACCEPT_TAC(MP (SPEC `t:num` fw) (ASSUME `t < 4`)); ALL_TAC] THEN
     SUBGOAL_THEN `read (memory :> bytes64
          (word_add (read (memory :> bytes64 (word_add conn (word 8))) s)
                    (word (24 + 8 * t)))) s = dc t` ASSUME_TAC THENL
      [ACCEPT_TAC(MP (SPEC `t:num` dcf) (ASSUME `t < 4`)); ALL_TAC] THEN
     MP_TAC(REWRITE_RULE[S2N_HCD_ALL8] sn) THEN
     DISCH_THEN(fun a ->
       MP_TAC(MP (SPEC `t:num` a) (ARITH_RULE `t < 4 ==> t < 8` |> fun x -> MP
         x (ASSUME `t < 4`))) THEN
       MP_TAC(MP (SPEC `t + 4` a) (ARITH_RULE `t < 4 ==> t + 4 < 8` |> fun x ->
         MP x (ASSUME `t < 4`)))) THEN
     SUBGOAL_THEN `t MOD 4 = t` SUBST1_TAC THENL
      [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `(t + 4) MOD 4 = t` SUBST1_TAC THENL
      [ONCE_REWRITE_TAC[ARITH_RULE `t + 4 = 1 * 4 + t`] THEN
       REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
       FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
   | _ -> failwith "S2N_HCD_SNI_WIN: conjuncts");;

let S2N_HCD_SNI_WIN = prove(S2N_HCD_SNI_WIN_STMT, S2N_HCD_SNI_WIN_TAC);;

(* the codes of the extensions groups and key share *)
let S2N_HCD_KT_IANA12 = prove
 (`S2N_KT_IANA 1 = tls_ext_supported_groups /\ S2N_KT_IANA 2 = (word
   51:int16)`,
  REWRITE_TAC[S2N_KT_IANA; tls_ext_supported_groups] THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[]);;

(* the initial crypto parameters block is kept by the chain: it is an owned  *)
(* block, apart from the secure parameters (the copy of the lemmas of the    *)
(* hash block, with the offset 168 and the size 952)                         *)
let S2N_HCD_INI_SEC_LOGIC = prove
 (`!(ini:int64) (sec:int64).
     ~(ini = word 0) /\ ~(sec = word 0)
     ==> nonoverlapping (ini,(if ini = word 0 then 0 else 952))
                        (sec,(if sec = word 0 then 0 else 952))
         ==> nonoverlapping (ini,952) (sec,8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_HCD_NOV_SYM] THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HCD_NOV_SUB THEN EXISTS_TAC `952` THEN
  CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HCD_INI_OWNED_MEM = prove
 (`!(conn:int64) (s:armstate).
     ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__initial))) s = word 0)
     ==> MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s,
              s2n_crypto_parameters_size)
             (BUTLAST(TL(s2n_owned conn s)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; TL; BUTLAST; NOT_CONS_NIL;
              COND_CLAUSES; MEM; s2n_fp_blk; PAIR_EQ] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCD_INI_SEC_APART = prove
 (`!(conn:int64) (s:armstate).
     PAIRWISE nonoverlapping (s2n_owned conn s) /\
     ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__initial))) s = word 0) /\
     ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__secure))) s = word 0)
     ==> nonoverlapping
           (read (memory :> bytes64
             (word_add conn (word s2n_connection__initial))) s,
            s2n_crypto_parameters_size)
           (read (memory :> bytes64
             (word_add conn (word s2n_connection__secure))) s,8)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th -> if hcd_head_is "PAIRWISE" th then MP_TAC th
                          else NO_TAC) THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; PAIRWISE; ALL; s2n_fp_blk;
              NONOVERLAPPING_MODULO_REFL] THEN
  STRIP_TAC THEN
  (fun (asl,w) ->
    let logic = SPECL
      [`read (memory :> bytes64 (word_add (conn:int64) (word 168)))
          (s:armstate)`;
       `read (memory :> bytes64 (word_add (conn:int64) (word 176)))
          (s:armstate)`] S2N_HCD_INI_SEC_LOGIC in
    let get t = snd(find (fun (_,th) -> aconv (concl th) t) asl) in
    let ant = map get (conjuncts(lhand(concl logic))) in
    let nov = snd(find (fun (_,th) ->
        let c = concl th in
        (try fst(dest_const(rator(rator c))) = "nonoverlapping"
         with _ -> false) &&
        free_in `word 168:int64` (lhand c) &&
        free_in `word 176:int64` (rand c)) asl) in
    ACCEPT_TAC (MP (MP logic (end_itlist CONJ ant)) nov) (asl,w)));;

(* ------------------------------------------------------------------------- *)
(* The messages and the stored hello of a retry: the hello of a message, the *)
(* last hello of the messages, the size of the stored message, and the name  *)
(* of the first hello is that of the second (the comparison of the library). *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_MSG_CH_TYPE = prove
 (`!m (ch:tls_client_hello). tls_msg_ch m = SOME ch
     ==> ?body. tls_decode tls_get_handshake m =
                SOME(tls_msg_client_hello,body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_msg_ch] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake m` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_msg_ch_aux; option_DISTINCT] THEN
  X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)
    (ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[tls_msg_ch_aux] THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT] THEN DISCH_TAC THEN
  EXISTS_TAC `body:byte list` THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_MSG_CH_HD = prove
 (`!m (ch:tls_client_hello). tls_msg_ch m = SOME ch
     ==> ~(m = []) /\ HD m = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `ch:tls_client_hello`] S2N_HCD_MSG_CH_TYPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `body:byte list`) THEN
  MP_TAC(MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE) THEN
  DISCH_THEN(MP_TAC o SPECL [`m:byte list`;
    `(tls_msg_client_hello,body:byte list)`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tls_handshake; tls_vector; HD; NOT_CONS_NIL]);;
let S2N_HCD_MS_CH_FILTER = prove
 (`!(ms:(byte list)list) (c:byte list).
     S2N_HCP_MS_SHAPE ms /\
     FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [c]
     ==> tls_ms_ch ms = tls_msg_ch c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `c1:byte list` (X_CHOOSE_THEN `h:byte list`
         STRIP_ASSUME_TAC))) THENL
   [UNDISCH_TAC `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                        [] = [c:byte list]` THEN
    REWRITE_TAC[FILTER; NOT_CONS_NIL];
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
                                       lhs(concl th) = `ms:(byte list)list`))
                                         THEN
    SUBGOAL_THEN `HD (h:byte list) = tls_msg_server_hello` ASSUME_TAC THENL
     [UNDISCH_TAC `tls_hello_retry_request h` THEN
      REWRITE_TAC[tls_hello_retry_request] THEN
      DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[tls_handshake; HD];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(tls_msg_server_hello = tls_msg_client_hello)`
      ASSUME_TAC THENL
     [REWRITE_TAC[tls_msg_server_hello; tls_msg_client_hello] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV);
      ALL_TAC] THEN
    SUBGOAL_THEN `tls_msg_ch (h:byte list) = NONE` ASSUME_TAC THENL
     [MP_TAC(ISPEC `tls_msg_ch (h:byte list)` (cases "option")) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HCD_MSG_CH_HD) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                        [c1:byte list; h] = [c:byte list]` THEN
    ASM_REWRITE_TAC[FILTER; CONS_11] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[tls_ms_ch; tls_last_dec; tls_orelse] THEN
    ASM_REWRITE_TAC[tls_orelse]]);;


let S2N_HCD_INT_CH_SIZE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate) (c:byte list).
     s2n_int_ch conn live h ms s /\
     FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [c]
     ==> LENGTH (SUB_LIST(4,LENGTH c - 4) c) < 2 EXP 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> MP_TAC (CONJUNCT2 th)) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[LAST; NOT_CONS_NIL] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[LENGTH_SUB_LIST; ARITH_RULE `MIN n n = n`] THEN
  FIRST_X_ASSUM(fun th -> if (try lhs(concl th) =
    `val(read (memory :> bytes32 (word_add (conn:int64)
        (word s2n_connection__client_hello__raw_message__size))) (s:armstate))`
    with _ -> false) then SUBST1_TAC (SYM th) else NO_TAC) THEN
  MP_TAC(ISPEC `read (memory :> bytes32 (word_add (conn:int64)
        (word s2n_connection__client_hello__raw_message__size))) (s:armstate)`
        VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32]);;


let S2N_HCD_NAME_GEN = prove
 (`!test (body1:byte list) (rest1:byte list) (hello1:tls_client_hello)
    (hello2:tls_client_hello) (d:byte list).
    s2n_get_client_hello_gcc13_O2 body1 = SOME(hello1,rest1) /\
    LENGTH body1 < 2 EXP 32 /\
    s2n_pch_retry_ok_gcc13_O2 test (s2n_pch_hview hello1)
      (s2n_pch_hview hello2) /\
    tls_ch_ext (tls_ch_repair hello1) tls_ext_server_name = SOME d /\
    ~(d = [])
    ==> tls_ch_ext (tls_ch_repair hello2) tls_ext_server_name = SOME d`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `hello1:tls_client_hello` (cases "tls_client_hello"))
    THEN
  STRUCT_CASES_TAC(ISPEC `hello2:tls_client_hello` (cases "tls_client_hello"))
    THEN
  MATCH_ACCEPT_TAC S2N_HCR_NAME);;
let S2N_HCD_NAME_RETRY_STMT =
 `!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
   (s0:armstate)
   (v:byte#byte list#(int32#byte list)#(int32#byte list)#(int32#byte list)#
      (num->(int32#byte list)#int16))
   (test:bool) (hello2:tls_client_hello) (ch1:tls_client_hello)
   (d2:byte list).
    s2n_int_ch conn live h ms s0 /\
    S2N_HCP_MS_SHAPE ms /\
    ~(ms = []) /\
    s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) (read memory s0) = v /\
    s2n_pch_retry_ok_gcc13_O2 test v (S2N_CHV2_HVIEW hello2)
    ==> (tls_ms_ch ms = SOME ch1 /\ tls_ch_ext ch1 (word 0) = SOME d2 /\
         ~(d2 = [])
         ==> tls_ch_ext (tls_ch_repair hello2) (word 0) = SOME d2)`;;
let S2N_HCD_NAME_RETRY = prove(S2N_HCD_NAME_RETRY_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `ms:(byte list)list` S2N_HCD_CHS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `ms:(byte list)list` S2N_HCD_CHS_NE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> MP_TAC(MP (NOT_ELIM (ASSUME
    `~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [])`)) th)
      THEN
    REWRITE_TAC[])
    (X_CHOOSE_THEN `c:byte list` ASSUME_TAC)) THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `ms:(byte list)list`; `s0:armstate`; `c:byte list`]
         S2N_HCD_INT_CH_FIRST) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hello1:tls_client_hello`
    (X_CHOOSE_THEN `hrest1:byte list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`ms:(byte list)list`; `c:byte list`] S2N_HCD_MS_CH_FILTER) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `ms:(byte list)list`; `s0:armstate`; `c:byte list`]
         S2N_HCD_INT_CH_SIZE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ch1:tls_client_hello = tls_ch_repair hello1` SUBST_ALL_TAC
    THENL
   [UNDISCH_TAC `tls_ms_ch ms = SOME (ch1:tls_client_hello)` THEN
    ASM_REWRITE_TAC[option_INJ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`test:bool`; `SUB_LIST(4,LENGTH (c:byte list) - 4) c`;
                `hrest1:byte list`; `hello1:tls_client_hello`;
                `hello2:tls_client_hello`; `d2:byte list`] S2N_HCD_NAME_GEN)
                  THEN
  REWRITE_TAC[GSYM tls_ext_server_name] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[tls_ext_server_name] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `s2n_pch_retry_ok_gcc13_O2 test v (S2N_CHV2_HVIEW hello2)` THEN
  REWRITE_TAC[GSYM S2N_HCD_HVIEW_EQ] THEN
  SUBGOAL_THEN `v = s2n_pch_hview hello1` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[]]);;


let S2N_HCD_NAME_RETRY2_STMT =
 `!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
   (s0:armstate) (test:bool) (hello2:tls_client_hello)
   (lv0:byte) (r0:byte list) (sid0:int32#byte list) (cs0:int32#byte list)
   (cm0:int32#byte list) (e0:num->(int32#byte list)#int16)
   (ch1:tls_client_hello) (d2:byte list).
    s2n_int_ch conn live h ms s0 /\
    S2N_HCP_MS_SHAPE ms /\
    FST (s2n_pch_view_gcc13_O2 (word_add conn (word 2752)) (read memory s0))
      = lv0 /\
    FST (SND (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
      (read memory s0))) = r0 /\
    FST (SND (SND (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
      (read memory s0)))) = sid0 /\
    FST (SND (SND (SND (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
      (read memory s0))))) = cs0 /\
    FST (SND (SND (SND (SND (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
      (read memory s0)))))) = cm0 /\
    SND (SND (SND (SND (SND (s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
      (read memory s0)))))) = e0 /\
    (~(ms = [])
     ==> s2n_pch_retry_ok_gcc13_O2 test (lv0,r0,sid0,cs0,cm0,e0)
           (S2N_CHV2_HVIEW hello2))
    ==> (tls_ms_ch ms = SOME ch1 /\ tls_ch_ext ch1 (word 0) = SOME d2 /\
         ~(d2 = [])
         ==> tls_ch_ext (tls_ch_repair hello2) (word 0) = SOME d2)`;;
let S2N_HCD_NAME_RETRY2 = prove(S2N_HCD_NAME_RETRY2_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THENL
   [ASM_REWRITE_TAC[tls_ms_ch; tls_last_dec; option_DISTINCT];
    ALL_TAC] THEN
  MATCH_MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
    `ms:(byte list)list`; `s0:armstate`;
    `(lv0:byte),(r0:byte list),(sid0:int32#byte list),
     (cs0:int32#byte list),(cm0:int32#byte list),
     (e0:num->(int32#byte list)#int16)`;
    `test:bool`; `hello2:tls_client_hello`; `ch1:tls_client_hello`;
    `d2:byte list`] S2N_HCD_NAME_RETRY) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `s2n_pch_view_gcc13_O2 (word_add conn (word 2752))
                    (read memory s0)` S2N_HCD_TUP6) THEN
    DISCH_THEN(MP_TAC o SPECL [`lv0:byte`; `r0:byte list`;
        `sid0:int32#byte list`; `cs0:int32#byte list`;
        `cm0:int32#byte list`; `e0:num->(int32#byte list)#int16`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) then
      MP_TAC(MP th (ASSUME `~(ms:(byte list)list = [])`)) else NO_TAC) THEN
    REWRITE_TAC[]]);;


let S2N_HCD_RECV_KS = prove
 (`!(ch:tls_client_hello) (pres:bool) (d2:byte list) (w:num).
     (pres <=> ~(tls_ch_ext ch tls_ext_key_share = NONE)) /\
     (pres ==> ?ks. s2n_get_key_shares_gcc13_O2 d2 = SOME(ks,[])) /\
     (pres /\ bit 4 (word w:int32)
      ==> !ks r. s2n_get_key_shares_gcc13_O2 d2 = SOME(ks,r)
                 ==> LENGTH ks = 1) /\
     bit 4 (word w:int32) /\
     (!dd. tls_ch_ext ch tls_ext_key_share = SOME dd ==> d2 = dd)
     ==> tls_ch_ext ch tls_ext_key_share = NONE \/
         ?ks. tls_ch_shares ch = SOME ks /\ LENGTH ks = 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [pi; pe; pl; b4; ed] ->
     ASM_CASES_TAC `tls_ch_ext ch tls_ext_key_share = NONE` THENL
      [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISJ2_TAC THEN
     MP_TAC(ISPEC `tls_ch_ext ch tls_ext_key_share` (cases "option")) THEN
     STRIP_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `pres:bool` ASSUME_TAC THENL
      [MATCH_MP_TAC(snd(EQ_IMP_RULE pi)) THEN ASM_REWRITE_TAC[option_DISTINCT];
       ALL_TAC] THEN
     SUBGOAL_THEN `d2 = a:byte list` (fun eq ->
       let pe' = REWRITE_RULE[eq] pe and pl' = REWRITE_RULE[eq] pl in
       MP_TAC(MP pe' (ASSUME `pres:bool`)) THEN
       DISCH_THEN(X_CHOOSE_TAC `ks:(int16#byte list)list`) THEN
       EXISTS_TAC `ks:(int16#byte list)list` THEN CONJ_TAC THENL
        [MATCH_MP_TAC S2N_CHB_SHARES_OF THEN EXISTS_TAC `a:byte list` THEN
         ASM_REWRITE_TAC[];
         ALL_TAC] THEN
       MP_TAC(SPECL [`ks:(int16#byte list)list`; `[]:byte list`]
         (MP pl' (CONJ (ASSUME `pres:bool`) b4))) THEN
       ASM_REWRITE_TAC[]) THENL
      [MATCH_MP_TAC(SPEC `a:byte list` ed) THEN ASM_REWRITE_TAC[]]
   | _ -> failwith "S2N_HCD_RECV_KS"));;


let S2N_HCD_KS_PRESENT = prove
 (`!P cfg (ms:(byte list)list) (ch:tls_client_hello).
     ~tls_exit_ch P cfg ms ch /\
     (ms = [] \/ ?m1 m2 (hrr:tls_server_hello) g. ms = [m1;m2] /\
        tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 = SOME hrr
          /\
        tls_hrr_group hrr = SOME g)
     ==> ~(tls_ch_ext ch tls_ext_key_share = NONE)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `m2:byte list`
      (X_CHOOSE_THEN `hrr:tls_server_hello` (X_CHOOSE_THEN `g:int16`
        STRIP_ASSUME_TAC))))) THENL
   [UNDISCH_TAC `~tls_exit_ch P cfg [] ch` THEN
    REWRITE_TAC[tls_exit_ch] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ms:(byte list)list`)) THEN
    UNDISCH_TAC `~tls_exit_ch P cfg [m1;m2] ch` THEN
    REWRITE_TAC[tls_exit_ch; tls_x5; tls_x12] THEN
    ASM_REWRITE_TAC[tls_opt_all]]);;


let S2N_HCD_HRR_DISJ = prove
 (`!P cfg (ss:byte list) (tr:tls_ev list) (st:tls_server_state).
    tls_srv_trace P cfg ss tr st /\
    S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\ tls_hrr_nocookie (tls_ev_msgs tr)
    ==> tls_ev_msgs tr = [] \/
        ?m1 m2 (hrr:tls_server_hello) g.
          tls_ev_msgs tr = [m1;m2] /\
          tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 =
          SOME hrr /\ tls_hrr_group hrr = SOME g`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `tls_ev_msgs tr = ([]:(byte list)list)` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ2_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `st:tls_server_state`] S2N_HCC_HRR_FACTS)
                  THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MESON_TAC[]);;


let S2N_HCD_RECV_KS2 = prove
 (`!(ch:tls_client_hello) (pres:bool) (d2:byte list) (w:num)
    (ms:(byte list)list).
     (pres <=> ~(tls_ch_ext ch tls_ext_key_share = NONE)) /\
     (pres ==> ?ks. s2n_get_key_shares_gcc13_O2 d2 = SOME(ks,[])) /\
     (pres /\ bit 4 (word w:int32)
      ==> !ks r. s2n_get_key_shares_gcc13_O2 d2 = SOME(ks,r)
                 ==> LENGTH ks = 1) /\
     (~(ms = []) ==> bit 4 (word w:int32)) /\
     (!dd. tls_ch_ext ch tls_ext_key_share = SOME dd ==> d2 = dd)
     ==> (~(ms = [])
          ==> tls_ch_ext ch tls_ext_key_share = NONE \/
              ?ks. tls_ch_shares ch = SOME ks /\ LENGTH ks = 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(SPECL [`ch:tls_client_hello`; `pres:bool`; `d2:byte list`;
                      `w:num`] S2N_HCD_RECV_KS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(ms:(byte list)list = [])`)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts for the key exchange block at the exit state: the fields of the     *)
(* first piece of the connection (read from its number: the server curve at  *)
(* 600 is the splice, the fields between the splices are those of the        *)
(* callbacks), and the kind of the key share selection.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_SPLICE_FIELD = prove
 (`!c n k l v rest.
     (s2n_prch_splice_gcc13_O2 c 0 n (CONS (k,l,v) rest)) DIV 2 EXP (8 * k) =
     v MOD 2 EXP (8 * l) +
     2 EXP (8 * l) * s2n_prch_splice_gcc13_O2 c (k + l) n rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  REWRITE_TAC[SUB_0; MULT_CLAUSES; EXP; DIV_1] THEN
  ABBREV_TAC `X = c MOD 2 EXP (8 * k)` THEN
  ABBREV_TAC `Y = v MOD 2 EXP (8 * l) +
                  2 EXP (8 * l) *
                  s2n_prch_splice_gcc13_O2 c (k + l) n rest` THEN
  SUBGOAL_THEN `X < 2 EXP (8 * k)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X + 2 EXP (8 * k) * Y`; `2 EXP (8 * k)`; `Y:num`; `X:num`]
    DIVMOD_UNIQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; SIMP_TAC[]]);;

let S2N_HCD_WORD64_ADD_HIGH = prove
 (`!v R. word (v MOD 2 EXP 64 + 2 EXP 64 * R):int64 = word v`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN REWRITE_TAC[DIMINDEX_64] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MULT_ADD; MOD_MOD_REFL]);;

(* the server curve at the exit is the value of the splice *)
let S2N_HCD_CURVE_STORED = prove
 (`!(conn:int64) c1 v1 v2 v3 (s:armstate).
     read (memory :> bytes(word_add conn (word 4),900)) s =
       s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3]
     ==> read (memory :> bytes64(word_add conn (word 600))) s = word v1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP (SPECL
    [`word_add conn (word 4):int64`; `900`;
     `s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3]`;
     `596`; `s:armstate`] S2N_CHB_READ_BYTES64)
    (CONJ th (ARITH_RULE `596 + 8 <= 900`)))) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `4 + 596 = 600`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_HCD_SPLICE_FIELD; ARITH_RULE `8 * 8 = 64`] THEN
  REWRITE_TAC[S2N_HCD_WORD64_ADD_HIGH]);;

(* the fields between the splices (the client curve 648 and key 656) are     *)
(* those of the callbacks                                                    *)
let S2N_HCD_PIECE_RD = prove
 (`!(conn:int64) (s:armstate) c1 v1 v2 v3 ccp k.
     read (memory :> bytes(word_add conn (word 4),900)) s =
       s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3] /\
     s2n_elp_bytes_gcc13_O2 ccp 4 900 = c1 /\
     604 <= k /\ k + 8 <= 660
     ==> read (memory :> bytes64 (word_add conn (word (4 + k)))) s =
         word (s2n_elp_bytes_gcc13_O2 ccp (4 + k) 8)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_add conn (word 4):int64`; `900`; `s:armstate`;
     `s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3]`;
     `k:num`; `8`] S2N_HCD_WIN_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_HCD_WADD2] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_HCD_RD64] THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `S2N_HCK_EQ (S2N_HCK_SPLICE c1 0 900
                  [596,8,v1; 660,16,v2; 748,8,v3]) c1 [(k,8)]` MP_TAC THENL
   [MATCH_MP_TAC S2N_HCK_EQ_SPLICE THEN
    REWRITE_TAC[S2N_HCK_SORTED; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[S2N_HCK_OUTSIDE; FST; SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[S2N_HCK_EQ; ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[S2N_HCD_ELP_EQ; S2N_HCD_SPLICE_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    try rhs(concl th) = `c1:num` with Failure _ -> false)) THEN
  MP_TAC(SPECL [`ccp:num`; `4`; `900`; `k:num`; `8`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_HCD_ELP_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the kind of the key share selection is 3 when the client has a curve and  *)
(* nothing else interferes                                                   *)
let S2N_HCD_KIND3 = prove
 (`!kd bad ckg ckm skg fnd cc cideq.
     kd = s2n_sks_kind_gcc13_O2 bad ckg ckm skg fnd cc cideq /\
     ~bad /\ ckg = word 0 /\ skg = word 0 /\ ~fnd /\ ~(cc = word 0)
     ==> kd = 3`,
  REWRITE_TAC[s2n_sks_kind_gcc13_O2] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* no strongly preferred groups: the list is NULL or has no entries *)
let S2N_HCD_NO_SPG = prove
 (`!(conn:int64) (s:armstate) (config:int64) (override:int64)
    (cpolicy:int64) (gp:int64) (cnt:byte).
    s2n_pol_no_spg conn s /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    read (memory :> bytes64
      (word_add (if override = word 0 then cpolicy else override)
                (word 48))) s = gp /\
    read (memory :> bytes8 gp) s = cnt
    ==> gp = word 0 \/ cnt = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_pol_no_spg conn s` THEN
  REWRITE_TAC[s2n_pol_no_spg; s2n_pol_gp; s2n_policy_of; LET_DEF;
              LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCD_NOT_FND = prove
 (`!(gp:int64) (cnt:byte) (n:num).
    (gp = word 0 \/ cnt = word 0)
    ==> ~(~(gp = word 0) /\ n < val cnt)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `cnt = word 0:byte` THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN
  MESON_TAC[LT]);;

(* ------------------------------------------------------------------------- *)
(* The curves of the policy: each is one of the static curves of the image,  *)
(* whose code and NID the table s2n_lib_static_tab gives, and the NID is     *)
(* that of the group (tls_group_nid).                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_CURVE_NID = prove
 (`!(pc:num) (s:armstate) (cu:int64).
    EX (\t. cu = word(pc + FST t)) s2n_static_curves_gcc13_O2 /\
    s2n_lib_static_tab pc s
    ==> val (read (memory :> bytes32 (word_add cu (word 4))) s) =
        tls_group_nid (read (memory :> bytes16 cu) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_lib_static_tab] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_static_curves_gcc13_O2; EX; FST; ALL]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term (fun t -> t = `cu:int64`)) (concl th))) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      try lhs(concl th) = `cu:int64` with _ -> false)) THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_0]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[tls_group_nid] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCD_POL_ARR_LENGTH = prove
 (`!n (arr:int64) (s:armstate). LENGTH (s2n_pol_arr arr n s) = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[s2n_pol_arr; LENGTH]);;

let S2N_HCD_POL_ARR_EL = prove
 (`!n (arr:int64) (s:armstate) k. k < n
     ==> EL k (s2n_pol_arr arr n s) =
         read (memory :> bytes64 (word_add arr (word (8 * k)))) s`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  X_GEN_TAC `arr:int64` THEN X_GEN_TAC `s:armstate` THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[s2n_pol_arr; EL; HD; MULT_CLAUSES; WORD_ADD_0];
    DISCH_TAC THEN
    REWRITE_TAC[s2n_pol_arr; EL; TL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add arr (word 8):int64`; `s:armstate`;
                                  `k:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD; MULT_SUC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC]);;

(* a curve of the ECC preferences of the policy is a static curve *)
let S2N_HCD_CURVE_CLOSED = prove
 (`!(pc:num) (conn:int64) (s:armstate) (config:int64) (override:int64)
    (cpolicy:int64) (pol:int64) (eccp:int64) (ecnt:byte) (ecurves:int64)
    (ecv:num->int64).
    s2n_pol_closed pc conn s /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
    ~(eccp = word 0) /\
    read (memory :> bytes8 eccp) s = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves /\
    (!i. i < val ecnt
         ==> read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s =
             ecv i)
    ==> !j. j < val ecnt
            ==> EX (\t. ecv j = word(pc + FST t)) s2n_static_curves_gcc13_O2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "pol"
    with _ -> false)) THEN
  SUBGOAL_THEN `EL j (s2n_pol_arr ecurves (val (ecnt:byte)) s) = (ecv j:int64)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`val(ecnt:byte)`; `ecurves:int64`; `s:armstate`; `j:num`]
           S2N_HCD_POL_ARR_EL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_pol_closed pc conn s` THEN
  REWRITE_TAC[s2n_pol_closed; s2n_pol_curve_list; s2n_pol_ep; s2n_policy_of;
              LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM ALL_EL; S2N_HCD_POL_ARR_LENGTH] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]);;

(* the static curves are not at address 0 *)
let S2N_HCD_WORD_ADD_NZ = prove
 (`!(pc:num) (n:num). 0 < n /\ pc + n < 2 EXP 64
    ==> ~(word (pc + n):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(pc + n) MOD 2 EXP 64 = pc + n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_HCD_CURVE_NZ = prove
 (`!(pc:num) (cu:int64).
    EX (\t. cu = word(pc + FST t)) s2n_static_curves_gcc13_O2 /\
    pc + libs2n_data + libs2n_data_size <= 2 EXP 64
    ==> ~(cu = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_static_curves_gcc13_O2; EX; FST] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      try lhs(concl th) = `cu:int64` with _ -> false)) THEN
  MATCH_MP_TAC S2N_HCD_WORD_ADD_NZ THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC);;

(* the share size of a static curve (the byte at the offset 16 of its       *)
(* descriptor) is that of its NID, given the four sizes of the image         *)
let S2N_HCD_CURVE_SZ0 = prove
 (`!(pc:num) (s:armstate) (cu:int64).
    EX (\t. cu = word(pc + FST t)) s2n_static_curves_gcc13_O2 /\
    s2n_lib_static_tab pc s /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_x25519 + 16))) s =
    word 32 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp256r1 + 16))) s =
    word 65 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp384r1 + 16))) s =
    word 97 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp521r1 + 16))) s =
    word 133
    ==> val (read (memory :> bytes8 (word_add cu (word 16))) s) =
        tls_nid_share_size
          (val (read (memory :> bytes32 (word_add cu (word 4))) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_lib_static_tab] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_static_curves_gcc13_O2; EX; FST; ALL]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term (fun t -> t = `cu:int64`)) (concl th))) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      try lhs(concl th) = `cu:int64` with _ -> false)) THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_0]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[tls_nid_share_size] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* the share size of a static curve, from the table of the static objects  *)
(* of the image (its last conjuncts give the sizes of the four curves)     *)
let S2N_HCD_CURVE_SZ = prove
 (`!(pc:num) (s:armstate) (cu:int64).
    EX (\t. cu = word(pc + FST t)) s2n_static_curves_gcc13_O2 /\
    s2n_lib_static_tab pc s
    ==> val (read (memory :> bytes8 (word_add cu (word 16))) s) =
        tls_nid_share_size
          (val (read (memory :> bytes32 (word_add cu (word 4))) s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`pc:num`; `s:armstate`; `cu:int64`] S2N_HCD_CURVE_SZ0)
    THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `s2n_lib_static_tab pc s` THEN
  REWRITE_TAC[s2n_lib_static_tab] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The curve that the key share callback keeps is not NULL when the hello    *)
(* has a share of a group that has a recorded curve (a slot that is not      *)
(* NULL) and the share is valid with the size of the group (the verdict of   *)
(* the library): the fold s2n_key_share_curve over the shares, with the      *)
(* curves not NULL and their share sizes those of their groups.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_FOLD_STEP_NZ = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (slots:num->int64)
    (cc:int64) (g:int16) (k:byte list) (b:bool).
    (!j. j < nc ==> ~(cp j = word 0)) /\ ~(cc = word 0)
    ==> ~(s2n_key_share_curve_step_gcc13_O2 nc cp cid csz slots cc (g,k,b) =
          word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]);;

let S2N_HCD_FIRST_SPEC = prove
 (`!n (P:num->bool). (?i. i < n /\ P i)
     ==> s2n_key_share_first_gcc13_O2 n P < n /\
         P (s2n_key_share_first_gcc13_O2 n P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_key_share_first_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
    (SPEC `\i:num. i < n /\ (P:num->bool) i` MINIMAL)) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun a ->
    MP_TAC(CONJUNCT1(EQ_MP th a)))) THEN
  REWRITE_TAC[]);;

let S2N_HCD_FOLD_STEP_GOOD = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (slots:num->int64)
    (SZ:int16->num) (g:int16) (k:byte list) (b:bool).
    (!j. j < nc ==> ~(cp j = word 0)) /\
    (!j. j < nc ==> val(csz j) = SZ (cid j)) /\
    b /\ LENGTH k = SZ g /\
    (?j. j < nc /\ ~(slots j = word 0) /\ cid j = g)
    ==> ~(s2n_key_share_curve_step_gcc13_O2 nc cp cid csz slots (word 0)
            (g,k,b) = word 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let [r1;r2;hb;hl;hex] = CONJUNCTS th in
    ASSUME_TAC hb THEN ASSUME_TAC hl THEN
    REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2; LET_DEF; LET_END_DEF] THEN
    MP_TAC(ISPECL [`nc:num`; `\j:num. (cp:num->int64) j = word 0 \/
        ~((slots:num->int64) j = word 0) /\ (cid:num->int16) j = g`]
        S2N_HCD_FIRST_SPEC) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ANTS_TAC THENL
     [X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC hex THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `j0 = s2n_key_share_first_gcc13_O2 nc
       (\j:num. (cp:num->int64) j = word 0 \/
        ~((slots:num->int64) j = word 0) /\ (cid:num->int16) j = g)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `~((cp:num->int64) j0 = word 0)` ASSUME_TAC THENL
     [ACCEPT_TAC(MP (SPEC `j0:num` r1) (ASSUME `j0 < nc`)); ALL_TAC] THEN
    SUBGOAL_THEN `(cid:num->int16) j0 = g` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun q -> if is_disj(concl q) then DISJ_CASES_TAC q
                             else NO_TAC) THENL
       [FIRST_X_ASSUM(fun nz -> if aconv (concl nz)
            `~((cp:num->int64) j0 = word 0)` then MP_TAC nz else NO_TAC) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o check (fun th -> is_conj(concl
          th)))];
      ALL_TAC] THEN
    ASSUME_TAC(MP (SPEC `j0:num` r2) (ASSUME `j0 < nc`)) THEN
    ASM_REWRITE_TAC[]));;

let S2N_HCD_FOLD_NZ = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (slots:num->int64)
    (SZ:int16->num) (vd:int16->byte list->bool)
    (ks:(int16#byte list)list) (cc:int64).
    (!j. j < nc ==> ~(cp j = word 0)) /\
    (!j. j < nc ==> val(csz j) = SZ (cid j)) /\
    (~(cc = word 0) \/
     EX (\(g,k). vd g k /\ LENGTH k = SZ g /\
                 ?j. j < nc /\ ~(slots j = word 0) /\ cid j = g) ks)
    ==> ~(s2n_key_share_curve_gcc13_O2 nc cp cid csz slots cc
            (s2n_key_share_zip_gcc13_O2 ks (MAP (\(g,k). vd g k) ks)) =
          word 0)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC (`cc:int64`,`cc:int64`) THEN
  SPEC_TAC (`ks:(int16#byte list)list`,`ks:(int16#byte list)list`) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP; s2n_key_share_zip_gcc13_O2;
                s2n_key_share_curve_gcc13_O2; EX] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `cc:int64` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "R1")
     (CONJUNCTS_THEN2 (LABEL_TAC "R2") (LABEL_TAC "D"))) THEN
  X_CHOOSE_THEN `g:int16` (X_CHOOSE_THEN `k:byte list` SUBST_ALL_TAC)
    (ISPEC `h:int16#byte list` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[MAP; s2n_key_share_zip_gcc13_O2; s2n_key_share_curve_gcc13_O2;
              HD; TL; FST; SND] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_X_ASSUM(fun ih -> MATCH_MP_TAC(SPEC
    `s2n_key_share_curve_step_gcc13_O2 nc cp cid csz slots cc
       (g,k,(vd:int16->byte list->bool) g k)` ih)) THEN
  CONJ_TAC THENL [USE_THEN "R1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "R2" ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `cc = word 0:int64` THENL
   [USE_THEN "D" (fun d ->
      MP_TAC(REWRITE_RULE[EX] d)) THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun gd -> DISJ1_TAC THEN
        MATCH_MP_TAC S2N_HCD_FOLD_STEP_GOOD THEN
        EXISTS_TAC `SZ:int16->num` THEN
        USE_THEN "R1" (fun r1 -> USE_THEN "R2" (fun r2 ->
          ACCEPT_TAC(end_itlist CONJ [r1; r2; CONJUNCT1 gd;
            CONJUNCT1(CONJUNCT2 gd); CONJUNCT2(CONJUNCT2 gd)]))))
      (fun ex -> DISJ2_TAC THEN ACCEPT_TAC ex));
    DISJ1_TAC THEN MATCH_MP_TAC S2N_HCD_FOLD_STEP_NZ THEN
    USE_THEN "R1" (fun r1 -> ASM_REWRITE_TAC[r1])]);;

(* ------------------------------------------------------------------------- *)
(* A group that the configuration supports and the hello offers has a curve  *)
(* with a slot that the groups callback recorded (the fold of the key share  *)
(* callback keeps a valid share of it).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_CODES_MEM = prove
 (`!(l:int16 list) (arr:int64) (s:armstate) (c:int16).
     MEM c l /\ s2n_codes_rel arr l s
     ==> ?i. i < LENGTH l /\
             read (memory :> bytes16
               (read (memory :> bytes64 (word_add arr (word (8 * i)))) s)) s
             = c`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM; s2n_codes_rel; LENGTH] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[ARITH_RULE `0 < SUC n`; MULT_CLAUSES;
                                         WORD_ADD_0];
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add arr (word 8):int64`;
                                  `s:armstate`; `c:int16`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC i` THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC i < SUC n <=> i < n`] THEN
    SUBGOAL_THEN `word_add arr (word (8 * SUC i)):int64 =
                  word_add (word_add arr (word 8)) (word (8 * i))`
      SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD; MULT_SUC] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      ASM_REWRITE_TAC[]]]);;

(* the curve of a group of the configuration: the index in the list of the   *)
(* curves of the ECC preferences of the policy                               *)
let S2N_HCD_CFG_GROUP_IDX = prove
 (`!(pkv:num->int64->num option) (ka:int64) (kl:num) (conn:int64)
    (cfg:tls_cfg) (s:armstate) (config:int64) (override:int64)
    (cpolicy:int64) (pol:int64) (eccp:int64) (ecnt:byte) (ecurves:int64)
    (ecv:num->int64) (eids:num->int16).
    s2n_cfg_rel pkv ka kl conn cfg s /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
    read (memory :> bytes8 eccp) s = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves /\
    (!i. i < val ecnt
         ==> read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s =
             ecv i /\ read (memory :> bytes16 (ecv i)) s = eids i)
    ==> !g. MEM g (tls_cfg_groups cfg) ==> ?i. i < val ecnt /\ eids i = g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "pol"
    with _ -> false)) THEN
  UNDISCH_TAC `s2n_cfg_rel pkv ka kl conn cfg s` THEN
  REWRITE_TAC[s2n_cfg_rel; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`tls_cfg_groups cfg`; `ecurves:int64`; `s:armstate`;
                `g:int16`] S2N_HCD_CODES_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  (SUBGOAL_THEN `i < val(ecnt:byte)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       (try fst(dest_var(fst(dest_forall(concl th)))) = "i" with _ -> false)
    then STRIP_ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `i < val(ecnt:byte)`))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `g:int16` &&
       (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "read"
        with _ -> false)
    then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;

(* the slot of the first curve of a group that the hello offers *)
let S2N_HCD_SLOT_REC = prove
 (`!nc (ecv:num->int64) (eids:num->int16) (gs:int16 list) (old:num->int64)
    (slots:num->int64) (g:int16).
    (!j. j < nc ==> ~(ecv j = word 0)) /\
    (!j. j < 4 ==> slots j = s2n_sg_curve_slot_gcc13_O2 nc ecv eids gs old j)
      /\
    nc <= 4 /\ MEM g gs /\ (?i. i < nc /\ eids i = g)
    ==> ?j. j < nc /\ ~(slots j = word 0) /\ eids j = g`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPEC `\i:num. i < nc /\ (eids:num->int16) i = g` MINIMAL) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun a ->
    MP_TAC(EQ_MP th a))) THEN
  ABBREV_TAC `j0 = minimal i. i < nc /\ (eids:num->int16) i = g` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  (SUBGOAL_THEN `!i. i < j0 ==> ~((eids:num->int16) i = eids j0)` ASSUME_TAC
    THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < nc` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      (try fst(dest_var(fst(dest_forall(concl th)))) = "m" with _ -> false)))
        THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(slots:num->int64) j0 = ecv j0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j0:num` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> t = `s2n_sg_curve_slot_gcc13_O2`)) (concl th)))
        THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_curve_recorded_gcc13_O2]
      THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  EXISTS_TAC `j0:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j0:num` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    (try fst(dest_var(fst(dest_forall(concl th)))) = "j" with _ -> false) &&
    can (find_term (fun t -> t = `ecv:num->int64`)) (concl th) &&
    not (can (find_term (fun t -> t = `s2n_sg_curve_slot_gcc13_O2`)) (concl
      th)))) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCD_MONO_EX = prove
 (`!(P:A->bool) (Q:A->bool) (l:A list).
     (!x. P x ==> Q x) /\ EX P l ==> EX Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The flags byte at 3586 of the connection after the call is the byte that  *)
(* the parse stored (the callbacks keep it, the stores of the two functions  *)
(* write elsewhere): its bit 5 is clear when the entry's is.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_CC_3586 = prove
 (`!cc ccp c2 e1 f1 g1.
    s2n_elp_bytes_gcc13_O2 cc 1858 2422 =
    s2n_elp_bytes_gcc13_O2
      (s2n_prch_splice_gcc13_O2 c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 946 2422 /\
    c2 = s2n_elp_bytes_gcc13_O2 ccp 912 3368
    ==> s2n_elp_bytes_gcc13_O2 cc 3586 1 = s2n_elp_bytes_gcc13_O2 ccp 3586 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_var(lhs(concl th)) then SUBST_ALL_TAC th
                          else NO_TAC) THEN
  MP_TAC(SPECL [`cc:num`; `1858`; `2422`; `1728`; `1`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_HCD_ELP_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`s2n_prch_splice_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccp 912 3368)
                  0 3368 [1116,4,e1; 1148,4,f1; 3208,4,g1]`; `946`; `2422`;
                 `1728`; `1`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_HCD_ELP_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `S2N_HCK_EQ (S2N_HCK_SPLICE (s2n_elp_bytes_gcc13_O2 ccp 912
    3368)
                  0 3368 [1116,4,e1; 1148,4,f1; 3208,4,g1])
                  (s2n_elp_bytes_gcc13_O2 ccp 912 3368) [(2674,1)]` MP_TAC
                    THENL
   [MATCH_MP_TAC S2N_HCK_EQ_SPLICE THEN
    REWRITE_TAC[S2N_HCK_SORTED; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[S2N_HCK_OUTSIDE; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[S2N_HCK_EQ; ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[S2N_HCD_ELP_EQ; S2N_HCD_SPLICE_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`ccp:num`; `912`; `3368`; `2674`; `1`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_HCD_ELP_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN ACCEPT_TAC);;

let S2N_HCD_KEEPS_3586 = prove
 (`!ccx ccp. s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp
    ==> s2n_elp_bytes_gcc13_O2 ccp 3586 1 = s2n_elp_bytes_gcc13_O2 ccx 3586 1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `3477,643`) THEN
  REWRITE_TAC[S2N_CHV2_KEEPS_LIST; MEM; PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(fun th -> ACCEPT_TAC(MP (SPECL [`ccp:num`; `ccx:num`; `3477`;
    `643`; `3586`; `1`] S2N_HCD_EQ_SUB)
    (CONJ th (CONJ (ARITH_RULE `3477 <= 3586`)
                   (ARITH_RULE `3586 + 1 <= 3477 + 643`))))));;

let S2N_HCD_SPLICE_OUT3586 = prove
 (`!c k l v.
    (k + l <= 3586 \/ 3587 <= k) /\ k + l <= 4280 /\ ~(l = 0)
    ==> s2n_elp_bytes_gcc13_O2 (s2n_prch_splice_gcc13_O2 c 0 4280 [k,l,v]) 3586
      1 =
        s2n_elp_bytes_gcc13_O2 c 3586 1`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `S2N_HCK_EQ (S2N_HCK_SPLICE c 0 4280 [k,l,v]) c [(3586,1)]`
    MP_TAC THENL
   [MATCH_MP_TAC S2N_HCK_EQ_SPLICE THEN
    REWRITE_TAC[S2N_HCK_SORTED; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[S2N_HCK_OUTSIDE; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[S2N_HCK_EQ; ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[S2N_HCD_ELP_EQ; S2N_HCD_SPLICE_EQ]);;

let S2N_HCD_CCX_C0_3586 = prove
 (`!cci ccx c0 u v.
    (cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v]) /\
    ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,u]
    ==> s2n_elp_bytes_gcc13_O2 ccx 3586 1 = s2n_elp_bytes_gcc13_O2 c0 3586 1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`cci:num`; `600`; `8`; `u:num`] S2N_HCD_SPLICE_OUT3586) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
   [REFL_TAC;
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`c0:num`; `162`; `2`; `v:num`] S2N_HCD_SPLICE_OUT3586) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN DISCH_THEN ACCEPT_TAC]);;

let S2N_HCD_BIT5_PARSE = prove
 (`!(fle:byte) c d.
    ~bit 5 fle
    ==> ~bit 5 (word_or (word_or (if c then word 0 else fle) (word 16))
                        (if d then word 0 else word 2):byte)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `c:bool` THEN ASM_CASES_TAC `d:bool` THEN ASM_REWRITE_TAC[]
    THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN BITBLAST_TAC);;

(* the list of signature schemes recorded in the connection is determined by *)
(* its bytes                                                                 *)
let S2N_HCD_SIGS_EQ = prove
 (`!(ss1:int16 list) (ss2:int16 list) (c:num).
    S2N_KT_SIGS ss1 c /\
    s2n_elp_bytes_gcc13_O2 c 1412 1 = LENGTH ss2 /\
    (!i. i < LENGTH ss2
         ==> word(s2n_elp_bytes_gcc13_O2 c (1156 + 2 * i) 2):int16 = EL i ss2)
    ==> ss1 = ss2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_SIGS] THEN STRIP_TAC THEN
  REWRITE_TAC[LIST_EQ] THEN CONJ_TAC THENL
   [ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < LENGTH (ss1:int16 list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ss2:int16 list`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ss1:int16 list`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The signature schemes stored at the exit are those of the hello: the     *)
(* hello is not in an exit class (so it has a list of schemes), the          *)
(* extension is present (type 3 of the table), the callback of the type 3    *)
(* succeeded (its decoding is not NONE, and the list stored is the list it   *)
(* decoded: the closure facts of the K/T lemma), and the decoding of the     *)
(* bytes of the extension is the list of the RFC view.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_NOEXIT_SIGS = prove
 (`!P cfg (ms:(byte list)list) (ch:tls_client_hello).
     ~tls_exit_ch P cfg ms ch ==> ~(tls_ch_sigalgs ch = NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_exit_ch] THEN
  ASM_CASES_TAC `tls_ch_sigalgs ch = NONE` THEN ASM_REWRITE_TAC[]);;

let S2N_HCD_KT_IANA3 = prove
 (`S2N_KT_IANA 3 = tls_ext_signature_algorithms`,
  REWRITE_TAC[S2N_KT_IANA; tls_ext_signature_algorithms] THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[]);;

let S2N_HCD_SIGS_DERIVE = prove
 (`!(l:byte list) (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
    (hcm:byte list) (hes:tls_exts option) (hrest:byte list) (n:num)
    (iana:num->int16) (resp:num->byte) (minv:num->int16) (pt:num) (ccp:num)
    (a_ss:int16 list).
    s2n_get_client_hello_gcc13_O2 l =
      SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
    ~(tls_ch_sigalgs
        (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) = NONE) /\
    S2N_KT_STATIC n iana resp minv /\
    (!j. j < 20
         ==> (S2N_KT_PRES pt j <=>
              ~(tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
                           (S2N_KT_IANA j) = NONE))) /\
    (S2N_KT_PRES pt 3
     ==> !ss r. s2n_get_sig_scheme_list_gcc13_O2
                 (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                                (iana 3)) = SOME(SOME ss,r)
                ==> S2N_KT_SIGS ss ccp) /\
    (S2N_KT_PRES pt 3
     ==> ~(s2n_get_sig_scheme_list_gcc13_O2
             (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                            (iana 3)) = NONE)) /\
    s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH a_ss /\
    (!i. i < LENGTH a_ss
         ==> word(s2n_elp_bytes_gcc13_O2 ccp (1156 + 2 * i) 2):int16 =
             EL i a_ss)
    ==> tls_ch_sigalgs (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) =
        SOME a_ss`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "DEC")
   (CONJUNCTS_THEN2 (LABEL_TAC "NS")
   (CONJUNCTS_THEN2 (LABEL_TAC "ST")
   (CONJUNCTS_THEN2 (LABEL_TAC "IFF")
   (CONJUNCTS_THEN2 (LABEL_TAC "K1")
   (CONJUNCTS_THEN2 (LABEL_TAC "K2")
   (CONJUNCTS_THEN2 (LABEL_TAC "LEN") (LABEL_TAC "EL")))))))) THEN
  MP_TAC(ISPEC `tls_ch_sigalgs
     (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))` (cases "option"))
       THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(fun eq -> USE_THEN "NS" (fun ns -> CONTR_TAC (MP (NOT_ELIM
     ns) eq)));
    ALL_TAC] THEN
  MP_TAC(SPECL [`tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)`;
                `a:int16 list`] S2N_CHB_SIGALGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:byte list` STRIP_ASSUME_TAC) THEN
  (* the extension is present, with the code of the type 3 *)
  SUBGOAL_THEN `S2N_KT_PRES pt 3` ASSUME_TAC THENL
   [USE_THEN "IFF" (fun iff ->
      MP_TAC(MP (SPEC `3` iff) (EQT_ELIM(NUM_REDUCE_CONV `3 < 20`)))) THEN
    REWRITE_TAC[S2N_HCD_KT_IANA3] THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iana:num->int16) 3 = tls_ext_signature_algorithms`
  ASSUME_TAC THENL
   [USE_THEN "ST" (fun st ->
      MP_TAC(REWRITE_RULE[S2N_KT_STATIC] st)) THEN
    DISCH_THEN(MP_TAC o SPEC `3` o CONJUNCT2) THEN
    REWRITE_TAC[S2N_HCD_KT_IANA3] THEN
    DISCH_THEN(fun th -> MP_TAC(MP th (EQT_ELIM(NUM_REDUCE_CONV `3 < 20`))))
      THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                  tls_ext_signature_algorithms = d`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`;
                  `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                  `hes:tls_exts option`; `hrest:byte list`; `d:byte list`;
                  `tls_ext_signature_algorithms`] S2N_HCD_EXTD_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (a:int16 list) <= 128` ASSUME_TAC THENL
   [USE_THEN "K2" (fun k2 -> MP_TAC(MP k2 (ASSUME `S2N_KT_PRES pt 3`))) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "K1" (fun k1 ->
    MP_TAC(SPECL [`a:int16 list`; `[]:byte list`]
             (MP k1 (ASSUME `S2N_KT_PRES pt 3`)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int16 list`; `a_ss:int16 list`; `ccp:num`]
         S2N_HCD_SIGS_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* H_RETRY of the key exchange lemma from the exit classes: for the second   *)
(* ClientHello (after a HelloRetryRequest for the group g) that is not in an *)
(* exit class, g is legal and the hello has a valid entry for g             *)
(* (TLS_NOT_EXIT_MSG_VALID_SHARE); with H_ACC (no client curve implies no    *)
(* legal valid share) the curve of the client is not NULL.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_OPT_EX_LEGAL = prove
 (`!P cfg (ch:tls_client_hello) (g:int16)
    (oo:((int16#byte list)list)option).
    tls_group_legal cfg ch g /\
    tls_opt_ex (\h k. h = g /\ tls_p_ptv P (tls_group_nid g) k) oo
    ==> tls_opt_ex (\g' k. tls_group_legal cfg ch g' /\
                           tls_p_ptv P (tls_group_nid g') k) oo`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `oo:((int16#byte list)list)option` (cases "option"))
    THENL
   [REWRITE_TAC[tls_opt_ex];
    REWRITE_TAC[tls_opt_ex] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\(h:int16,k:byte list). h = g /\ tls_p_ptv P (tls_group_nid
      g) k`;
                   `\(g':int16,k:byte list). tls_group_legal cfg ch g' /\
                          tls_p_ptv P (tls_group_nid g') k`;
                   `a:(int16#byte list)list`] S2N_HCD_MONO_EX) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV)
         THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]]);;

let S2N_HCD_RETRY_ACC = prove
 (`!P cfg (ms:(byte list)list) (m:byte list) (ch:tls_client_hello) (cc:int64).
    (!m1 m2 (hrr:tls_server_hello) g.
       tls_msg_ch m = SOME ch /\
       tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 = SOME hrr /\
       tls_hrr_group hrr = SOME g /\
       ~tls_exit_msg P cfg [m1;m2] m
       ==> tls_group_legal cfg ch g /\ tls_has_valid_share P ch g) /\
    tls_msg_ch m = SOME ch /\
    ~tls_exit_msg P cfg ms m /\
    (ms = [] \/ ?m1 m2 (hrr:tls_server_hello) g. ms = [m1;m2] /\
       tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 = SOME hrr /\
       tls_hrr_group hrr = SOME g) /\
    (cc = word 0
     ==> ~tls_opt_ex (\g k. tls_group_legal cfg ch g /\
                            tls_p_ptv P (tls_group_nid g) k)
                     (tls_ch_shares ch))
    ==> (~(ms = []) ==> ~(cc = word 0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "K")
   (CONJUNCTS_THEN2 (LABEL_TAC "CH")
   (CONJUNCTS_THEN2 (LABEL_TAC "NX")
   (CONJUNCTS_THEN2 (LABEL_TAC "SH") (LABEL_TAC "ACC"))))) THEN
  DISCH_TAC THEN
  USE_THEN "SH" STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(ms:(byte list)list = [])` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ms:(byte list)list`)) THEN
  USE_THEN "K" (fun k -> MP_TAC(SPECL [`m1:byte list`; `m2:byte list`;
      `hrr:tls_server_hello`; `g:int16`] k)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN STRIP_TAC
    THEN
  USE_THEN "ACC" (fun acc -> MP_TAC(MP acc (ASSUME `cc = word 0:int64`))) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ch:tls_client_hello`;
                `g:int16`; `tls_ch_shares ch`] S2N_HCD_OPT_EX_LEGAL) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_has_valid_share]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun h -> DISCH_THEN(fun n -> CONTR_TAC(MP (NOT_ELIM n) h))));;

(* ------------------------------------------------------------------------- *)
(* The first byte of the server name at the exit: for a valid name of the    *)
(* hello it is the first byte of the name (the premise A of the part lemma   *)
(* of the server name).  The callback sets the name only if the first byte   *)
(* at the entry is 0 and keeps a name that is set (K1 and K2 of the closure  *)
(* facts of the K/T chain); a name that is set at the entry is that of the   *)
(* first hello, which the retry hello repeats.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_GETNAME_NIL = prove
 (`s2n_get_server_name_gcc13_O2 [] = NONE`,
  REWRITE_TAC[s2n_get_server_name_gcc13_O2; tls_get_uint; tls_get_bytes;
              LENGTH; tls_bind] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COND_CLAUSES; tls_bind]);;

let S2N_HCD_GETNAME_NE = prove
 (`!d h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) ==> ~(d = [])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `d:byte list = []` THEN
  ASM_REWRITE_TAC[S2N_HCD_GETNAME_NIL; option_DISTINCT]);;

(* the logic of the name at the entry: the byte of the entry is the first    *)
(* byte of the first host name of the data of the extension of the new hello *)
let S2N_HCD_SNI_NM0 = prove
 (`!(b0:byte) (chs0:bool) (ch:tls_client_hello)
    (mch:tls_client_hello option).
    (chs0 ==> b0 = word 0) /\
    (~chs0 ==> ~(b0 = word 0)
       ==> tls_opt_all
            (\chx. ?dx h r. tls_ch_ext chx (word 0) = SOME dx /\
                            s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                            ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h) mch) /\
    (!ch1 d2. mch = SOME ch1 /\ tls_ch_ext ch1 (word 0) = SOME d2 /\
              ~(d2 = [])
              ==> tls_ch_ext ch (word 0) = SOME d2)
    ==> ~(b0 = word 0)
        ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                     s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                     ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `mch:tls_client_hello option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:tls_client_hello` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(BETA_RULE o
    REWRITE_RULE[tls_opt_all; option_DISTINCT; option_INJ]) THENL
   [ASM_MESON_TAC[];
    SUBGOAL_THEN
     `?dx h r. tls_ch_ext c (word 0) = SOME dx /\
               s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
               ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h`
     MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `dx:byte list` (X_CHOOSE_THEN `h:byte list`
      (X_CHOOSE_THEN `r:byte list` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`dx:byte list`; `h:byte list`; `r:byte list`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(dx:byte list = [])` ASSUME_TAC THENL
     [MP_TAC(SPECL [`dx:byte list`; `h:byte list`; `r:byte list`]
        S2N_HCD_GETNAME_NE) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let S2N_HCD_KT_IANA4 = prove
 (`S2N_KT_IANA 4 = (word 0:int16)`,
  REWRITE_TAC[S2N_KT_IANA] THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[]);;

let S2N_HCD_ELP1_LT = prove
 (`!c k. s2n_elp_bytes_gcc13_O2 c k 1 < 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  MP_TAC(SPECL [`c DIV 2 EXP (8 * k)`; `2 EXP (8 * 1)`] MOD_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCD_SNI_A = prove
 (`!(x:num) (y:num) (b0:byte) (dd:byte list) (pres:bool)
    (ch:tls_client_hello).
    x < 256 /\ word x = b0 /\
    (~(b0 = word 0)
     ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                  s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h) /\
    (pres <=> ~(tls_ch_ext ch (word 0) = NONE)) /\
    (!dx. tls_ch_ext ch (word 0) = SOME dx ==> dd = dx) /\
    (!h r. pres /\ s2n_get_server_name_gcc13_O2 dd = SOME(h,r) /\
           ~(h = []) /\ LENGTH h < 256 /\ x = 0
           ==> word y:byte = HD h) /\
    (~(x = 0) ==> y = x)
    ==> !h r. pres /\ s2n_get_server_name_gcc13_O2 dd = SOME(h,r) /\
              ~(h = []) /\ LENGTH h < 256
              ==> word y:byte = HD h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LT")
   (CONJUNCTS_THEN2 (LABEL_TAC "W")
   (CONJUNCTS_THEN2 (LABEL_TAC "NM")
   (CONJUNCTS_THEN2 (LABEL_TAC "PR")
   (CONJUNCTS_THEN2 (LABEL_TAC "DD")
   (CONJUNCTS_THEN2 (LABEL_TAC "K1") (LABEL_TAC "K2"))))))) THEN
  MAP_EVERY X_GEN_TAC [`h:byte list`; `r:byte list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P")
   (CONJUNCTS_THEN2 (LABEL_TAC "SN")
   (CONJUNCTS_THEN2 (LABEL_TAC "HNE") (LABEL_TAC "HL")))) THEN
  ASM_CASES_TAC `x = 0` THENL
   [USE_THEN "K1" (fun k1 ->
      USE_THEN "P" (fun p -> USE_THEN "SN" (fun sn ->
      USE_THEN "HNE" (fun hne -> USE_THEN "HL" (fun hl ->
        ACCEPT_TAC(MP (SPECL [`h:byte list`; `r:byte list`] k1)
          (end_itlist CONJ [p; sn; hne; hl; ASSUME `x = 0`])))))));
    ALL_TAC] THEN
  SUBGOAL_THEN `y:num = x` ASSUME_TAC THENL
   [USE_THEN "K2" (fun k2 -> ACCEPT_TAC(MP k2 (ASSUME `~(x = 0)`)));
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b0:byte = word 0)` ASSUME_TAC THENL
   [USE_THEN "W" (fun w -> REWRITE_TAC[SYM w]) THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8; VAL_WORD_0] THEN
    SUBGOAL_THEN `x MOD 2 EXP 8 = x` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN USE_THEN "LT" (fun l -> MP_TAC l) THEN
      ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "NM" (fun nm -> MP_TAC(MP nm (ASSUME `~(b0:byte = word 0)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `dx:byte list` (X_CHOOSE_THEN `h':byte list`
    (X_CHOOSE_THEN `r':byte list`
     (CONJUNCTS_THEN2 (LABEL_TAC "EX1")
      (CONJUNCTS_THEN2 (LABEL_TAC "E1")
       (CONJUNCTS_THEN2 (LABEL_TAC "HNE2")
        (CONJUNCTS_THEN2 (LABEL_TAC "HL2") (LABEL_TAC "B0H")))))))) THEN
  USE_THEN "DD" (fun dd -> USE_THEN "EX1" (fun ex1 ->
    ASSUME_TAC(MP (SPEC `dx:byte list` dd) ex1))) THEN
  SUBGOAL_THEN `h':byte list = h` ASSUME_TAC THENL
   [USE_THEN "SN" (fun sn -> USE_THEN "E1" (fun e1 ->
      FIRST_ASSUM(fun d0 ->
        if concl d0 = `dd:byte list = dx` then
          (let e = TRANS (SYM e1)
             (TRANS (AP_TERM `s2n_get_server_name_gcc13_O2` (SYM d0)) sn) in
           MP_TAC(REWRITE_RULE[option_INJ; PAIR_EQ] e) THEN
           STRIP_TAC THEN ASM_REWRITE_TAC[])
        else NO_TAC)));
    ALL_TAC] THEN
  USE_THEN "W" (fun w -> USE_THEN "B0H" (fun bh ->
    FIRST_X_ASSUM(fun hh -> if concl hh = `h':byte list = h` then
      (FIRST_X_ASSUM(fun yx -> if concl yx = `y:num = x` then
        ACCEPT_TAC(TRANS (AP_TERM `word:num->byte` yx)
                     (TRANS w (TRANS bh (AP_TERM `HD:byte list->byte` hh))))
       else NO_TAC))
     else NO_TAC))));;

let S2N_HCD_SNI_A2 = prove
 (`!(l:byte list) (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
    (hcm:byte list) (hes:tls_exts option) (hrest:byte list) (n:num)
    (iana:num->int16) (resp:num->byte) (minv:num->int16) (pt:num)
    (ccx:num) (ccp:num) (b0:byte).
    s2n_get_client_hello_gcc13_O2 l =
      SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
    S2N_KT_STATIC n iana resp minv /\
    (!j. j < 20
         ==> (S2N_KT_PRES pt j <=>
              ~(tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
                           (S2N_KT_IANA j) = NONE))) /\
    word(s2n_elp_bytes_gcc13_O2 ccx 2128 1):byte = b0 /\
    (~(b0 = word 0)
     ==> ?dx h r. tls_ch_ext
                    (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
                    (word 0) = SOME dx /\
                  s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h) /\
    (!h r. S2N_KT_PRES pt 4 /\
           s2n_get_server_name_gcc13_O2
             (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                            (iana 4)) = SOME(h,r) /\
           ~(h = []) /\ LENGTH h < 256 /\
           s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0
           ==> word(s2n_elp_bytes_gcc13_O2 ccp 2128 1):byte = HD h) /\
    (~(s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0)
     ==> s2n_elp_bytes_gcc13_O2 ccp 2128 1 = s2n_elp_bytes_gcc13_O2 ccx 2128 1)
    ==> !h r. S2N_KT_PRES pt 4 /\
              s2n_get_server_name_gcc13_O2
                (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                               (iana 4)) = SOME(h,r) /\
              ~(h = []) /\ LENGTH h < 256
              ==> word(s2n_elp_bytes_gcc13_O2 ccp 2128 1):byte = HD h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "DEC")
   (CONJUNCTS_THEN2 (LABEL_TAC "ST")
   (CONJUNCTS_THEN2 (LABEL_TAC "IFF")
   (CONJUNCTS_THEN2 (LABEL_TAC "W")
   (CONJUNCTS_THEN2 (LABEL_TAC "NM")
   (CONJUNCTS_THEN2 (LABEL_TAC "K1") (LABEL_TAC "K2"))))))) THEN
  SUBGOAL_THEN `(iana:num->int16) 4 = word 0` ASSUME_TAC THENL
   [USE_THEN "ST" (fun st ->
      MP_TAC(REWRITE_RULE[S2N_KT_STATIC] st)) THEN
    DISCH_THEN(MP_TAC o SPEC `4` o CONJUNCT2) THEN
    REWRITE_TAC[S2N_HCD_KT_IANA4] THEN
    DISCH_THEN(fun th -> MP_TAC(MP th (EQT_ELIM(NUM_REDUCE_CONV `4 < 20`))))
      THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `S2N_KT_PRES pt 4 <=>
    ~(tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
                 (word 0) = NONE)` ASSUME_TAC THENL
   [USE_THEN "IFF" (fun iff ->
      MP_TAC(MP (SPEC `4` iff) (EQT_ELIM(NUM_REDUCE_CONV `4 < 20`)))) THEN
    REWRITE_TAC[S2N_HCD_KT_IANA4];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!dx:byte list. tls_ch_ext
       (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) (word 0) = SOME dx
       ==> S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
         ((iana:num->int16) 4) = dx`
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`;
                  `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                  `hes:tls_exts option`; `hrest:byte list`; `dx:byte list`;
                  `(iana:num->int16) 4`] S2N_HCD_EXTD_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s2n_elp_bytes_gcc13_O2 ccx 2128 1`;
                `s2n_elp_bytes_gcc13_O2 ccp 2128 1`; `b0:byte`;
                `S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                  ((iana:num->int16) 4)`;
                `S2N_KT_PRES pt 4`;
                `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)`]
               S2N_HCD_SNI_A) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[S2N_HCD_ELP1_LT];
      FIRST_ASSUM(fun th -> if concl th = `word(s2n_elp_bytes_gcc13_O2 ccx 2128
        1):byte = b0` then ACCEPT_TAC th else NO_TAC);
      USE_THEN "NM" ACCEPT_TAC;
      FIRST_ASSUM(fun th -> if is_iff(concl th) && lhs(concl th) = `S2N_KT_PRES
        pt 4` then ACCEPT_TAC th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_forall(concl th) && (try
        is_imp(snd(dest_forall(concl th))) &&
        fst(dest_const(fst(strip_comb(lhs(snd(dest_imp(snd(dest_forall(concl
        th)))))))))= "S2N_CHV2_EXTD" with _ -> false) then ACCEPT_TAC th else
        NO_TAC);
      USE_THEN "K1" ACCEPT_TAC;
      USE_THEN "K2" ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The message type of an entry of the tables of the state machine is a byte *)
(* (the table of the message types has small constants), so the equation of  *)
(* the message type of the handler contract with that of the entry gives the *)
(* number of the entry.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_SM_MT_LT = prove
 (`!i. tls13_sm_message_type_gcc13_O2 i < 256`,
  GEN_TAC THEN REWRITE_TAC[tls13_sm_message_type_gcc13_O2;
    tls13_sm_entry_gcc13_O2; tls13_sm_types_gcc13_O2; ITLIST] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCD_WORD1_EQ = prove
 (`!X:num. X < 256 /\ word 1:byte = word X ==> X = 1`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:byte->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  SUBGOAL_THEN `X MOD 2 EXP 8 = X` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let hcd_conjuncts_of (th:thm) : thm list =
  let rec go th =
    if is_conj (concl th) then go (CONJUNCT1 th) @ go (CONJUNCT2 th)
    else [th] in
  go th;;

let hcd_pool (ths:thm list) : thm list = flat (map hcd_conjuncts_of ths);;

(* the names of the constants and the variables of a term: a pattern can
   only match a fact that has all its constants and its fixed variables *)
let hcd_collect (tbl:(string,unit)Hashtbl.t) (tm:term) : unit =
  let rec col tm =
    match tm with
      Const(n,_) -> Hashtbl.replace tbl n ()
    | Var(n,_) -> Hashtbl.replace tbl ("v:" ^ n) ()
    | Comb(a,b) -> col a; col b
    | Abs(_,b) -> col b in
  col tm;;

let hcd_needed (consts:term list) (tm:term) : string list =
  let names = ref [] in
  let rec col tm =
    match tm with
      Const(n,_) -> if not (mem n !names) then names := n :: !names
    | Var(_,_) -> ()
    | Comb(a,b) -> col a; col b
    | Abs(_,b) -> col b in
  col tm;
  List.iter (fun v ->
    if mem v consts then
      (let (n,_) = dest_var v in
       if not (mem ("v:" ^ n) !names) then names := ("v:" ^ n) :: !names))
    (frees tm);
  !names;;

(* development aid: a conjunct without a fact in the pool that has no variable
   of the lemma left can be accepted as an assumed theorem (logged); the
   final proof never sets the flag *)
let hcd_oracle = ref false;;
(* set by the delivered proof: no gap of the development is accepted *)
let hcd_final = ref false;;

(* facts added to the pool of the chain (empty in the delivery) *)
let hcd_extra_facts : thm list ref = ref [];;
(* derivations of conjuncts from the facts of the pool, tried before the
   conjunct is accepted by the oracle (set by the caller of the matcher) *)
let hcd_plugin : (term -> thm option) ref = ref (fun _ -> None);;
let hcd_oracle_log : term list ref = ref [];;
let hcd_oracle_facts : thm list ref = ref [];;

(* ------------------------------------------------------------------------- *)
(* The matcher with dynamic ordering: at each step the conjunct of the       *)
(* antecedent with the fewest alternatives (facts of the pool that match it, *)
(* or the special forms) is matched first; a conjunct without alternative    *)
(* fails the search at once.  The facts are filtered by the names of the     *)
(* constants and the fixed variables of the conjunct before the matching.   *)
(* ------------------------------------------------------------------------- *)

let hcd_match_inst (th:thm) (pool:thm list) : thm =
  let (vs,_) = strip_forall (concl th) in
  let vs' = map (fun v -> let (n,ty) = dest_var v in
                          mk_var("hq_" ^ n,ty)) vs in
  let th1 = SPECL vs' th in
  let consts = subtract (freesl (map concl pool)) vs' in
  let spool = map (fun f ->
    let tbl = Hashtbl.create 64 in hcd_collect tbl (concl f); (f,tbl)) pool in
  let n = length (conjuncts (fst(dest_imp(concl th1)))) in
  let has_elp t = can (find_term (fun u -> is_const u &&
        fst(dest_const u) = "s2n_elp_bytes_gcc13_O2" ||
        is_var u && fst(dest_var u) = "s0")) t in
  let gdefs = filter (fun f -> let c = concl f in is_eq c &&
      is_var (rand c) && not (is_var (lhs c)) && not (is_abs (lhs c)) &&
      hcd_size (lhs c) < 150 && has_elp (lhs c) &&
      not (free_in (rand c) (lhs c))) pool in
  let gdef_vars = map (fun f -> rand (concl f)) gdefs in
  let hqfree t = exists (fun v -> free_in v t) vs' in
  (* an equation of which one side is determined and the other is a pattern
     that is not a bare variable: it holds by reflexivity *)
  let refl c =
    if not (is_eq c) then None else
    let (l,r) = dest_eq c in
    let try_side pat target =
      if is_var pat || hqfree target then None else
      (match (try Some (term_match consts pat target) with Failure _ -> None)
       with
         Some inst ->
           let c' = instantiate inst c in
           if is_eq c' && aconv (lhs c') (rhs c')
           then Some (inst,REFL (lhs c')) else None
       | None -> None) in
    if not (hqfree l) && not (hqfree r) then
      (if aconv l r then Some (([],[],[]),REFL l) else None)
    else if not (hqfree l) then try_side r l
    else if not (hqfree r) then try_side l r
    else None in
  (* a definition x = t of a bare variable x of the lemma by a determined t *)
  let defn c =
    if not (is_eq c) then None else
    let (l,r) = dest_eq c in
    if is_var l && mem l vs' && not (hqfree r) then
      Some (([],[r,l],[]), REFL r)
    else if is_var r && mem r vs' && not (hqfree l) then
      Some (([],[l,r],[]), REFL l)
    else None in
  (* a bound  val x < 2 EXP n  (or its numeral) of a word of n bits *)
  let bound c =
    if not (is_binop `(<):num->num->bool` c) then None else
    let l = lhand c and r = rand c in
    if not (is_comb l && (try fst(dest_const(rator l)) = "val"
                          with _ -> false))
    then None else
    let x = rand l in
    if hqfree x || hqfree r then None else
    let th = try Some (REWRITE_RULE[DIMINDEX_32; DIMINDEX_64; DIMINDEX_8;
                                     DIMINDEX_16]
                         (ISPEC x VAL_BOUND)) with Failure _ -> None in
    (match th with
       Some th ->
         if aconv (concl th) c then Some th else
         (try let th' = CONV_RULE (RAND_CONV NUM_REDUCE_CONV) th in
              if aconv (concl th') c then Some th' else None
          with Failure _ -> None)
     | None -> None) in
  (* a quantified conjunct  !i. G ==> A1 /\ .. /\ Ak  whose equations are
     given by function equations (\x. L) = g of the pool *)
  let lam_eqs = filter (fun f -> let c' = concl f in is_eq c' &&
                         is_abs (lhs c') && not (is_abs (rhs c'))) pool in
  let funopt c =
    try
      if not (is_forall c) then None else
      let (iv,body) = dest_forall c in
      if not (is_imp body) then None else
      let (guard,cn) = dest_imp body in
      let eqs = conjuncts cn in
      if not (forall is_eq eqs) then None else
      if lam_eqs = [] then None else
      let inst = ref ([],[],[]) in
      let proofs = ref [] in
      List.iter (fun e ->
        let (l,r) = dest_eq e in
        let l' = instantiate !inst l and r' = instantiate !inst r in
        let (g,args) = strip_comb r' in
        if args <> [iv] then failwith "fun_option: rhs not g i" else
        let (found,gg) = tryfind (fun f ->
          let (lam,gg) = dest_eq (concl f) in
          let lb = rand (concl (BETA_CONV (mk_comb(lam,iv)))) in
          if not (aconv lb l') then failwith "nomatch" else
          if is_var g && mem g vs' then (f,gg)
          else if aconv g gg then (f,gg) else failwith "nomatch2") lam_eqs in
        (if is_var g && mem g vs' then
           (let (a,b,cc) = !inst in inst := (a,(gg,g)::b,cc)));
        let th = CONV_RULE (LAND_CONV BETA_CONV) (AP_THM found iv) in
        proofs := !proofs @ [th]) eqs;
      let guard' = instantiate !inst guard in
      let res = GEN iv (DISCH guard' (end_itlist CONJ !proofs)) in
      let c' = instantiate !inst c in
      if aconv (concl res) c' then Some (!inst,res) else None
    with Failure _ -> None in
  (* the variants (ghost variables replaced by their definitions) *)
  let variants c =
    let cT =
      (try
         let fvc = frees c in
         if not (exists (fun v -> mem v gdef_vars) fvc) then None else
         let eqs = filter (fun f -> mem (rand (concl f)) fvc) gdefs in
         if eqs = [] then None else
         let th = PURE_REWRITE_CONV (map SYM eqs) c in
         Some (rand (concl th), eqs)
       with Failure _ -> None) in
    let cV =
      (try
         if not (has_elp c) then None else
         let eqs = filter (fun f ->
           let t = lhs (concl f) in
           can (find_term (fun u -> aconv u t)) c) gdefs in
         if eqs = [] then None else
         let th = PURE_REWRITE_CONV eqs c in
         Some (rand (concl th), eqs)
       with Failure _ -> None) in
    (cT,cV) in
  let variant_match c (cT,cV) f =
    let try_variant (cv,rw) =
      match (try Some (term_match consts cv (concl f))
             with Failure _ -> None) with
        Some inst ->
          (try
             let f' = rw f in
             if aconv (concl f') (instantiate inst c) then Some (inst,f')
             else None
           with Failure _ -> None)
      | None -> None in
    match cT with
      Some (cv,eqs) ->
        (match try_variant (cv, PURE_REWRITE_RULE eqs) with
           Some r -> Some r
         | None ->
             (match cV with
                Some (cv2,eqs2) ->
                  try_variant (cv2, PURE_REWRITE_RULE (map SYM eqs2))
              | None -> None))
    | None ->
        (match cV with
           Some (cv2,eqs2) ->
             try_variant (cv2, PURE_REWRITE_RULE (map SYM eqs2))
         | None -> None) in
  let fold_variant c =
    (try
       let th = DEPTH_CONV NUM_ADD_CONV c in
       if aconv (rand (concl th)) c then None else Some th
     with Failure _ -> None) in
  (* the alternatives of a conjunct, at most cap of them *)
  let alts (c:term) (cap:int) =
    let acc = ref [] and cnt = ref 0 in
    let add x = acc := x :: !acc; incr cnt; if !cnt >= cap then raise Exit in
    (try
       (match refl c with
          Some (inst,rf) -> add (inst,rf)
        | None ->
            (match bound c with
               Some bth -> add (([],[],[]),bth)
             | None ->
                 (match funopt c with
                    Some (inst,fth) -> add (inst,fth)
                  | None -> ())));
       let nd = hcd_needed consts c in
       List.iter (fun (f,sg) ->
         if forall (fun nm -> Hashtbl.mem sg nm) nd then
           (match (try Some (term_match consts c (concl f))
                   with Failure _ -> None) with
              Some inst -> add (inst,f)
            | None -> ())) spool;
       (if !hcd_variants then begin
          let vs = variants c in
          (if fst vs <> None || snd vs <> None then
             List.iter (fun f ->
               match variant_match c vs f with
                 Some (inst,f') -> add (inst,f')
               | None -> ()) pool);
          (match fold_variant c with
             None -> ()
           | Some thF ->
               let cF = rand (concl thF) in
               List.iter (fun f ->
                 match (try Some (term_match consts cF (concl f))
                        with Failure _ -> None) with
                   Some inst ->
                     (try
                        let thI = INSTANTIATE inst thF in
                        add (inst, EQ_MP (SYM thI) f)
                      with Failure _ -> ())
                 | None -> ()) pool)
        end);
       (match defn c with
          Some (inst,rf) -> add (inst,rf)
        | None -> ());
       (if !acc = [] && not (hqfree c) then
          (match !hcd_plugin c with
             Some th -> add (([],[],[]),th)
           | None -> ()));
       (if !hcd_oracle && not (hqfree c) then
          (let th = ASSUME c in
           hcd_oracle_facts := th :: !hcd_oracle_facts;
           add (([],[],[]),th)))
     with Exit -> ());
    rev !acc in
  let deepest = ref (-1) and deepest_c = ref `T` in
  let nodes = ref 0 in
  let rec go th_cur remaining facts =
    incr nodes;
    if !nodes > !hcd_node_limit then failwith "hcd_match_inst: node limit" else
    if remaining = [] then (th_cur,facts) else
    let cs = Array.of_list (conjuncts (fst(dest_imp(concl th_cur)))) in
    let best = ref (-1) and bestn = ref max_int in
    let depth = n - length remaining in
    let doomed = ref false in
    (try
       List.iter (fun j ->
         let c = cs.(j) in
         let k = length (alts c 6) in
         if k = 0 then begin
           (* a conjunct that can still get an alternative (a definition or
              a reflexivity once its variables are determined) is blocked;
              the others can never be matched *)
           if not (hqfree c) ||
              not (is_eq c || is_forall c || !hcd_oracle ||
                   is_binop `(<):num->num->bool` c) then begin
             (if depth >= !deepest then (deepest := depth; deepest_c := c));
             doomed := true; raise Exit
           end
         end else if k < !bestn then (best := j; bestn := k)) remaining
     with Exit -> ());
    if !doomed then failwith "hcd_match_inst: no alternative" else
    if !best < 0 && !hcd_oracle then begin
      (* every remaining conjunct is blocked: the first is assumed, with its
         variables left as they are *)
      let j = hd remaining in
      let th = ASSUME cs.(j) in
      hcd_oracle_facts := th :: !hcd_oracle_facts;
      go th_cur (tl remaining) (th::facts)
    end else
    if !best < 0 then begin
      (let c = cs.(hd remaining) in
       if depth >= !deepest then (deepest := depth; deepest_c := c));
      failwith "hcd_match_inst: blocked"
    end else
    let j = !best in
    let c = cs.(j) in
    let rest = filter (fun x -> x <> j) remaining in
    let rec try_alts l =
      match l with
        [] -> failwith "hcd_match_inst: backtrack"
      | (inst,f)::more ->
          (try go (INSTANTIATE inst th_cur) rest (f::facts)
           with Failure _ -> try_alts more) in
    try_alts (alts c max_int) in
  let (th2,facts) =
    (try go th1 (0--(n-1)) []
     with Failure s ->
       failwith ("hcd_match_inst: no match; deepest conjunct " ^
                 string_of_int !deepest ^ ": " ^
                 hcd_short 300 (string_of_term !deepest_c))) in
  let ant2 = fst(dest_imp(concl th2)) in
  (if !hcd_oracle then
     List.iter (fun f ->
       if List.memq f !hcd_oracle_facts then begin
         Printf.printf "ORACLE: %s\n%!" (hcd_short 300 (string_of_term (concl
           f)));
         hcd_oracle_log := concl f :: !hcd_oracle_log end) facts);
  let rec build tm =
    if is_conj tm then CONJ (build (lhand tm)) (build (rand tm))
    else find (fun f -> aconv (concl f) tm) facts in
  let cj = build ant2 in
  let res = MP th2 cj in
  let left = filter (fun v -> free_in v (concl res)) vs' in
  GENL left res;;

let hcd_match_tac (th:thm) : tactic =
  fun (asl,w) ->
    ASSUME_TAC (hcd_match_inst th (hcd_pool (map snd asl))) (asl,w);;

(* the remaining variables of an instance: from the fact  P args s  (P is the
   predicate of the discharge of the chain at the entry state) *)
let hcd_inst_from_head (hd_name:string) (th:thm) (pool:thm list) : thm =
  let th1 = SPEC_ALL th in
  let is_head t =
    let (h,_) = strip_comb t in is_const h && fst(dest_const h) = hd_name in
  let pat = find_term (fun t -> is_head t && not(is_head (rator t) && false))
    (concl th1) in
  (* the maximal application: take the one with the most arguments *)
  let pats = filter is_head (find_terms is_head (concl th1)) in
  let pat = fst(List.fold_left (fun (b,n) t ->
      let k = length (snd(strip_comb t)) in if k > n then (t,k) else (b,n))
      (pat,0) pats) in
  let consts = freesl (map concl pool) in
  let fact = find (fun f ->
    let (h,args) = strip_comb (concl f) in
    is_const h && fst(dest_const h) = hd_name &&
    length args = length (snd(strip_comb pat)) + 1) pool in
  let inst = term_match consts pat (rator (concl fact)) in
  INSTANTIATE inst th1;;

let rec hcd_prove_conj (pool:thm list) (tm:term) : thm =
  if is_conj tm then
    CONJ (hcd_prove_conj pool (lhand tm)) (hcd_prove_conj pool (rand tm))
  else
    try find (fun f -> aconv (concl f) tm) pool
    with Failure _ ->
      failwith ("hcd_prove_conj: no fact for " ^ hcd_short 300 (string_of_term
        tm));;

(* the instance of the chain at the entry state s0 *)
let hcd_es_inst (asl:(string*thm)list) : thm =
  let pool0 = hcd_pool (map snd asl) in
  let dth = find (fun f -> is_forall (concl f) &&
     (try String.sub (fst(dest_var(fst(dest_forall(concl f))))) 0 3 = "hq_"
       with _ -> false)) pool0 in
  let dis = hcd_inst_from_head "S2N_ESGD_P" dth pool0 in
  let dc = hcd_conjuncts_of dis in
  let fl56_fact = find (fun f -> let c = concl f in is_eq c &&
     (try fst(dest_var(rand c)) = "fl56" with _ -> false)) pool0 in
  let fl56_tm = rand (concl fl56_fact) in
  let nb0 = mk_neg (mk_comb(mk_comb(`bit:num->byte->bool`,`0`),fl56_tm)) in
  let f12 = DISCH nb0 (end_itlist CONJ [el 0 dc; el 1 dc; el 2 dc; el 3 dc]) in
  let pool = pool0 @ dc @ [f12] in
  hcd_match_inst S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    pool;;


(* the instance of the chain, applied at the entry state s0, as the goal of
   the post conversion: the goal  eventually arm (\s'. Q s' /\ C s0 s') s0
   becomes  !s'. Qe s' /\ Ce s0 s' ==> Q s' /\ C s0 s'  *)
let hcd_es_tac : tactic =
  fun (asl,w) ->
    let pool0 = hcd_pool (map snd asl) in
    let es_inst = hcd_es_inst asl in
    let ens0 = SPECL [`ra:int64`; `x19e:int64`; `x20e:int64`; `x29e:int64`]
                     es_inst in
    let ens_s0 = SPEC `s0:armstate` (REWRITE_RULE[ensures] ens0) in
    let pe_ant = fst (dest_imp (concl ens_s0)) in
    let cs = conjuncts pe_ant in
    (* the two implications of the precondition *)
    let c9 = el 9 cs and c10 = el 10 cs in
    let qtm = rator (rator (rand c9)) in
    let anpre = find (fun f -> let c = concl f in is_imp c &&
        (try fst(dest_var(rator(rator(rand c)))) = "Q" with _ -> false)) pool0
          in
    let qvar = rator (rator (rand (concl anpre))) in
    let f9 = INST [qtm,qvar] anpre in
    let pfact = find (fun f -> let (h,_) = strip_comb (concl f) in
        is_const h && fst(dest_const h) = "S2N_ESGD_P") pool0 in
    let f10 = DISCH (lhand c10) pfact in
    let pe = hcd_prove_conj (f9::f10::pool0) pe_ant in
    let ev = MP ens_s0 pe in
    (MP_TAC ev THEN
     MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
     X_GEN_TAC `s':armstate` THEN BETA_TAC) (asl,w);;

let hcd_regeq (pool:thm list) (r:string) : thm =
  let t1 = parse_term ("read " ^ r ^ " (s':armstate)") in
  let t0 = parse_term ("read " ^ r ^ " (s0:armstate)") in
  let f1 = find (fun th -> let c = concl th in is_eq c && aconv (lhs c) t1)
                pool in
  let f0 = find (fun th -> let c = concl th in is_eq c && aconv (lhs c) t0)
                pool in
  TRANS f1 (SYM f0);;

(* diagnostics: the conjuncts of a lemma's antecedent that no fact of the
   pool matches (greedy: the first matching fact is taken) *)
let hcd_flat (s:string) : string =
  let b = Buffer.create (String.length s) in
  let last_space = ref false in
  String.iter (fun c ->
    let c = if c = '\n' then ' ' else c in
    if c = ' ' then (if not !last_space then Buffer.add_char b c;
                     last_space := true)
    else (Buffer.add_char b c; last_space := false)) s;
  Buffer.contents b;;

let hcd_match_diag (th:thm) (pool:thm list) : string list =
  let (vs,_) = strip_forall (concl th) in
  let vs' = map (fun v -> let (n,ty) = dest_var v in
                          mk_var("hq_" ^ n,ty)) vs in
  let th1 = SPECL vs' th in
  let consts = subtract (freesl (map concl pool)) vs' in
  let cs = conjuncts (fst(dest_imp(concl th1))) in
  let n = length cs in
  let missing = ref [] in
  let cur = ref th1 in
  for i = 0 to n - 1 do
    let c = el i (conjuncts (fst(dest_imp(concl !cur)))) in
    let hqfree t = exists (fun v -> free_in v t) vs' in
    let defn =
      if is_eq c then
        (let (l,r) = dest_eq c in
         if is_var l && mem l vs' && not (hqfree r) then Some ([],[r,l],[])
         else if is_var r && mem r vs' && not (hqfree l) then Some
           ([],[l,r],[])
         else None)
      else None in
    let found = ref false in
    (if is_eq c && not (hqfree (lhs c)) && not (hqfree (rhs c)) &&
        aconv (lhs c) (rhs c) then found := true);
    (* an equation with one side determined and the other a pattern that
       matches it: reflexivity *)
    (if not !found && is_eq c then
       (let (l,r) = dest_eq c in
        let try_side pat target =
          if is_var pat || hqfree target then false else
          (match (try Some (term_match consts pat target)
                  with Failure _ -> None) with
             Some inst ->
               let c' = instantiate inst c in
               if is_eq c' && aconv (lhs c') (rhs c')
               then (cur := INSTANTIATE inst !cur; true) else false
           | None -> false) in
        if not (hqfree l) then found := try_side r l
        else if not (hqfree r) then found := try_side l r));
    (if not !found then
       (try
          List.iter (fun f ->
            match (try Some (term_match consts c (concl f))
                   with Failure _ -> None) with
              Some inst -> (cur := INSTANTIATE inst !cur; found := true;
                            raise Exit)
            | None -> ()) pool
        with Exit -> ()));
    (if not !found then
       (match defn with
          Some inst -> (cur := INSTANTIATE inst !cur; found := true)
        | None -> ()));
    if not !found then
      missing := (string_of_int i ^ ": " ^
                  hcd_short 900 (hcd_flat (string_of_term c))) :: !missing
  done;
  rev !missing;;

(* ------------------------------------------------------------------------- *)
(* The facts of the entry state that the frame and the heap need: the        *)
(* environment, the pending invariant and its internal part unfolded, and    *)
(* the blocks of the heap that follow from them.                             *)
(* ------------------------------------------------------------------------- *)

let hcd_fnd (name:string) (p:thm list) : thm =
  find (fun th -> hcd_head_is name th) p;;

let hcd_entry_pool (asl:(string*thm)list) : thm list =
  let pool0 = hcd_pool (map snd asl) in
  let env = hcd_fnd "s2n_srv_env_hyp" pool0 in
  let envc = hcd_pool (map (REWRITE_RULE[s2n_srv_env_lib; s2n_srv_env_stack])
               (hcd_pool [REWRITE_RULE[s2n_srv_env_hyp] env])) in
  let afc = hcd_pool [REWRITE_RULE[s2n_srv_apart_fixed]
                        (hcd_fnd "s2n_srv_apart_fixed" envc)] in
  let afc = flat (map (fun th -> if hcd_head_is "ALLPAIRS" th
                         then hcd_pool [REWRITE_RULE[ALLPAIRS] th] else [th])
                      afc) in
  let astc = hcd_pool [REWRITE_RULE[s2n_srv_apart_stack]
                         (hcd_fnd "s2n_srv_apart_stack" envc)] in
  let inv = hcd_fnd "s2n_srv_inv_pend_in" pool0 in
  let invc = hcd_pool [REWRITE_RULE[s2n_srv_inv_pend_in] inv] in
  let corec = hcd_pool [REWRITE_RULE[s2n_srv_int_core]
                          (hcd_fnd "s2n_srv_int_core" invc)] in
  pool0 @ envc @ afc @ astc @ invc @ corec;;

(* derived facts: the blocks of the connection, the configuration and the    *)
(* crypto parameters are live and in regions; the carved regions too         *)
let hcd_entry_derived (pool1:thm list) : thm list =
  let model = find (fun th -> hcd_head_is "allocator_model" th &&
                      is_var (hd(snd(strip_comb(concl th))))) pool1 in
  let margs = snd(strip_comb (concl model)) in
  let regions0 = el 0 margs in
  let hrepr = find (fun th ->
    let (h,args) = strip_comb (concl th) in
    is_var h && fst(dest_var h) = "heap_repr0" && length args = 2 &&
    el 1 args = `s0:armstate`) pool1 in
  let hh = rand(rator(concl hrepr)) and s0 = rand(concl hrepr) in
  let hfc = hcd_conjuncts_of (hcd_match_inst S2N_HCD_HEAP_FACTS pool1) in
  let memconn = el 0 hfc and memsec = el 1 hfc in
  let cfgm0 = hcd_match_inst S2N_HCD_INT_HEAP_CONFIG pool1 in
  let cfgrd = lhand(rand(rator(concl cfgm0))) in
  let cfgeq = find (fun th -> let c = concl th in is_eq c &&
                              aconv (lhs c) cfgrd) pool1 in
  let memcfg = REWRITE_RULE[cfgeq] cfgm0 in
  let liveex memf =
    let (b,n) = dest_pair (rand(rator(concl memf))) in
    MP (SPECL (margs @ [hh; s0; b; n]) S2N_HCD_LIVE_EX)
       (CONJ model (CONJ hrepr memf)) in
  let exconn = liveex memconn in
  let exsec952 = liveex memsec in
  let (sec,_) = dest_pair (rand(rator(concl memsec))) in
  let cont = MP (SPECL [sec; `8`; `952`] S2N_HCD_CONTAINED_PREFIX)
                (EQT_ELIM(NUM_REDUCE_CONV `8 <= 952`)) in
  let exsec8 = MP (ISPECL [mk_pair(sec,`952`); mk_pair(sec,`8`); regions0]
                     S2N_HCD_EX_MONO) (CONJ exsec952 cont) in
  let afz = find (fun th -> aconv (concl th)
     (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
         `nonoverlapping (word 0:int64,4096)`),regions0))) pool1 in
  let zero1 = MP (ISPECL [`(word 0:int64,1)`; `(word 0:int64,4096)`; regions0]
                    S2N_HCD_ALL_SUB) (CONJ S2N_HCD_P0_SUB afz) in
  let carvedex = hcd_match_inst S2N_HCH_REGIONS_EX
                   [model; zero1; hrepr; memconn; memcfg] in
  [model; hrepr; memconn; memsec; memcfg; exconn; exsec8; zero1; carvedex];;

(* ------------------------------------------------------------------------- *)
(* Instances of the hypotheses of the chain that quantify over the witnesses *)
(* of the post (the K/T hypothesis of s2n_client_hello_recv_gen_spec.ml):
   dig *)
(* into the conjuncts that mention a constant, instantiating the quantified *)
(* variables by matching the antecedents with the facts of the pool. *)
(* ------------------------------------------------------------------------- *)

let hcd_mentions (name:string) (tm:term) : bool =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;

let rec hcd_dig (name:string) (pool:thm list) (th:thm) : thm list =
  let c = concl th in
  if is_conj c then
    flat (map (fun t -> if hcd_mentions name (concl t) then hcd_dig name pool t
                        else []) (hcd_conjuncts_of th))
  else if is_forall c || is_imp c then
    (try hcd_dig name pool (hcd_match_inst th pool)
     with Failure _ -> [])
  else [th];;
(* all the leaves of the instances of a hypothesis that quantifies over the  *)
(* witnesses of the post: an implication or quantifier that cannot be        *)
(* instantiated from the pool stays as it is *)
let rec hcd_dig_all (pool:thm list) (th:thm) : thm list =
  let c = concl th in
  if is_conj c then flat (map (hcd_dig_all pool) (hcd_conjuncts_of th))
  else if is_forall c || is_imp c then
    (match (try Some (hcd_match_inst th pool) with Failure _ -> None) with
       Some th' -> hcd_dig_all pool th'
     | None -> [th])
  else [th];;
(* the facts of the pool that can be the first antecedent conjunct of th *)
let hcd_first_candidates (th:thm) (pool:thm list) : thm list =
  let (vs,_) = strip_forall (concl th) in
  let vs' = map (fun v -> let (n,ty) = dest_var v in
                          mk_var("hq_" ^ n,ty)) vs in
  let th1 = SPECL vs' th in
  let pat = hd (conjuncts (fst (dest_imp (concl th1)))) in
  let consts = subtract (freesl (map concl pool)) vs' in
  filter (fun f -> can (term_match consts pat) (concl f)) pool;;

(* the instances of a K/T style hypothesis, one set of leaves for each fact *)
(* that matches its first antecedent conjunct                              *)
let hcd_dig_sets (pool:thm list) (th:thm) : thm list list =
  let cands = hcd_first_candidates th pool in
  let others = subtract pool cands in
  filter (fun l -> not (l = [th]))
    (map (fun c -> hcd_dig_all (c :: others) th) cands);;

(* the pool of the entry state, normalised: the trace has no events in      *)
(* flight at the entry (tls_g_fl g = []), so the messages are those of the   *)
(* trace                                                                     *)
let hcd_entry_pool2 (asl:(string*thm)list) : thm list =
  let pool0 = hcd_pool (map snd asl) in
  let env = hcd_fnd "s2n_srv_env_hyp" pool0 in
  let envc = hcd_pool (map (REWRITE_RULE[s2n_srv_env_lib; s2n_srv_env_stack])
               (hcd_pool [REWRITE_RULE[s2n_srv_env_hyp] env])) in
  let afc = hcd_pool [REWRITE_RULE[s2n_srv_apart_fixed; ALLPAIRS; ALL]
                        (hcd_fnd "s2n_srv_apart_fixed" envc)] in
  let astc = hcd_pool [REWRITE_RULE[s2n_srv_apart_stack; ALL_APPEND; ALL]
                         (hcd_fnd "s2n_srv_apart_stack" envc)] in
  let inv = hcd_fnd "s2n_srv_inv_pend_in" pool0 in
  let invc = hcd_pool [REWRITE_RULE[s2n_srv_inv_pend_in] inv] in
  let flnil = find (fun th -> let c = concl th in is_eq c &&
      (try fst(dest_const(fst(strip_comb(lhs c)))) = "tls_g_fl" with _ ->
        false))
      invc in
  let norm = REWRITE_RULE[flnil; APPEND_NIL] in
  let corec = hcd_pool [norm (REWRITE_RULE[s2n_srv_int_core]
                          (hcd_fnd "s2n_srv_int_core" invc))] in
  let memc = hcd_pool [REWRITE_RULE[s2n_srv_mem_in]
                         (hcd_fnd "s2n_srv_mem_in" invc)] in
  pool0 @ envc @ afc @ astc @ invc @ corec @ memc;;

let hcd_bundle (asl:(string*thm)list) : thm list * thm =
  let pool1 = hcd_entry_pool2 asl in
  let d = hcd_entry_derived pool1 in
  let pool2 = pool1 @ d @ hcd_sym_eq "config" pool1 @ hcd_sym_eq "sec" pool1 in
  let lf = hcd_conjuncts_of (hcd_match_inst S2N_HCD_LIVE_FACTS pool2) in
  let carve = hcd_conjuncts_of (hcd_match_inst S2N_HCH_CARVE (pool2 @ lf)) in
  let pool3 = pool2 @ lf @ carve in
  let ea = hcd_conjuncts_of (hcd_match_inst S2N_HCP_ENTRY_APART pool3) in
  let ne = find (fun th -> let c = concl th in is_imp c &&
                   (try is_neg (lhand c) with _ -> false)) ea in
  let rawdisj = MP (SPECL [`read (memory :> bytes64 (word_add (conn:int64)
    (word 2752))) (s0:armstate)`;
                           `val (read (memory :> bytes32 (word_add (conn:int64)
                             (word 2760))) (s0:armstate))`]
                      S2N_HCD_NULL_OR_SIZE) ne in
  let pool4 = pool3 @ ea @ [rawdisj] in
  let entry = hcd_match_inst S2N_HCD_ENTRY pool4 in
  (pool4 @ [entry], entry);;

let hcd_cond_disj (pool:thm list) : thm list =
  let is_cond_eq th =
    let c = concl th in
    is_eq c && is_cond (rand c) && type_of (lhs c) = `:num` in
  map (fun th ->
    let c = concl th in
    let (b,(y,z)) = dest_cond (rand c) in
    MP (ISPECL [lhs c; b; y; z] S2N_HCD_COND_DISJ) th)
   (filter is_cond_eq pool);;

(* everything the kept parts need from the post of the chain: the bundles    *)
(* ENTRY and EXIT at the entry state, the heap at the exit                   *)
let hcd_exit (asl:(string*thm)list) : thm list =
  let (bpool,entry) = hcd_bundle asl in
  let hvs = filter (fun th -> let c = concl th in is_forall c &&
      (try fst(dest_var(fst(dest_forall c))) = "hv" with _ -> false)) bpool in
  let sets = flat (flat (map (fun th ->
      try hcd_dig_sets bpool th with Failure _ -> []) hvs)) in
  let parsed = filter (hcd_head_is "S2N_CHV2_PARSED") (bpool @ sets) in
  let pool5 = bpool @ sets @ hcd_cond_disj (bpool @ sets) @
              hcd_pool (map (REWRITE_RULE[S2N_CHV2_PARSED]) parsed) in
  let syms = map SYM (filter (fun th -> let c = concl th in is_eq c &&
      is_var (rand c) && not (is_var (lhs c)) &&
      (try fst(dest_const(fst(strip_comb(lhs c)))) = "s2n_elp_bytes_gcc13_O2"
       with _ -> false)) pool5) in
  let pool5 = pool5 @ syms in
  let agree = hcd_match_inst S2N_HCD_AGREE_LIT pool5 in
  let blk = hcd_match_inst S2N_HCD_BLOCKS_KEPT_OF2 pool5 in
  let regs = map (hcd_regeq pool5) ["X19"; "X20"; "X29"; "X30"; "SP"] in
  let frameA = hcd_match_inst S2N_HCD_FRAME_A (pool5 @ regs) in
  let ff = MATCH_MP S2N_HCK_FRAME_FACT frameA in
  let exit = hcd_match_inst S2N_HCD_EXIT_OF (pool5 @ [agree; blk; ff]) in
  let ex = hcd_conjuncts_of
             (hcd_match_inst (REWRITE_RULE[S2N_HCH_BLOCKS_OF] S2N_HCH_EXIT)
               pool5) in
  let heap1 = hcd_match_inst S2N_HCD_HEAP1_OF (pool5 @ ex) in
  pool5 @ [agree; blk; frameA; ff; exit] @ ex @ [heap1];;

(* the decoders of AWS-LC's region at the two memories *)
let hcd_ko_facts (pool:thm list) : thm list =
  let eq0 = find (fun th -> let c = concl th in is_eq c &&
      aconv (lhs c) `read (memory :> bytes (ka:int64,kl:num)) (s0:armstate)`)
      pool in
  let m0 = rand(concl eq0) in
  let eq1s = filter (fun th -> let c = concl th in is_eq c &&
      aconv (lhs c) `read (memory :> bytes (ka:int64,kl:num)) (s':armstate)`)
      pool in
  let (eq1,koeq) = tryfind (fun eq1 ->
    let m1 = rand(concl eq1) in
    (eq1, find (fun th -> let c = concl th in is_eq c &&
      (try fst(dest_const(fst(strip_comb(lhs c)))) = "S2N_HSL_CH_KO" &&
           rand(lhs c) = m1 && rand(rand c) = m0 with _ -> false)) pool))
    eq1s in
  let m1 = rand(concl eq1) in
  let kk = hcd_conjuncts_of (hcd_match_inst S2N_HSL_CH_KO_KEEP [koeq]) in
  map (REWRITE_RULE[GSYM eq1; GSYM eq0]) kk;;

let hcd_certs_length (pool:thm list) : thm =
  let cr = hcd_fnd "s2n_cfg_rel" pool in
  let cru = hcd_pool [REWRITE_RULE[s2n_cfg_rel; LET_DEF; LET_END_DEF] cr] in
  let ce = find (fun th -> hcd_head_is "s2n_certs_rel" th) cru in
  MATCH_MP S2N_HCD_CERTS_REL_LENGTH ce;;

let hcd_kept_names =
  [S2N_HCK_ENV; S2N_HCK_CB; S2N_HCK_PENDING_IN_H; S2N_HCK_CFG_REL; S2N_HCK_OUT;
   S2N_HCK_REL_REC; S2N_HCK_SECRETS; S2N_HCK_AEAD; S2N_HCK_MAP; S2N_HCK_HEAP;
   S2N_HCK_INT_HIO; S2N_HCK_KEEPV; S2N_HCK_FOREIGN_SAME];;

let hcd_kept (xpool:thm list) : thm list =
  let ko = hcd_ko_facts xpool in
  let cl = hcd_certs_length xpool in
  let pool = xpool @ ko @ [cl] in
  map (fun th -> hcd_match_inst th pool) hcd_kept_names;;

let hcd_nov_syms (pool:thm list) : thm list =
  map (PURE_ONCE_REWRITE_RULE[S2N_HCD_NOV_SYM])
    (filter (fun th -> let c = concl th in is_comb c &&
        (try fst(dest_const(rator(rator c))) = "nonoverlapping"
         with _ -> false)) pool);;

(* the io region (io,iol) is read the same at the exit as at the entry *)
let hcd_io (pool:thm list) : thm =
  let syms = hcd_nov_syms pool in
  let pool1 = pool @ syms in
  let ok = hcd_match_inst S2N_HCD_CARVES_OK pool1 in
  let zero1 = find (fun th -> aconv (concl th)
      `ALL (nonoverlapping (word 0:int64,1)) regions0`) pool1 in
  let th = SPECL [`io:int64`; `iol:num`; `sp:int64`; `sk:num`; `nw:num`;
                  `conn:int64`; `config:int64`; `sec:int64`; `tlsb:int64`;
                  `ka:int64`; `kl:num`; `regions0:(int64#num)list`]
                 S2N_HCD_APART_WL in
  let apart = hcd_match_inst th (pool1 @ [ok; zero1]) in
  let exit = hcd_fnd "S2N_HCK_EXIT" pool in
  let args = snd(strip_comb(concl exit)) in
  let same = SPECL (args @ [`io:int64`; `iol:num`]) S2N_HCD_IO_SAME in
  MP same (CONJ exit apart);;

(* ------------------------------------------------------------------------- *)
(* More facts for the matching: the ghost equations of the entry state used  *)
(* as rewrites, the sums of numerals folded, the entry parts at the ghost    *)
(* written as its constructor, the shape of the trace and the message.       *)
(* ------------------------------------------------------------------------- *)

let hcd_has_num_sum (tm:term) : bool =
  can (find_term (fun t -> is_binop `(+):num->num->num` t &&
                           is_numeral (lhand t) && is_numeral (rand t))) tm;;


let hcd_fold_nums (th:thm) : thm list =
  if hcd_size (concl th) < 300 && hcd_has_num_sum (concl th) then
    (let th' = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) th in
     if aconv (concl th') (concl th) then [] else [th'])
  else [];;

(* the facts that mention the entry state, rewritten with its ghost values *)
let hcd_ghostify (pool:thm list) : thm list =
  let s0 = `s0:armstate` in
  let geqs = filter (fun th -> let c = concl th in is_eq c &&
      is_var (rand c) && (try rand(lhs c) = s0 with _ -> false)) pool in
  let rw = REWRITE_RULE geqs in
  flat (map (fun th ->
    if mem th geqs || not (free_in s0 (concl th)) then [] else
    (try let th' = rw th in
         if aconv (concl th') (concl th) then [] else [th']
     with Failure _ -> [])) pool);;

(* the entry parts that take the ghost state, with the constructor *)
let hcd_eta (pool:thm list) : thm list =
  let flnil = find (fun th -> aconv (concl th) `tls_g_fl (g:tls_ghost) = []`)
                   pool in
  let eta = MP (SPEC `g:tls_ghost` S2N_HCD_GHOST_ETA) flnil in
  let names = ["s2n_int_misc"; "s2n_int_out"; "s2n_srv_out"] in
  flat (map (fun th ->
    if exists (fun n -> hcd_head_is n th) names then
      [PURE_ONCE_REWRITE_RULE[eta] th] else []) pool);;

(* the symmetric copies of the equations with a variable on the right *)
(* the negated equations the other way round *)
let hcd_nsyms (pool:thm list) : thm list =
  flat (map (fun th ->
    let c = concl th in
    if is_neg c && is_eq (dest_neg c) && hcd_size c < 400 then
      (let (l,r) = dest_eq (dest_neg c) in
       if aconv l r then [] else
       (try [EQ_MP (AP_TERM `(~):bool->bool` (ISPECL [l;r] EQ_SYM_EQ)) th]
        with Failure _ -> []))
    else []) pool);;

let hcd_syms (pool:thm list) : thm list =
  map SYM (filter (fun th -> let c = concl th in is_eq c &&
    is_var (rand c) && not (is_var (lhs c))) pool) @ hcd_nsyms pool;;

(* the abstract facts of the entry and the decoded message *)
let hcd_abs (pool:thm list) : thm list =
  let ne0 = find (fun th -> aconv (concl th)
      `tls_srv_next_event (tls_g_tr g) (s2n_hsl_recv_ev (word 1))`) pool in
  let ne = REWRITE_RULE[S2N_HCD_RECV_EV_CH] ne0 in
  let shape = hcd_conjuncts_of (hcd_match_inst S2N_HCD_SHAPE_OF_VIEW (ne ::
    pool)) in
  let body = hcd_conjuncts_of (hcd_match_inst S2N_HCD_BODY_EQ pool) in
  let leq = find (fun th -> let c = concl th in is_eq c &&
                  lhs c = `l:byte list`) body in
  let wf = find (fun th -> hcd_head_is "tls_handshake_wf" th) body in
  let hellos = filter (fun th -> let c = concl th in is_eq c &&
      (try fst(dest_const(fst(strip_comb(lhs c)))) =
             "s2n_get_client_hello_gcc13_O2" with _ -> false)) pool in
  let msg = map (fun f -> hcd_match_inst S2N_HCD_MSG_CH [f; leq; wf]) hellos in
  [ne] @ shape @ body @ msg;;

(* ------------------------------------------------------------------------- *)
(* Facts derived from the entry state for the lemmas of layer A: the parts   *)
(* of the invariant unfolded, the initial block, the owned blocks that the   *)
(* chain keeps, the static regions.                                          *)
(* ------------------------------------------------------------------------- *)

(* the conjuncts of a part of the invariant with its definition unfolded *)
let hcd_unfold_fact (def:thm) (f:thm) : thm list =
  hcd_conjuncts_of
    (CONV_RULE (DEPTH_CONV BETA_CONV)
       (PURE_REWRITE_RULE [def; LET_DEF; LET_END_DEF] f));;

let hcd_facts_headed (nm:string) (pool:thm list) : thm list =
  filter (fun f -> hcd_head_is nm f) pool;;

let hcd_at_s0 (f:thm) : bool =
  try rand (concl f) = `s0:armstate` with _ -> false;;

(* a lemma with some of its variables instantiated *)
let hcd_partial_inst (th:thm) (bindings:(term*term) list) : thm =
  let (vs,_) = strip_forall (concl th) in
  let th2 = INST bindings (SPECL vs th) in
  GENL (filter (fun v -> not (mem v (map snd bindings))) vs) th2;;

(* the region (c,k) is apart from every region of the frame WL: from the
   apartness facts of the environment *)
let hcd_apart_wl (pool:thm list) (c:term) (k:term) : thm =
  let syms = hcd_nov_syms pool in
  let pool1 = pool @ syms in
  let ok = hcd_match_inst S2N_HCD_CARVES_OK pool1 in
  let zero1 = find (fun th -> aconv (concl th)
      `ALL (nonoverlapping (word 0:int64,1)) regions0`) pool1 in
  let th = SPECL [c; k; `sp:int64`; `sk:num`; `nw:num`;
                  `conn:int64`; `config:int64`; `sec:int64`; `tlsb:int64`;
                  `ka:int64`; `kl:num`; `regions0:(int64#num)list`]
                 S2N_HCD_APART_WL in
  hcd_match_inst th (pool1 @ [ok; zero1]);;

(* a region inside a static region X (apart from the frame) is kept *)
let hcd_static_same (pool:thm list) (x:term) (a:term) (k:term) (cont:thm)
    : thm =
  let exit = hcd_fnd "S2N_HCK_EXIT" pool in
  let args = snd(strip_comb(concl exit)) in
  let same = SPECL (args @ [x; a; k]) S2N_HCD_STATIC_SAME in
  let apx = hcd_apart_wl pool (fst(dest_pair x)) (snd(dest_pair x)) in
  MP same (CONJ exit (CONJ apx cont));;

let hcd_derived (pool:thm list) : thm list =
  let msg nm s = Printf.printf "hcd_derived %s: %s\n%!" nm (hcd_short 300 s) in
  let pick nm = find (fun f -> hcd_head_is nm f && hcd_at_s0 f) pool in
  let aead = hcd_unfold_fact s2n_int_aead (pick "s2n_int_aead") in
  let hashes = hcd_unfold_fact s2n_int_hashes (pick "s2n_int_hashes") in
  let heap = hcd_unfold_fact s2n_int_heap (pick "s2n_int_heap") in
  let own = find (fun f -> let c = concl f in
      (try fst(dest_const(rator(rator c))) = "PAIRWISE" with _ -> false) &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "s2n_owned")) c) heap in
  let sel = [el 0 aead; el 1 aead; el 2 aead; el 0 hashes; own] in
  let cdv = `read (memory :> bytes64
                   (word_add (conn:int64) (word 2752))) (s0:armstate)` in
  let szv = `val(read (memory :> bytes32
                   (word_add (conn:int64) (word 2760))) (s0:armstate))` in
  let imp = find (fun f -> let c = concl f in is_imp c &&
      aconv (rand c) (mk_comb(mk_comb(`(<=):num->num->bool`,`32`),szv)))
    pool in
  let orf = MP (ISPECL [cdv; szv] S2N_HCD_OR_FROM_IMP) imp in
  let pool1 = pool @ sel @ [orf] in
  let tryi pl nm th =
    try [hcd_match_inst th pl]
    with Failure s -> (msg nm s; []) in
  let heap_ini = tryi pool1 "HEAP_INI" S2N_HCD_HEAP_INI in
  let ini_cd = tryi pool1 "INI_CDATA" S2N_HCD_INI_CDATA in
  let hs_mem = tryi pool1 "OWNED_HASH_MEM" S2N_HCD_OWNED_HASH_MEM in
  let hs_sec = tryi pool1 "HASH_SEC_APART" S2N_HCD_HASH_SEC_APART in
  let flags = tryi pool1 "FRESH_FLAGS" S2N_HCD_FRESH_FLAGS in
  let ls = tryi pool1 "LIVE_STATIC"
    (hcd_partial_inst S2N_HCD_LIVE_STATIC
       [`(word 0:int64,4096)`,`S1:int64#num`;
        `(word pc:int64,846976)`,`S2:int64#num`;
        `(word (pc + 1016080):int64,205832)`,`S3:int64#num`]) in
  let hsv = `read (memory :> bytes64
                (word_add (conn:int64) (word 1912))) (s0:armstate)` in
  let refl = ISPECL [hsv; `496`] CONTAINED_REFL in
  let pool2 = pool1 @ heap_ini @ ini_cd @ hs_mem @ hs_sec @ flags @ ls
              @ [refl] in
  let hs_same = tryi pool2 "OWNED_SAME"
    (hcd_partial_inst S2N_HCD_OWNED_SAME
       [hsv,`p:int64`; `496`,`m:num`; hsv,`a:int64`; `496`,`k:num`]) in
  let pool3 = pool2 @ hs_same in
  let static = try
    (let cw = SPECL [`pc + 1016080`; `pc + 1147232`; `72`; `205832`]
                    S2N_HCD_CONT_WORD in
     let cont = MP cw (prove (lhand (concl cw), ARITH_TAC)) in
     [hcd_static_same pool3 `(word (pc + 1016080):int64,205832)`
        `word (pc + 1147232):int64` `72` cont])
    with Failure s -> (msg "STATIC" s; []) in
  (* the contents of the entry for all the live blocks *)
  let allcont = try
    (let cf = find (fun f -> let c = concl f in is_eq c && is_var (rand c) &&
                    (try fst(dest_var(rand c)) = "cont" with _ -> false))
                   pool in
     [MP (ISPECL [`(live0:H->(int64#num)list) (h:H)`;
                  `cont:int64#num->num`; `s0:armstate`] S2N_HCD_ALL_CONT) cf])
    with Failure s -> (msg "ALL_CONT" s; []) in
  (* s2n_cfg_ok unfolded (the lists of slots expanded) *)
  let cfgok = try
    flat (map (fun f ->
        hcd_pool [CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE[ALL] f)])
      (hcd_unfold_fact s2n_cfg_ok (pick "s2n_cfg_ok")))
    with Failure s -> (msg "CFG_OK" s; []) in
  (* the atoms of the call, unfolded *)
  let atoms = try
    flat (map (fun f -> hcd_pool [REWRITE_RULE[S2N_CHV2_ES_ATOMS] f])
            (hcd_facts_headed "S2N_CHV2_ES_ATOMS" pool))
    with Failure s -> (msg "ATOMS" s; []) in
  (* a byte (or a larger word) with its value: x = word(val x) *)
  let wv = flat (map (fun f ->
      let c = concl f in
      if is_eq c && is_var (rand c) && hcd_size c < 200 &&
         (let ty = type_of (rand c) in
          ty = `:byte` || ty = `:int16` || ty = `:int32` || ty = `:int64`)
      then (try [CONV_RULE (RAND_CONV (REWR_CONV (GSYM WORD_VAL))) f]
            with Failure _ -> [])
      else []) pool) in
  sel @ [orf] @ heap_ini @ ini_cd @ hs_mem @ hs_sec @ flags @ ls @ [refl]
  @ hs_same @ static @ allcont @ cfgok @ atoms @ wv;;

(* the facts about the digest contexts of AWS-LC's region (mdr) with the
   memory ghosts replaced by the reads of the region at the states *)
let hcd_unghost_mdr (pool:thm list) : thm list =
  let eqs = map SYM (filter (fun th -> let c = concl th in is_eq c &&
      is_var (rand c) && type_of (rand c) = `:num` &&
      can (find_term (fun t -> t = `kl:num`)) (lhs c) &&
      can (find_term (fun t -> t = `ka:int64`)) (lhs c)) pool) in
  let mdrfs = filter (fun th -> let c = concl th in is_forall c &&
      can (find_term (fun t -> is_var t && fst(dest_var t) = "mdr")) c) pool in
  flat (map (fun th -> try [REWRITE_RULE eqs th] with Failure _ -> []) mdrfs);;

(* facts derived from the abstract facts of the pool (after hcd_abs): the new
   block with the length of the body and its apartness from the old blocks *)
let hcd_derived_late (pool:thm list) : thm list =
  let msg nm s = Printf.printf "hcd_derived_late %s: %s\n%!" nm (hcd_short 300
    s) in
  let live1 = `(live0:H->(int64#num)list) (h1:H)` in
  let mems = filter (fun f -> let c = concl f in
      is_comb c && (try fst(dest_const(rator(rator c))) = "MEM" with _ ->
        false)
      && is_pair (rand(rator c)) && aconv (rand c) live1) pool in
  let nums = filter (fun f -> let c = concl f in is_eq c &&
      type_of (lhs c) = `:num` && not (is_numeral (lhs c))) pool in
  let memlen = flat (map (fun mf ->
    let (p,n) = dest_pair (rand(rator(concl mf))) in
    flat (map (fun e ->
      if aconv (lhs (concl e)) n && not (aconv n (rhs (concl e))) then
        [MP (ISPECL [p; n; rhs (concl e); live1] S2N_HCD_MEM_LEN)
            (CONJ e mf)]
      else []) nums)) mems) in
  let nb = try
    (let th = hcd_match_inst S2N_HCD_NEWBLOCK pool in
     (* !b. MEM b (live0 h) ==> nonoverlapping b (p,n) *)
     let nov = snd(dest_imp(snd(dest_forall(concl th)))) in
     let (p,n) = dest_pair (rand nov) in
     let lens = filter (fun e -> aconv (lhs (concl e)) n &&
                  not (aconv n (rhs (concl e)))) nums in
     map (fun e ->
       let cdata = `cdata:int64` in
       let pr = `\b:int64#num. ~(FST b = cdata)` in
       let l = `(live0:H->(int64#num)list) (h:H)` in
       BETA_RULE (MP (ISPECL [l; p; n; rhs (concl e); pr] S2N_HCD_NB_FINAL)
                    (CONJ e th))) lens)
    with Failure s -> (msg "NEWBLOCK" s; []) in
  let kem = (try [hcd_match_inst S2N_HCD_FRESH_KEM pool]
             with Failure s -> (msg "FRESH_KEM" s; [])) in
  let kem = kem @ map (PURE_REWRITE_RULE[ARITH_RULE `760 = 752 + 8`]) kem in
  memlen @ nb @ kem;;

(* the facts rewritten with the ghost equations  T = v  of the states of the
   chain (v a variable, T a term of the bytes of a state): both forms of a
   fact are then in the pool *)
let hcd_ghostify2 (pool:thm list) (facts:thm list) : thm list =
  let eqs = filter (fun th -> let c = concl th in is_eq c &&
      is_var (rand c) && not (is_var (lhs c)) && not (is_abs (lhs c)) &&
      hcd_size (lhs c) < 120 && not (free_in (rand c) (lhs c)) &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "s2n_elp_bytes_gcc13_O2"))
          (lhs c)) pool in
  let net = itlist (net_of_thm false) eqs empty_net in
  let conv = DEPTH_CONV (REWRITES_CONV net) in
  flat (map (fun f ->
    if hcd_size (concl f) > 3000 ||
       not (can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_elp_bytes_gcc13_O2")) (concl f))
    then [] else
    (try let f' = CONV_RULE conv f in
         if aconv (concl f') (concl f) then [] else [f']
     with Failure _ -> [])) facts);;

(* ------------------------------------------------------------------------- *)
(* More facts of the pool: the pairs of the selection of the suite, and what *)
(* the hello not being in an exit class says (the witnesses are chosen).     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCD_NONEMPTY = prove
 (`!(x:(A list)option). tls_opt_nonempty x ==> ?l. x = SOME l /\ ~(l = [])`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:(A list)option` (cases "option")) THEN
  REWRITE_TAC[tls_opt_nonempty; option_DISTINCT; option_INJ] THEN
  MESON_TAC[]);;



(* a fact  ?l. P l  as P of its choice *)
let hcd_choice (th:thm) : thm =
  SELECT_RULE th;;

(* a pair r = (FST r, SND r) with FST r = a: the right side of an equation
   r = e gives  e = (a, SND r) *)
let hcd_res_pairs (pool:thm list) : thm list =
  let eqs = filter (fun f -> let c = concl f in is_eq c &&
      is_var (lhs c) && not (is_var (rhs c)) &&
      (match type_of (lhs c) with
         Tyapp("prod",_) -> true | _ -> false)) pool in
  flat (map (fun e ->
    let r = lhs (concl e) in
    flat (map (fun f ->
      let c = concl f in
      if is_eq c && is_comb (lhs c) &&
         (try fst(dest_const(rator (lhs c))) = "FST" with _ -> false) &&
         aconv (rand (lhs c)) r
      then
        (try
           let pr = SYM (ISPEC r PAIR) in      (* r = FST r, SND r *)
           let pr' = PURE_REWRITE_RULE[f] pr in     (* r = a, SND r *)
           [TRANS (SYM e) pr']                 (* e = a, SND r *)
         with Failure _ -> [])
      else []) pool)) eqs);;

(* ~tls_exit_msg of the message: its conjuncts for the decoded hello *)
let hcd_exit_facts (pool:thm list) : thm list =
  let ex = filter (fun f -> let c = concl f in is_neg c &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "tls_exit_msg")) c) pool in
  flat (map (fun nex ->
    let m = rand (dest_neg (concl nex)) in
    let th1 = REWRITE_RULE[tls_exit_msg; NOT_EXISTS_THM] nex in
    let msgs = filter (fun f -> let c = concl f in is_eq c &&
        aconv (lhs c) (mk_comb(`tls_msg_ch`,m))) pool in
    flat (map (fun mf ->
      try
        let ch2 = rand (rhs (concl mf)) in
        let th2 = REWRITE_RULE[mf] (SPEC ch2 th1) in
        let th3 = REWRITE_RULE[tls_exit_ch; DE_MORGAN_THM] th2 in
        let cs = hcd_conjuncts_of th3 in
        cs @ flat (map (fun f ->
          let c = concl f in
          try
            if is_comb c && fst(dest_const(rator c)) = "tls_opt_nonempty"
            then [hcd_choice (MP (ISPEC (rand c) S2N_HCD_NONEMPTY) f)]
            else if is_neg c && is_eq (dest_neg c) &&
                    aconv (rand (dest_neg c)) `NONE:(A)option` = false &&
                    (try fst(dest_const(rand (dest_neg c))) = "NONE"
                     with _ -> false)
            then [hcd_choice (MP (ISPEC (lhs (dest_neg c)) S2N_HCD_NOT_NONE)
              f)]
            else []
          with Failure _ -> []) cs)
      with Failure _ -> []) msgs)) ex);;

(* the retry conditional of the first hello, from the truth of the state of a
   HelloRetryRequest (s2n_pch_hrr) at the entry *)
let hcd_chain_hrr (pool:thm list) : thm list =
  let ht = hcd_match_inst S2N_HCD_HRR_TRUTH2 pool in
  let b = snd(dest_imp(concl ht)) in
  let imps = filter (fun th -> let c = concl th in is_imp c &&
                                aconv (fst(dest_imp c)) b) pool in
  map (fun th -> IMP_TRANS ht th) imps;;

(* the implications of the pool whose antecedent is the fact hyp, resolved *)
let hcd_resolve (pool:thm list) (hyp:thm) : thm list =
  let h = concl hyp in
  hcd_pool (flat (map (fun th ->
    let c = concl th in
    if is_imp c && aconv (fst(dest_imp c)) h then [MP th hyp] else [])
    pool));;

(* the second stage of the pool: the static table of the extension types, the
   groups extension in it, the retry conditional, the curves recorded for the
   first hello are among the groups of this one (the hypothesis of the K/T
   closure), and the closure facts that it gives *)
let hcd_stage2 (lp:thm list) : thm list =
  let hrr = hcd_chain_hrr lp in
  let stat = hcd_match_inst S2N_HCD_STATIC_DERIVE2 lp in
  let ian = MATCH_MP S2N_HCD_IANA1 stat in
  let lp1 = lp @ hrr @ [stat; ian] in
  let oldc = hcd_match_inst S2N_HCD_OLDC lp1 in
  let res = hcd_resolve lp1 oldc in
  lp1 @ [oldc] @ res;;

(* the policy supports TLS 1.3 (cfg_ok): the conditionals of the chain on it
   (the version is not lowered) are resolved *)
let hcd_tls13_facts (pool:thm list) : thm list =
  let sps = hcd_match_inst S2N_HCD_TLS13_GHOST pool in
  let eqt = EQT_INTRO sps in
  let t = concl sps in
  let affected = filter (fun th -> can (find_term (aconv t)) (concl th))
                        pool in
  sps :: hcd_pool (map (PURE_REWRITE_RULE[eqt; COND_CLAUSES]) affected);;

(* facts rewritten with the equations that name the bytes of the connection  *)
(* at the exit (word(s2n_elp_bytes c k n) = v) *)
let hcd_exit_ghost (pool:thm list) (facts:thm list) : thm list =
  let eqs = filter (fun th -> let c = concl th in is_eq c && is_var (rand c) &&
      (try fst(dest_const(rator(lhs c))) = "word" &&
           fst(dest_const(fst(strip_comb(rand(lhs c)))))
             = "s2n_elp_bytes_gcc13_O2"
       with _ -> false)) pool in
  let rw = PURE_REWRITE_RULE eqs in
  mapfilter (fun th ->
    let th' = rw th in
    if aconv (concl th') (concl th) then failwith "same" else th') facts;;

(* the six slots of the hybrid groups are NULL after the callbacks (the      *)
(* closure) and the words that name them *)
let hcd_kemz (pool:thm list) : thm list =
  let kz = filter (hcd_head_is "S2N_KT_KEMZ") pool in
  let bytes = hcd_pool (map (REWRITE_RULE[S2N_KT_KEMZ]) kz) in
  let words = filter (fun th -> let c = concl th in is_eq c && is_var (rand c)
    &&
      (try fst(dest_const(rator(lhs c))) = "word" &&
           fst(dest_const(fst(strip_comb(rand(lhs c)))))
             = "s2n_elp_bytes_gcc13_O2"
       with _ -> false)) pool in
  let blhs = map (fun th -> lhs (concl th)) bytes in
  bytes @ mapfilter (fun th ->
    if not (exists (aconv (rand(lhs(concl th)))) blhs) then failwith "no"
    else
      let th' = PURE_REWRITE_RULE bytes th in
      if aconv (concl th') (concl th) then failwith "same" else SYM th')
        words;;

(* the exit facts mention the bytes of the connection: add their copies in *)
(* the ghost names of the exit (after the closure and the policy facts) *)
let hcd_has_word_bytes (tm:term) : bool =
  can (find_term (fun t -> is_comb t &&
        (try fst(dest_const(rator t)) = "word" &&
             fst(dest_const(fst(strip_comb(rand t))))
               = "s2n_elp_bytes_gcc13_O2"
         with _ -> false))) tm;;

let hcd_stage3 (lp:thm list) : thm list =
  let tl = hcd_tls13_facts lp in
  let lp1 = lp @ tl in
  let kz = hcd_kemz lp1 in
  let lp2 = lp1 @ kz in
  let cands = filter (fun th -> hcd_size (concl th) < 500 &&
                      hcd_has_word_bytes (concl th)) lp2 in
  let eg = hcd_exit_ghost lp2 cands in
  lp2 @ eg;;

(* a lemma with some of its variables fixed (by name) to given terms *)
let hcd_fix (th:thm) (fixes:(string*term)list) : thm =
  let (vs,_) = strip_forall (concl th) in
  let sub = map (fun v -> try assoc (fst(dest_var v)) fixes with _ -> v) vs in
  let rest = filter (fun v -> not (mem (fst(dest_var v)) (map fst fixes))) vs
    in
  GENL rest (SPECL sub th);;

(* the configuration is not written by the chain *)
let hcd_cfg_same (pool:thm list) : thm =
  let sf = hcd_conjuncts_of (hcd_match_inst
    (hcd_fix S2N_HCT_SUITE_FOREIGN
       ["conn",`conn:int64`; "s",`s0:armstate`; "cfg",`cfgr:tls_cfg`;
        "ms",`tls_ev_msgs (tls_g_tr g)`])
    pool) in
  let memcfg = find (fun th -> let c = concl th in
    (try fst(dest_const(rator(rator c))) = "MEM" with _ -> false) &&
    (try rand(lhand c) = `552` with _ -> false)) sf in
  hcd_match_inst S2N_HCT_READ_KEPT
    (pool @ [memcfg; ISPECL [`config:int64`; `552`] CONTAINED_REFL]);;

(* the conjunctions of the pool split (the choices of the exit facts) *)
let hcd_split_conjs (pool:thm list) : thm list =
  flat (map (fun th -> if is_conj (concl th) then hcd_conjuncts_of th else [])
            pool);;

(* the unfolded form of cfg_ok: the facts about the slots of the hybrid *)
(* groups of the entry (with the offset of the evp key as the sum that the *)
(* statements write)                                                         *)
let hcd_cfg_slots (pool:thm list) : thm list =
  let cfg = find (fun th -> concl th = `s2n_cfg_ok pc conn s0`) pool in
  let un = hcd_pool [REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF] cfg] in
  let un = hcd_pool (map (CONV_RULE(DEPTH_CONV BETA_CONV)) un) in
  let alls = filter (hcd_head_is "ALL") un in
  let ex = hcd_pool (map (REWRITE_RULE[ALL]) alls) in
  let ex = map (CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC BETA_CONV))) ex in
  let sums = mapfilter (fun th ->
    let c = concl th in
    if is_eq c && rand c = `word 0:int64` then
      PURE_REWRITE_RULE[ARITH_RULE `760 = 752 + 8`] th
    else failwith "no") ex in
  ex @ sums;;

(* the facts about the policy chain, the configuration and the default       *)
(* certificates at the exit (the transport lemmas of the entry facts)        *)
let hcd_transport (pool:thm list) : thm list =
  flat (map (fun th ->
    try hcd_conjuncts_of (hcd_match_inst th pool) with Failure _ -> [])
    [S2N_HCT_SUITE_G; S2N_HCT_GROUP_G; S2N_HCT_CERT_G; S2N_HCT_DCSLOTS_G;
     S2N_HCT_KX_G]);;

(* cfg_ok at a state, unfolded to its conjuncts *)
let hcd_cfg_unfold (pool:thm list) (st:string) : thm list =
  let cfg = find (fun th -> concl th = parse_term
              ("s2n_cfg_ok pc conn " ^ st)) pool in
  let un = hcd_pool [REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF] cfg] in
  hcd_pool (map (CONV_RULE(DEPTH_CONV BETA_CONV)) un);;

(* the lemmas about the decoded hello, for each of its two copies in the     *)
(* pool (hv, hr, .. and the primed variables of the second instance of the   *)
(* hypothesis of the K/T block)                                              *)
let hcd_hello_vars =
  [`hv:int16`; `hr:byte list`; `hsid:byte list`; `hcs:int16 list`;
   `hcm:byte list`; `hes:tls_exts option`; `hrest:byte list`];;

let hcd_hello_variants (th:thm) : thm list =
  let (vs,_) = strip_forall (concl th) in
  let names = map (fun v -> fst(dest_var v)) vs in
  let primed v = let (n,ty) = dest_var v in mk_var(n ^ "'",ty) in
  map (fun conv ->
    let fixes = mapfilter (fun v ->
      let n = fst(dest_var v) in
      if mem n names then (n, conv v) else failwith "no") hcd_hello_vars in
    hcd_fix th fixes) [(fun v -> v); primed];;

let hcd_add_variants (pool:thm list) (th:thm) : thm list =
  mapfilter (fun th' ->
    let r = hcd_match_inst th' pool in
    r) (hcd_hello_variants th);;

(* the proof that a range lies in a piece of the gaps *)
let hcd_gapex (k:int) (l:int) : thm =
  let t = mk_comb(mk_comb(`S2N_HCP_GAPEX`,mk_small_numeral k),
                  mk_small_numeral l) in
  EQT_ELIM((REWRITE_CONV[S2N_HCP_GAPEX; S2N_HCP_GAPS; EX] THENC
            DEPTH_CONV GEN_BETA_CONV THENC NUM_REDUCE_CONV
            THENC REWRITE_CONV[]) t);;

(* the slot of size n bytes at the offset k of the connection at the exit *)
let hcd_kept_slot (pool:thm list) (n:int) (k:int) : thm =
  let lem = (match n with 8 -> S2N_HCD_KEPT64 | 4 -> S2N_HCD_KEPT32
                        | 2 -> S2N_HCD_KEPT16 | _ -> S2N_HCD_KEPT8) in
  let agree = find (fun th -> concl th = `S2N_HCP_AGREE conn s0 s'`) pool in
  MP (SPECL [`conn:int64`; `s0:armstate`; `s':armstate`;
             mk_small_numeral k] lem)
     (CONJ agree (hcd_gapex k n));;

(* the ghost equations of the entry state applied to some new facts *)
let hcd_ghost_new (pool:thm list) (facts:thm list) : thm list =
  let s0 = `s0:armstate` in
  let geqs = filter (fun th -> let c = concl th in is_eq c &&
      is_var (rand c) && (try rand(lhs c) = s0 with _ -> false)) pool in
  let rw = REWRITE_RULE geqs in
  mapfilter (fun th ->
    if not (free_in s0 (concl th)) then failwith "no" else
    let th' = rw th in
    if aconv (concl th') (concl th) then failwith "same" else th') facts;;

(* facts with conditionals decided by given equations (psk = word 0, ...) *)
let hcd_has_cond (tm:term) : bool = can (find_term is_cond) tm;;

let hcd_decide_by (rules:thm list) (pool:thm list) : thm list =
  let rules = rules @ [COND_CLAUSES] in
  mapfilter (fun th ->
    let c = concl th in
    if not (hcd_has_cond c) || hcd_size c > 800 then failwith "no" else
    let th' = PURE_REWRITE_RULE rules th in
    if aconv (concl th') (concl th) then failwith "same" else th') pool;;

(* the second part of the pool: the facts of the exit state that the lemmas  *)
(* of the layers need, in the order of their dependencies                    *)
let hcd_add_lemma (lp:thm list) (th:thm) : thm list =
  try let r = hcd_match_inst th lp in lp @ [r] @ hcd_split_conjs [r]
  with Failure _ -> lp;;

let hcd_stage4 (lp0:thm list) : thm list =
  let lp = lp0 @ hcd_split_conjs lp0 in
  let tr = hcd_transport lp in
  let tr = tr @ hcd_split_conjs tr in
  let cs = (try hcd_cfg_slots lp with Failure _ -> []) in
  let lp = lp @ tr @ cs in
  let apn = (try [hcd_match_inst S2N_HCD_AP_NUL lp] with Failure _ -> []) in
  let sv = flat (map (fun th -> th :: hcd_split_conjs [th])
                     (hcd_add_variants lp S2N_HCD_SUITES)) in
  let ks = (try [hcd_kept_slot lp 8 176] with Failure _ -> []) in
  let kg = hcd_ghost_new lp ks in
  let lp = lp @ apn @ sv @ ks @ kg in
  let lp = hcd_add_lemma lp S2N_HCPA_CFG_OK_T in
  let lp = hcd_add_lemma lp S2N_HCK_CFG_OK in
  let cu = (try hcd_cfg_unfold lp "s'" with Failure _ -> []) in
  lp @ cu;;

(* the arithmetic of the sizes of the blocks *)
let hcd_size_facts : thm list =
  map (fun t -> EQT_ELIM(NUM_REDUCE_CONV t))
   [`~(952 = 4280)`; `~(952 = 0)`; `~(4280 = 0)`; `~(952 = 552)`;
    `~(552 = 0)`; `~(552 = 4280)`];;

(* the crypto parameters block is not the connection or the configuration *)
let hcd_ini_ne (pool:thm list) : thm list =
  let ini = `read (memory :> bytes64 (word_add conn (word 168))) s0:int64` in
  let l = `(live0:H->(int64#num)list) h` in
  let lem b n = hcd_fix S2N_HCD_LIVE_NE
    ["l",l; "a",ini; "m",`952`; "b",b; "n",n] in
  let pool' = pool @ hcd_size_facts in
  mapfilter (fun (b,n) -> hcd_match_inst (lem b n) pool')
    [`conn:int64`,`4280`; `config:int64`,`552`];;

(* the facts about the blocks of the entry heap, for the blocks that the     *)
(* chain keeps (not the connection, the configuration and the stored hello)  *)
let hcd_all_filter (pool:thm list) : thm list =
  let q = `\b:int64#num. ~(FST b = cdata) /\ ~(FST b = conn) /\
                         ~(FST b = config)` in
  mapfilter (fun th ->
    let c = concl th in
    if hcd_head_is "ALL" th && rand c = `(live0:H->(int64#num)list) h`
    then MP (ISPECL [rand(rator c); q; rand c] S2N_HCD_ALL_FILTER) th
    else failwith "no") pool;;

(* the kept blocks of the chain as the filter of the live blocks of the      *)
(* entry model (what the lemma of the output buffer takes)                   *)
let hcd_carve_filter (pool:thm list) : thm list =
  let eq = ISPECL [`live0:H->(int64#num)list`; `conn:int64`; `config:int64`;
                   `cdata:int64`; `h:H`] S2N_HCD_FILTER_CARVE in
  let l = lhs (concl eq) in
  mapfilter (fun th ->
    if can (find_term (aconv l)) (concl th)
    then PURE_REWRITE_RULE [eq] th else failwith "no") pool;;

(* the old curves in the form that the lemma of the group takes *)
let hcd_group_oldc (pool:thm list) : thm list =
  let hg = hcd_add_variants pool S2N_HCD_HELLO_GROUPS in
  let curs = map (PURE_REWRITE_RULE hg)
                 (filter (hcd_head_is "S2N_KT_CURS") pool) in
  let chains = filter (hcd_head_is "S2N_HCPA_CHAIN") pool in
  hg @ curs @ mapfilter (fun ch ->
    hcd_match_inst S2N_HCD_GROUP_OLDC (ch :: curs)) chains;;

(* the two copies of the witnesses of the hello and of the callbacks in the  *)
(* pool (the primed names and the unprimed ones): the facts of one copy only *)
let hcd_core_names = ["hv";"hr";"hsid";"hcs";"hcm";"hes";"hrest";"ccx";"ccp";
                      "c0";"cci"];;

let hcd_copy_vars (pool:thm list) : term list * term list =
  let vs = freesl (map concl pool) in
  let find_v n = find (fun v -> fst(dest_var v) = n) vs in
  let primed = mapfilter (fun n -> find_v (n ^ "'")) hcd_core_names in
  let unprimed = mapfilter (fun n -> find_v n) hcd_core_names in
  (primed,unprimed);;

let hcd_copy_pool (pool:thm list) (primed_copy:bool) : thm list =
  let (p,u) = hcd_copy_vars pool in
  let avoid = if primed_copy then u else p in
  filter (fun th -> not (exists (fun v -> free_in v (concl th)) avoid)) pool;;

(* the pool of facts of the success goal: everything the lemmas of the      *)
(* lift are matched against                                                  *)
let hcd_pool_all (asl:(string*thm)list) : thm list =
  let xpool = hcd_exit asl in
  let ko = hcd_ko_facts xpool in
  let cl = hcd_certs_length xpool in
  let kpool = xpool @ ko @ [cl] in
  let chain = hcd_match_inst S2N_HCD_CHAIN_LIT kpool in
  let kept = hcd_kept xpool in
  let pool_a0 = kpool @ [chain] @ kept in
  let der0 = hcd_pool (hcd_derived pool_a0) in
  let der = der0 @ hcd_nsyms der0 in
  let um = hcd_unghost_mdr pool_a0 in
  let pool_a = pool_a0 @ der @ um in
  let gh = hcd_ghostify pool_a in
  let eta = hcd_eta pool_a in
  let nums = flat (map hcd_fold_nums (pool_a @ gh)) in
  let pool_b = pool_a @ gh @ eta @ nums in
  let abs = hcd_abs pool_b in
  let late = hcd_derived_late (pool_b @ abs) in
  let late2 = hcd_res_pairs (pool_b @ abs @ late) @
              hcd_exit_facts (pool_b @ abs @ late) in
  let lp0 = pool_b @ abs @ late @ late2 in
  let lp = lp0 in
  lp @ hcd_syms lp;;

(* ------------------------------------------------------------------------- *)
(* A failure of the handler (X0 = -1): the heap of the post is that of the   *)
(* carved representation of the post of the chain, the frame is that of the  *)
(* contract.                                                                 *)
(* ------------------------------------------------------------------------- *)

let hcd_unfold_carved : thm -> thm =
  CONV_RULE(DEPTH_CONV GEN_BETA_CONV) o
  REWRITE_RULE[s2n_hsee_carves_repr; s2n_hsee_carves_live; alloc_ib_repr;
               alloc_ib_live; MEM_FILTER];;

let hcd_heap_case_tac : tactic =
  fun (asl,w) ->
    let rep = find (fun (_,th) ->
      let (h,_) = strip_comb (concl th) in
      is_const h && (fst(dest_const h) = "s2n_hsee_carves_repr" ||
                     fst(dest_const h) = "alloc_ib_repr")) asl in
    let cs = hcd_conjuncts_of (hcd_unfold_carved (snd rep)) in
    let hr = find (fun th ->
      let (h,args) = strip_comb (concl th) in
      is_var h && fst(dest_var h) = "heap_repr0" && length args = 2) cs in
    let hx = rand(rator(concl hr)) in
    let mc = find (fun th ->
      aconv (concl th) (mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                          `(conn:int64,4280)`),
                          mk_comb(`live0:H->(int64#num)list`,hx)))) cs in
    (EXISTS_TAC hx THEN CONJ_TAC THENL
      [ACCEPT_TAC hr;
       CONJ_TAC THENL [ACCEPT_TAC mc;
                       DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC]]) (asl,w);;

(* the goal  ?h'. heap_repr0 h' s' /\ MEM (conn,4280) (live0 h') /\
   (read X0 s' = -1 \/ ...)  from the post of the chain *)
let hcd_heap_x0_tac : tactic =
  fun (asl,w) ->
    let pool = hcd_pool (map snd asl) in
    let qfact = hcd_fnd "S2N_ESGD_Q" pool in
    let qcs = hcd_conjuncts_of (REWRITE_RULE[S2N_ESGD_Q] qfact) in
    let hdj = find (fun th -> let c = concl th in
                    is_disj c && is_exists (lhand c)) qcs in
    (STRIP_ASSUME_TAC hdj THEN hcd_heap_case_tac) (asl,w);;

let hcd_fail_tac : tactic =
  fun (asl,w) ->
    let pool1 = hcd_entry_pool asl in
    let d = hcd_entry_derived pool1 in
    let regs = map (hcd_regeq pool1) ["X19"; "X20"; "X29"; "X30"; "SP"] in
    let frame = hcd_match_inst S2N_HCD_FRAME (pool1 @ d @ regs) in
    (CONJ_TAC THENL
      [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; hcd_heap_x0_tac];
       MATCH_ACCEPT_TAC frame]) (asl,w);;

let hcd_s0_tac : tactic =
  fun (asl,w) ->
    let pool = hcd_pool (map snd asl) in
    let nb31 = find (fun th -> let c = concl th in is_neg c &&
        (try rand c = `bit 31 (r:int32)` with _ -> false)) pool in
    let nb = EQF_INTRO nb31 in
    let qk = hcd_fnd "S2N_ESGD_QK" pool and qc = hcd_fnd "S2N_ESGD_QC" pool in
    let qkd = REWRITE_RULE[S2N_ESGD_QK; S2N_ESGD_QKS; nb] qk in
    let qcd = REWRITE_RULE[S2N_ESGD_QC; S2N_ESGD_QCS; nb] qc in
    (MAP_EVERY STRIP_ASSUME_TAC [qkd; qcd]) (asl,w);;

(* split the first conditional among the assumptions that gives the result  *)
(* X0 (the outcome facts of the post of s2n_establish_session): both cases   *)
(* are assumed, the facts of the branch are stripped                         *)
let hcd_mentions_x0 (tm:term) : bool =
  can (find_term (fun t -> t = `X0:(armstate,int64)component`)) tm;;

let hcd_split_cond : tactic =
  fun (asl,w) ->
    let th0 = snd(find (fun (_,th) -> let c = concl th in
                          is_cond c && hcd_mentions_x0 c) asl) in
    UNDISCH_THEN (concl th0) (fun th ->
      let (c,_) = dest_cond (concl th) in
      let branch ct =
        ASSUME_TAC ct THEN
        STRIP_ASSUME_TAC (REWRITE_RULE[ct; COND_CLAUSES] th) in
      DISJ_CASES_THEN2 branch branch (SPEC c EXCLUDED_MIDDLE)) (asl,w);;

(* a failure of the handler inside the success disjunct of the post of the   *)
(* chain (X0 = -1 from an error of s2n_early_data_accept_or_reject, an       *)
(* unexpected state machine or a bad hash algorithm): the heap is that of    *)
(* the carved representation of the post, the frame is that of the contract. *)
let hcd_fail_tac2 : tactic =
  fun (asl,w) ->
    let pool1 = hcd_entry_pool asl in
    let d = hcd_entry_derived pool1 in
    let regs = map (hcd_regeq pool1) ["X19"; "X20"; "X29"; "X30"; "SP"] in
    let frame = hcd_match_inst S2N_HCD_FRAME (pool1 @ d @ regs) in
    (CONJ_TAC THENL
      [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; hcd_heap_case_tac];
       MATCH_ACCEPT_TAC frame]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The lemma of the group (S2N_HCC_GROUP) at the exit state, for one copy of *)
(* the witnesses of the post (the pool of that copy, with the primed names   *)
(* of the hello, or the unprimed ones).  The facts that the pool lacks:      *)
(* the slots with the groups of the hello (the closure of the callbacks has  *)
(* them as S2N_KT_GROUPS of the data of the extension), the curve chosen,    *)
(* and the curve of the key shares (cases on the presence of the key share   *)
(* extension), the policy facts, and the first piece of the connection.     *)
(* ------------------------------------------------------------------------- *)

(* the matcher used by the instances (replaceable for profiling) *)
let hcd_mi : (thm -> thm list -> thm) ref = ref hcd_match_inst;;

(* the slots fact with its left side unfolded: word(elp c (616 + 8 k) 8) *)
let hcd_unfold_slots_lhs (th:thm) : thm =
  let (vs,b) = strip_forall (concl th) in
  let k = hd vs in
  let (a,e) = dest_imp b in
  let th1 = SPEC k th in
  let d = REWR_CONV S2N_KT_SLOTS (lhs e) in
  GEN k (DISCH a (TRANS (SYM d) (UNDISCH th1)));;

let hcd_is_slots_fact (th:thm) : bool =
  let c = concl th in
  is_forall c &&
  (let (_,b) = strip_forall c in
   is_imp b &&
   (let e = snd(dest_imp b) in
    is_eq e && is_comb (lhs e) &&
    (try fst(dest_const(fst(strip_comb(lhs e)))) = "S2N_KT_SLOTS"
     with _ -> false)));;

(* the existential variables and the body of a nested existential *)
let rec hcd_dest_exs (t:term) : term list * term =
  if is_exists t then
    (let (v,b) = dest_exists t in
     let (vs,r) = hcd_dest_exs b in (v::vs, r))
  else ([],t);;

(* CHOOSE over the nested existential ex of a theorem r that was derived
   from *)
(* the assumption of its innermost body *)
let hcd_choose_all (ex:thm) (r:thm) : thm =
  let rec go (e:thm) : thm =
    let (v,b) = dest_exists (concl e) in
    if is_exists b then CHOOSE (v, e) (go (ASSUME b))
    else CHOOSE (v, e) r in
  go ex;;

(* the closure fact of the curves of the key shares in the presence case,   *)
(* with the curve as a variable (cc'' = ...): ?ks (vc). dec /\ .. /\ cc =
   fold *)
let hcd_ks_present_fact (pool:thm list) (pres2:term) : thm =
  find (fun th ->
    let c = concl th in
    is_imp c && fst(dest_imp c) = pres2 &&
    (try
       let (vs,b) = hcd_dest_exs (snd(dest_imp c)) in
       let cj = conjuncts b in
       (length vs = 1 || length vs = 2) && length cj >= 2 &&
       is_var (lhs (last cj)) &&
       (fst(dest_const(fst(strip_comb(rhs (last cj)))))
          = "s2n_key_share_curve_gcc13_O2")
     with _ -> false)) pool;;

let hcd_ks_absent_fact (pool:thm list) (pres2:term) : thm =
  find (fun th ->
    let c = concl th in
    is_imp c && fst(dest_imp c) = mk_neg pres2 &&
    (let e = snd(dest_imp c) in
     is_eq e && is_var (lhs e) &&
     (try rand e = `word 0:int64` with _ -> false))) pool;;

(* the instance of the lemma of the group for the pool of one copy: g is the *)
(* lemma with the state and the old curves fixed, hgq the equation of the    *)
(* groups of the hello of the copy, ian the value of iana 1, pres the iff of *)
(* the presence of the extensions j (a pool fact), hg2 the facts about the   *)
(* extension of the groups of the hello.  The two cases of the presence of   *)
(* the key share extension give the same conclusion. *)
let hcd_group_instance (pool:thm list) (g:thm) (hgq:thm) (ian:thm)
    (pres:thm) (hg2:thm) : thm =
  let s0t = `s0:armstate` in
  let sl = filter hcd_is_slots_fact pool in
  let slf = PURE_REWRITE_RULE [hgq] (hd sl) in
  let f21 = hcd_unfold_slots_lhs slf in
  let pres1 = EQ_MP (SYM (REWRITE_RULE [CONJUNCT1 S2N_HCD_KT_IANA12]
                (MP (SPEC `1` pres) (EQT_ELIM(NUM_REDUCE_CONV `1 < 20`)))))
                 (REWRITE_RULE [ian] (CONJUNCT2 hg2)) in
  let pres2 = mk_comb(rator(concl pres1),`2`) in
  let c2 = find (fun th -> let c = concl th in is_imp c &&
     (let (a,b) = dest_imp c in is_conj a && is_eq b && is_var (lhs b) &&
      (try fst(dest_const(fst(strip_comb(rhs b)))) =
             "s2n_sg_curve_choice_gcc13_O2" with _ -> false) &&
      (try fst(dest_const(fst(strip_comb(fst(dest_conj a))))) = "S2N_KT_PRES"
       with _ -> false))) pool in
  let f22 = PURE_REWRITE_RULE [hgq] (MP c2 (CONJ pres1 (CONJUNCT1 hg2))) in
  let sc = lhs (concl f22) in
  let f22d = DISJ2 (mk_eq(sc,mk_comb(`word:num->int64`,`0`))) f22 in
  let f30 = hcd_match_inst (hcd_fix S2N_HCD_POL_NN ["s", s0t]) pool in
  let f32 = hcd_match_inst (hcd_fix S2N_HCD_ECC_LE4 ["s", s0t]) pool in
  let f31 =
    let es = find (hcd_head_is "S2N_CHV2_ES_PIECES") pool in
    let rd = MATCH_MP S2N_HCD_ES_FIRST es in
    let ch = find (hcd_head_is "S2N_HCPA_CHAIN") pool in
    let cj = CONJUNCTS (CONV_RULE (REWR_CONV S2N_HCPA_CHAIN) ch) in
    TRANS rd (el 6 cj) in
  (* the slot function of the lemma and the congruence on the first val ecnt *)
  let (kv,sb) = (let (vs,b) = strip_forall (concl slf) in (hd vs, b)) in
  let slots_c = lhs(snd(dest_imp sb)) in
  let gfun = rator(rhs(snd(dest_imp sb))) in
  let pl = mk_abs(kv, mk_eq(slots_c, mk_comb(gfun,kv))) in
  let nce = `val (ecnt:byte)` in
  let lt = MP (CONV_RULE(DEPTH_CONV BETA_CONV)
                 (ISPECL [nce; pl] S2N_HCD_LT_WEAKEN)) (CONJ f32 slf) in
  let base = pool @ [f21; f22d; f30; f31; f32] in
  let c3 = hcd_ks_present_fact pool pres2 in
  let c3n = hcd_ks_absent_fact pool pres2 in
  let (_,cb_all) = hcd_dest_exs (snd(dest_imp(concl c3))) in
  let (kscf,cargs) = strip_comb (rhs (last (conjuncts cb_all))) in
  (* cargs = nc; cp; cid; csz; f; cc; l *)
  let case_a =
    let ex = MP c3 (ASSUME pres2) in
    let (_,body) = hcd_dest_exs (concl ex) in
    let c25 = last (CONJUNCTS (ASSUME body)) in
    let (_,args) = strip_comb (rhs (concl c25)) in
    let cong = MP (ISPECL [el 0 args; el 1 args; el 2 args; el 3 args;
                           el 4 args; gfun; el 6 args; el 5 args]
                          S2N_HCD_KSC_CONG) lt in
    let c25' = TRANS c25 cong in
    let r = !hcd_mi g (base @ [c25']) in
    hcd_choose_all ex r in
  let case_b =
    let c25n = MP c3n (ASSUME (mk_neg pres2)) in
    let tm = list_mk_comb(kscf,
      [el 0 cargs; el 1 cargs; el 2 cargs; el 3 cargs; gfun;
       `word 0:int64`; `[]:(int16#byte list#bool)list`]) in
    let d = REWRITE_CONV[s2n_key_share_curve_gcc13_O2] tm in
    let c25' = TRANS c25n (SYM d) in
    hcd_match_inst g (base @ [c25']) in
  DISJ_CASES (SPEC pres2 EXCLUDED_MIDDLE) case_a case_b;;

(* ------------------------------------------------------------------------- *)
(* Facts derived at the exit state for the lemmas of the choices and of      *)
(* layer A: the contents cc of the connection after the chain as reads at    *)
(* the exit state, the facts of the post of s2n_process_client_hello with    *)
(* the conditional of the PSK resolved, and the relations of the K/T chain   *)
(* with the entry (the bytes that the parse and the callbacks keep).         *)
(* ------------------------------------------------------------------------- *)

(* the pieces of the post of s2n_establish_session: the bytes of the         *)
(* connection at the exit are those of cc                                    *)
let hcd_es_pieces (pool:thm list) : thm list =
  let es = find (hcd_head_is "S2N_CHV2_ES_PIECES") pool in
  filter (fun th -> is_eq (concl th))
    (map (CONV_RULE (DEPTH_CONV GEN_BETA_CONV))
       (hcd_conjuncts_of
          (PURE_REWRITE_RULE [S2N_CHV2_ES_PIECES; S2N_CHV2_ES_KEEP; ALL]
            es)));;

let hcd_arith (tm:term) : thm =
  EQT_ELIM ((DEPTH_CONV NUM_RED_CONV THENC REWRITE_CONV[]) tm);;

let hcd_es_read_eq (pieces:thm list) (k:int) (l:int) : thm =
  let piece = find (fun th ->
    let (_,args) = strip_comb (rand (concl th)) in
    let p = Num.int_of_num (dest_numeral (el 1 args)) in
    let m = Num.int_of_num (dest_numeral (el 2 args)) in
    p <= k && k + l <= p + m) pieces in
  let (_,args) = strip_comb (rand (concl piece)) in
  let cc = el 0 args and pt = el 1 args and mt = el 2 args in
  let p = Num.int_of_num (dest_numeral pt) in
  let th = SPECL [`conn:int64`; cc; `s':armstate`; pt; mt;
                  mk_small_numeral (k - p); mk_small_numeral l] S2N_HCD_ES_SUB
                    in
  let arith = hcd_arith (rand (lhand (concl th))) in
  CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (MP th (CONJ piece arith));;

(* the terms  elp cc k l  of a term *)
let hcd_cc_terms (tm:term) : (int*int) list =
  let ts = find_terms (fun t -> is_comb t &&
    (try let (h,args) = strip_comb t in
         fst(dest_const h) = "s2n_elp_bytes_gcc13_O2" && length args = 3 &&
         el 0 args = `cc:num` && is_numeral (el 1 args) &&
         is_numeral (el 2 args)
     with _ -> false)) tm in
  setify (map (fun t -> let (_,args) = strip_comb t in
    (Num.int_of_num (dest_numeral (el 1 args)),
     Num.int_of_num (dest_numeral (el 2 args)))) ts);;

let hcd_exit_eqs (pieces:thm list) (kls:(int*int) list)
    : thm list * thm list =
  let conn = `conn:int64` and s = `s':armstate` in
  let rdl = [8,(S2N_HCD_RD64,`word:num->int64`);
             4,(S2N_HCD_RD32,`word:num->int32`);
             2,(S2N_HCD_RD16,`word:num->int16`);
             1,(S2N_HCD_RD8,`word:num->byte`)] in
  let num_eqs = mapfilter (fun (k,l) -> hcd_es_read_eq pieces k l) kls in
  let word_eqs = mapfilter (fun (k,l) ->
    let (rd,w) = assoc l rdl in
    let e = hcd_es_read_eq pieces k l in
    let a = mk_comb(mk_comb(`word_add:int64->int64->int64`,conn),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
    let r = ISPECL [a; s] rd in
    TRANS r (AP_TERM w e)) kls in
  (num_eqs, word_eqs);;

(* the facts of the pool about cc as facts about the reads at s' *)
let hcd_exit_convert (pool:thm list) : thm list =
  let pieces = hcd_es_pieces pool in
  let cand = filter (fun f -> hcd_size (concl f) < 2500 &&
      free_in `cc:num` (concl f) && not (hcd_head_is "S2N_CHV2_ES_PIECES" f))
      pool in
  let kls = setify (flat (map (fun f -> hcd_cc_terms (concl f)) cand)) in
  let kls = filter (fun (k,l) -> can (hcd_es_read_eq pieces k) l) kls in
  let (ne,we) = hcd_exit_eqs pieces kls in
  let r1 = PURE_REWRITE_RULE (map SYM we) in
  let r2 = PURE_REWRITE_RULE (map SYM ne) in
  mapfilter (fun f ->
    let f' = PURE_REWRITE_RULE [WORD_ADD_0] (r2 (r1 f)) in
    if aconv (concl f') (concl f) then failwith "same" else f') cand;;

(* the conjuncts of an existential fact that do not mention its witness *)
let hcd_ex_free (th:thm) : thm list =
  let c = concl th in
  if not (is_exists c) then [] else
  let (v,b) = dest_exists c in
  let body = ASSUME b in
  mapfilter (fun f ->
    if free_in v (concl f) then failwith "dep" else CHOOSE (v,th) f)
    (hcd_conjuncts_of body);;

(* the conditionals of the post with psk = word 0 resolved *)
let hcd_psk_resolve (pool:thm list) (xc:thm list) : thm list =
  let psk0 = find (fun f -> aconv (concl f) `psk = word 0:int64`) pool in
  let cand = filter (fun f -> let c = concl f in is_cond c &&
      free_in `psk:int64` c) (xc @ pool) in
  mapfilter (fun f ->
    let f' = REWRITE_RULE [psk0; COND_CLAUSES] f in
    if aconv (concl f') (concl f) then failwith "same" else f') cand;;

(* the facts of the chain (the numbers of the contents of the connection) *)
let hcd_chain_conjs (pool:thm list) : thm list =
  let ch = find (hcd_head_is "S2N_HCPA_CHAIN") pool in
  hcd_conjuncts_of (CONV_RULE (REWR_CONV S2N_HCPA_CHAIN) ch);;

(* an equation of a list  ALL (\(k,l). elp x k l = elp y k l) [..]  at a    *)
(* range inside one of its pieces                                            *)
let hcd_range_eq (allth:thm) (k:int) (l:int) : thm =
  let eqs = hcd_conjuncts_of (CONV_RULE (DEPTH_CONV GEN_BETA_CONV)
              (PURE_REWRITE_RULE [ALL] allth)) in
  tryfind (fun e ->
    let (lh,rh) = dest_eq (concl e) in
    let (_,args) = strip_comb lh and (_,args2) = strip_comb rh in
    let x = el 0 args and pt = el 1 args and mt = el 2 args
    and y = el 0 args2 in
    let p = Num.int_of_num (dest_numeral pt)
    and m = Num.int_of_num (dest_numeral mt) in
    if p <= k && k + l <= p + m then
      (let th = SPECL [x;y;pt;mt;mk_small_numeral k;mk_small_numeral l]
                      S2N_HCD_EQ_SUB in
       let (_,rest) = dest_conj (lhand (concl th)) in
       MP th (CONJ e (hcd_arith rest)))
    else failwith "no") eqs;;

(* the handshake type after the callbacks is that of the entry, or with the  *)
(* retry bit (the closure of the callbacks and the bytes that are kept)      *)
let hcd_htype_rel (pool:thm list) (gname:string) : thm =
  let ccx_all = hcd_match_inst S2N_HCD_CCX_C0E pool in
  let e = hcd_range_eq ccx_all 2028 4 in
  let elp_ccx = lhs (concl e) in
  let closure = find (fun f -> let c = concl f in is_disj c &&
     (let (d1,d2) = dest_disj c in
      is_eq d1 && is_eq d2 && aconv (rhs d1) elp_ccx)) pool in
  let cl' = PURE_REWRITE_RULE [e] closure in
  let g = rhs (concl e) in
  let c0e = el 0 (snd(strip_comb g)) in
  let rdpool = find (fun f -> let c = concl f in is_eq c && aconv (rhs c) c0e
    &&
       (try aconv (lhs c)
              `read (memory :> bytes(conn:int64,4280)) (s0:armstate)`
        with _ -> false)) pool in
  let sub = ISPECL [`conn:int64`; c0e; `s0:armstate`; `2028`; `4`]
                   S2N_HCD_ENTRY_SUB in
  let (_,arith_t) = dest_conj (lhand (concl sub)) in
  let sub = CONV_RULE (DEPTH_CONV NUM_RED_CONV)
              (MP sub (CONJ rdpool (hcd_arith arith_t))) in
  let rd32 = ISPECL [`word_add conn (word 2028):int64`; `s0:armstate`]
                    S2N_HCD_RD32 in
  let rd32' = TRANS rd32 (AP_TERM `word:num->int32` sub) in
  let hsv = find (fun f -> let c = concl f in is_eq c && is_var (rand c) &&
     (try fst(dest_var(rand c)) = gname with _ -> false) &&
     is_comb (lhs c) && (try rator (lhs c) = `word:num->int32` with _ -> false)
       &&
     (try aconv (rator(rator(rand(lhs c)))) (rator(rator elp_ccx)) |> fun _ ->
       true
      with _ -> true)) pool in
  let e0 = rand (lhand (concl hsv)) in
  let pure = ISPECL [e0; g; lhs (concl rd32'); rand (concl hsv)]
                    S2N_HCD_HT_PURE in
  MP pure (CONJ cl' (CONJ (SYM rd32') hsv));;

(* conjunctions associated to the right (the lemmas state  A /\ B /\ C) *)
let hcd_assoc_variants (pool:thm list) : thm list =
  mapfilter (fun f ->
    if hcd_size (concl f) > 1500 then failwith "big" else
    let f' = PURE_ONCE_REWRITE_RULE [GSYM CONJ_ASSOC] f in
    if aconv (concl f') (concl f) then failwith "same" else f') pool;;

(* the suite chosen by the loop (the copy of the ghosts without prime): the *)
(* suite stored in the secure parameters is cs j and its bytes are csv j     *)
let hcd_suite_j (pool:thm list) : thm list =
  let fnd tm = find (fun f -> aconv (concl f) tm) pool in
  let eff = fnd `SND (res_a:num#int64) = s2n_sca_eff_gcc13_O2 (av0:byte)
    (cs:num->int64) (csv:num->num) (j:num)` in
  let av34 = fnd `val (av0:byte) = 34` in
  let e34 = MP (ISPECL [`av0:byte`; `cs:num->int64`; `csv:num->num`; `j:num`]
                       S2N_HCD_EFF34) av34 in
  let sndcs = TRANS eff e34 in
  let rdsec = fnd `read (memory :> bytes64 (sec:int64)) (s':armstate) = SND
    (res_a:num#int64)` in
  let f1 = TRANS rdsec sndcs in
  let jlt = fnd `(j:num) < val (ncs:int16)` in
  let sg = find (fun f -> try
      let c = concl f in
      is_forall c && free_in `s':armstate` c &&
      (let (v,b) = dest_forall c in
       is_imp b &&
       aconv (fst(dest_imp b)) (mk_binop `(<):num->num->bool` v `val
         (ncs:int16)`) &&
       is_conj (snd(dest_imp b)) &&
       can (find_term (fun t -> aconv t `csv:num->num`)) (snd(dest_imp b)))
      with _ -> false) pool in
  let sj = MP (SPEC `j:num` sg) jlt in
  [f1; CONJUNCT2 sj];;

(* the facts for S2N_HCC_SAME (the copy of the ghosts without prime) *)
let hcd_same_facts (pool:thm list) : thm list =
  let s0 = `s0:armstate` in
  let nne_t = `~(tls_ev_msgs (tls_g_tr g) = [])` in
  let sh = hcd_match_inst (hcd_fix S2N_HCD_SH_ALL ["s",s0]) pool in
  let sj = hcd_suite_j pool in
  let ht = hcd_htype_rel pool "htype2" in
  let rt = hcd_match_inst (hcd_fix S2N_HCC_RETRY ["tr",`tls_g_tr g`])
             (pool @ [ASSUME nne_t]) in
  let lt30 = find (fun f -> aconv (concl f)
    `val (read (memory :> bytes32 (word_add conn (word 2032))) s0) < 30`) pool
      in
  let lt31 = MP (ARITH_RULE `!n. n < 30 ==> n < 2 EXP 31` |>
                 SPEC `val (read (memory :> bytes32 (word_add conn (word
                   2032))) s0)`) lt30 in
  let c3 = CONJ (CONJUNCT1 rt) (CONJ (CONJUNCT2 rt) lt31) in
  let imp = DISCH nne_t c3 in
  let mnd = find (fun f -> aconv (concl f)
    `read (memory :> bytes32 (word_add conn (word 2032))) s0 = (mn:int32)`)
      pool in
  let imp' = PURE_REWRITE_RULE [mnd] imp in
  [sh; imp; imp'; ht] @ sj;;

(* HASHES: the suite of the connection at the exit is that of the entry when *)
(* the messages are not empty (the messages of a retry have a ServerHello: *)
(* the suite of S2N_HCC_SAME, and the entry choice) *)
let hcd_hashes_suite (pool:thm list) (same:thm) (sh0:thm) : thm =
  let nne_t = `~(tls_ev_msgs (tls_g_tr g) = [])` in
  let shape = find (fun f -> aconv (concl f)
    `S2N_HCP_MS_SHAPE (tls_ev_msgs (tls_g_tr g))`) pool in
  let ex = MP (ISPEC `tls_ev_msgs (tls_g_tr g)` S2N_HCD_MS_SH_EX)
              (CONJ shape (ASSUME nne_t)) in
  let eq = MP (ISPECL [`tls_ev_msgs (tls_g_tr g)`;
                       `s2n_conn_suite conn s':int16`;
                       `s2n_conn_suite conn s0:int16`] S2N_HCD_SUITE_EQ)
              (CONJ ex (CONJ same sh0)) in
  DISCH nne_t eq;;

(* the PRF algorithm of the suite read through the secure parameters at the  *)
(* exit is that of the connection (S2N_HCC_SUITE, and the atoms of the post) *)
let hcd_prf_fact (pool:thm list) (suite_cs:thm list) : thm =
  let fnd tm = find (fun f -> aconv (concl f) tm) pool in
  let scs_eq = fnd `read (memory :> bytes64 (sec:int64)) (s':armstate) =
    (scs:int64)` in
  let sn_eq = fnd `read (memory :> bytes64 (sec:int64)) (s':armstate) = SND
    (res_a:num#int64)` in
  let scs_sn = TRANS (SYM scs_eq) sn_eq in                (* scs = SND res_a *)
  let prf_atom = fnd `read (memory :> bytes32 (word_add (scs:int64) (word 96)))
    (s':armstate) = (prf:int32)` in
  let prf1 = PURE_REWRITE_RULE [scs_sn] prf_atom in
    (* read (SND res_a+96) = prf *)
  let sc = find (fun f -> let c = concl f in is_eq c &&
      aconv (lhs c) (lhs (concl prf1))) suite_cs in
  TRANS (SYM prf1) sc;;

(* equalities between two facts about the same read:  read A s = x  and      *)
(* read A s = t  give  x = t  (x a variable): the values of the ghosts       *)
let hcd_eq_closure (pool:thm list) : thm list =
  let reads = filter (fun f -> let c = concl f in is_eq c && hcd_size c < 120
    &&
      (try fst(dest_const(fst(strip_comb(lhs c)))) = "read" with _ -> false) &&
      (try let r = lhs c in is_var (rand r) with _ -> false)) pool in
  flat (map (fun f1 ->
    let c1 = concl f1 in
    if not (is_var (rhs c1)) then [] else
    mapfilter (fun f2 ->
      let c2 = concl f2 in
      if f2 == f1 || not (aconv (lhs c1) (lhs c2)) || aconv (rhs c1) (rhs c2)
      then failwith "no" else
      TRANS (SYM f1) f2) reads) reads);;

(* ------------------------------------------------------------------------- *)
(* The two copies of the hello (the statement's ghosts and the witnesses of  *)
(* the post) are decodings of the same bytes l: the components are equal.    *)
(* The facts of the primed copy are rewritten to the unprimed names, and the *)
(* hello names are no longer core names of the copies.                       *)
(* ------------------------------------------------------------------------- *)

let hcd_hello_eqs (pool:thm list) : thm list =
  let decs = filter (fun th -> let c = concl th in is_eq c &&
     (try fst(dest_const(fst(strip_comb(lhs c)))) =
       "s2n_get_client_hello_gcc13_O2"
      with _ -> false)) pool in
  match decs with
    [a;b] ->
      let t = TRANS (SYM a) b in
      let inj = injectivity "tls_client_hello" in
      let t' = PURE_REWRITE_RULE [option_INJ; PAIR_EQ; inj] t in
      let cs = CONJUNCTS t' in
      (* orient: primed on the left *)
      map (fun th -> let c = concl th in
             let (l,r) = dest_eq c in
             let isp v = (try let n = fst(dest_var v) in
                              String.sub n (String.length n - 1) 1 = "'" with _
                                -> false) in
             if isp l then th else if isp r then SYM th else th) cs
  | _ -> failwith "hcd_hello_eqs: two decodes expected";;

let hcd_unify_hello (pool:thm list) : thm list =
  let eqs = hcd_hello_eqs pool in
  let isp v = (try let n = fst(dest_var v) in
                   String.sub n (String.length n - 1) 1 = "'" with _ -> false)
                     in
  let eqs = filter (fun th -> isp (lhs (concl th))) eqs in
  let pool' = map (fun th ->
    if exists (fun e -> free_in (lhs (concl e)) (concl th)) eqs
    then PURE_REWRITE_RULE eqs th else th) pool in
  pool' @ eqs;;

(* hello names are no longer copy names *)
let hcd_core_names = ["ccx";"ccp";"c0";"cci"];;

let hcd_copy_vars (pool:thm list) : term list * term list =
  let vs = freesl (map concl pool) in
  let find_v n = find (fun v -> fst(dest_var v) = n) vs in
  let primed = mapfilter (fun n -> find_v (n ^ "'")) hcd_core_names in
  let unprimed = mapfilter (fun n -> find_v n) hcd_core_names in
  (primed,unprimed);;

let hcd_copy_pool (pool:thm list) (primed_copy:bool) : thm list =
  let (p,u) = hcd_copy_vars pool in
  let avoid = if primed_copy then u else p in
  filter (fun th -> not (exists (fun v -> free_in v (concl th)) avoid)) pool;;

(* ------------------------------------------------------------------------- *)
(* Derivations of the conjuncts that the pool lacks (plugins of the
   matcher): *)
(* each takes a determined conjunct and returns a theorem of it from the    *)
(* facts of the pool of the step.                                            *)
(* ------------------------------------------------------------------------- *)

(* a fact of the pool: the conjunct itself, or an instance of a quantified   *)
(* fact *)
let hcd_find_fact (pool:thm list) (tm:term) : thm =
  try find (fun f -> aconv (concl f) tm) pool
  with Failure _ ->
    tryfind (fun f ->
      let c = concl f in
      if not (is_forall c) then failwith "no" else
      let (vs,b) = strip_forall c in
      let inst = term_match [] b tm in
      let f' = SPECL vs f in
      let f'' = INSTANTIATE inst f' in
      if aconv (concl f'') tm then f'' else failwith "no") pool;;

let rec hcd_conj_from (pool:thm list) (tm:term) : thm =
  if is_conj tm then CONJ (hcd_conj_from pool (lhand tm)) (hcd_conj_from pool
    (rand tm))
  else hcd_find_fact pool tm;;

let hcd_plugin_pool : thm list ref = ref [];;
let hcd_plugin_list : (term -> thm) list ref = ref [];;
let hcd_plugin_memo : (term * thm option) list ref = ref [];;

let hcd_run_plugins (c:term) : thm option =
  try snd (find (fun (t,_) -> aconv t c) !hcd_plugin_memo)
  with Failure _ ->
    let r = (try Some (tryfind (fun p -> p c) !hcd_plugin_list)
             with Failure _ -> None) in
    let r = (match r with
               Some th when aconv (concl th) c -> r
             | _ -> None) in
    hcd_plugin_memo := (c,r) :: !hcd_plugin_memo; r;;

(* !vs. A ==> C with C from the pool (the guard is not needed) *)
let hcd_plugin_guard (c:term) : thm =
  let (vs,b) = strip_forall c in
  if not (is_imp b) then failwith "no" else
  let (a,cc) = dest_imp b in
  let cth = hcd_conj_from !hcd_plugin_pool cc in
  GENL vs (DISCH a cth);;

let () = hcd_plugin := hcd_run_plugins;;

(* ------------------------------------------------------------------------- *)
(* Normalisation of a conjunct (lets, offsets 0, the ghost names of the      *)
(* atoms of the pool) and a small prover from the facts of the pool.         *)
(* ------------------------------------------------------------------------- *)

let hcd_is_word_val (t:term) : bool =
  (try let (f,a) = dest_comb t in
       (try fst(dest_const f) = "word" with _ -> false) &&
       (try fst(dest_const(fst(dest_comb a))) = "val" with _ -> false)
   with _ -> false);;

let hcd_atom_rules (pool:thm list) : thm list =
  filter (fun th -> let c = concl th in is_eq c &&
     not (hcd_is_word_val (rhs c)) &&
     (try fst(dest_const(fst(strip_comb(lhs c)))) = "read" with _ -> false) &&
     (let r = rhs c in not (free_in `s':armstate` r) &&
                       not (free_in `s0:armstate` r)) &&
     (free_in `s':armstate` (lhs c) || free_in `s0:armstate` (lhs c))) pool;;

let hcd_norm_rules : thm list ref = ref [];;

let hcd_norm_conv (c:term) : thm =
  (PURE_REWRITE_CONV [LET_DEF; LET_END_DEF; WORD_ADD_0] THENC
   DEPTH_CONV GEN_BETA_CONV THENC
   PURE_REWRITE_CONV (WORD_ADD_0 :: !hcd_norm_rules)) c;;

(* a fact !vs. A ==> C of the pool whose conclusion C matches the target; *)
(* the antecedent is proved by the caller's prover *)
let hcd_find_imp (prove:term -> thm) (pool:thm list) (tm:term) : thm =
  tryfind (fun f ->
    let c = concl f in
    let (vs,b) = strip_forall c in
    if not (is_imp b) then failwith "no" else
    let (a,cc) = dest_imp b in
    let inst = term_match [] cc tm in
    let f' = INSTANTIATE inst (SPECL vs f) in
    let (a',cc') = dest_imp (concl f') in
    if not (aconv cc' tm) then failwith "no" else
    MP f' (prove a')) pool;;

let rec hcd_mini (pool:thm list) (tm:term) : thm =
  if tm = `T` then TRUTH
  else if is_conj tm then
    CONJ (hcd_mini pool (lhand tm)) (hcd_mini pool (rand tm))
  else if is_disj tm then
    (try DISJ1 (hcd_mini pool (lhand tm)) (rand tm)
     with Failure _ -> DISJ2 (lhand tm) (hcd_mini pool (rand tm)))
  else if is_imp tm then
    (let (a,c) = dest_imp tm in
     let ath = ASSUME a in
     let parts = (if is_conj a then CONJUNCTS ath else [ath]) in
     DISCH a (hcd_mini (parts @ pool) c))
  else if is_forall tm then
    (let (v,b) = dest_forall tm in GEN v (hcd_mini pool b))
  else if is_eq tm && lhs tm = rhs tm then REFL (lhs tm)
  else (try hcd_find_fact pool tm
        with Failure _ -> hcd_find_imp (hcd_mini pool) pool tm);;

(* the conjunct is proved after its normalisation *)
let hcd_plugin_norm (c:term) : thm =
  let th = hcd_norm_conv c in
  let c' = rand (concl th) in
  let th' = hcd_mini !hcd_plugin_pool c' in
  EQ_MP (SYM th) th';;

(* normalisation with chosen rules *)
let hcd_norm_with (rules:thm list) (c:term) : thm =
  (PURE_REWRITE_CONV [LET_DEF; LET_END_DEF; WORD_ADD_0] THENC
   DEPTH_CONV GEN_BETA_CONV THENC
   PURE_REWRITE_CONV (WORD_ADD_0 :: rules) THENC
   DEPTH_CONV BETA_CONV) c;;

let hcd_prove_with (rules:thm list) (pool:thm list) (c:term) : thm =
  let th = hcd_norm_with rules c in
  let c' = rand (concl th) in
  EQ_MP (SYM th) (hcd_mini pool c');;

(* a fact of the pool by an exact term (with the conjunct strings parsed) *)
let hcd_fact (pool:thm list) (s:string) : thm =
  hcd_find_fact pool (parse_term s);;

(* HCP_SUITE: the suite pointer stored is the one chosen (in the table of
   the *)
(* policy and with the field at 48 not NULL) *)
let hcd_pl_suite (c:term) : thm =
  let pool = !hcd_plugin_pool in
  let f1 = hcd_fact pool "read (memory :> bytes64 (word_add (conn:int64) \
    (word 176))) (s':armstate) = (sec:int64)" in
  let f2 = hcd_fact pool "read (memory :> bytes64 (sec:int64)) (s':armstate) \
    = SND (res_a:num#int64)" in
  hcd_prove_with [f1; f2] pool c;;

(* the ghost functions defined by lambdas: g = \x. e or \x. e = g *)
let hcd_fun_rules (pool:thm list) : thm list =
  mapfilter (fun th ->
    let c = concl th in
    if not (is_eq c) then failwith "no" else
    let (l,r) = dest_eq c in
    if is_var l && is_abs r then th
    else if is_abs l && is_var r then SYM th
    else failwith "no") pool;;

let hcd_plugin_norm2 (c:term) : thm =
  let pool = !hcd_plugin_pool in
  let atoms = hcd_atom_rules pool in
  try hcd_prove_with atoms pool c
  with Failure _ -> hcd_prove_with (atoms @ hcd_fun_rules pool) pool c;;



(* the plugins, the specific ones before the general one *)


(* ------------------------------------------------------------------------- *)
(* Facts of the pool by a pattern string: the free variables of the string   *)
(* are those of the pool with the same name (their types are taken from it). *)
(* ------------------------------------------------------------------------- *)

let hcd_parse (pool:thm list) (s:string) : term =
  let tm = parse_term s in
  let pv = freesl (map concl pool) in
  let find_pv v = find (fun u -> fst(dest_var u) = fst(dest_var v)) pv in
  let tyinst =
    itlist (fun v acc ->
      try type_match (type_of v) (type_of (find_pv v)) acc
      with Failure _ -> acc) (frees tm) [] in
  let tm1 = inst tyinst tm in
  let sub = mapfilter (fun v -> let u = find_pv v in
                         if u = v then failwith "same" else (u,v)) (frees tm1)
                           in
  vsubst sub tm1;;

let hcd_pf (pool:thm list) (s:string) : thm =
  let tm = hcd_parse pool s in
  try hcd_find_fact pool tm
  with Failure _ ->
    failwith ("hcd_pf: not in the pool: " ^ hcd_short 200 (hcd_flat
      (string_of_term tm)));;

(* ------------------------------------------------------------------------- *)
(* Utilities of the chain that the derivations of the earlier parts use.     *)
(* ------------------------------------------------------------------------- *)

let hcd_pres_ref : thm ref = ref TRUTH;;

let hcd_fxs (th:thm) : thm =
  try hcd_fix th ["s0",`s0:armstate`; "s1",`s':armstate`; "s",`s':armstate`]
  with _ -> th;;

let hcd_adds (pool:thm list) (th:thm) : thm list =
  pool @ [th] @ hcd_conjuncts_of th;;

let hcd_butlast_n (k:int) (l:term list) : term list =
  let rec take n l = if n = 0 then [] else (match l with [] -> [] | x::r -> x
    :: take (n-1) r) in
  take k l;;

(* the presence iff of the primed table, from the instance of a204's lemma  *)
(* (the temporary fact when the pool has none)                              *)
let hcd_find_pres (pool:thm list) : thm =
  try find (fun th -> let c = concl th in is_forall c &&
        (let (_,b) = dest_forall c in is_imp b) &&
        exists (fun v -> try fst(dest_var v) = "pt''" with _ -> false) (frees
          c) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
          "S2N_KT_IANA")) c &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
          "S2N_KT_PRES")) c) pool
  with Failure _ ->
    if !hcd_final then failwith "hcd_find_pres: no presence fact"
    else !hcd_pres_ref;;

(* ------------------------------------------------------------------------- *)
(* Derivations of the inputs of the lemmas of the layers (plugins).          *)
(* ------------------------------------------------------------------------- *)

(* the read of k bytes at the offset k of a region fact  read (bytes(a,n)) s *)
(* = d, as a word equation at the address a + k                              *)
let hcd_win_word (wf:thm) (k:int) (l:int) : thm =
  let (lh,d) = dest_eq (concl wf) in
  let x = rand (rator lh) in
  let p = rand (rand x) in
  let (a,n) = dest_pair p in
  let s = rand lh in
  let th = SPECL [a; n; s; d; mk_small_numeral k; mk_small_numeral l]
                 S2N_HCD_WIN_SUB in
  let arith = hcd_arith (rand (lhand (concl th))) in
  let th = MP th (CONJ wf arith) in
  let rd = (match l with 8 -> S2N_HCD_RD64 | 4 -> S2N_HCD_RD32
                       | 2 -> S2N_HCD_RD16 | _ -> S2N_HCD_RD8) in
  let w = (match l with 8 -> `word:num->int64` | 4 -> `word:num->int32`
                      | 2 -> `word:num->int16` | _ -> `word:num->byte`) in
  let addr = mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
                     mk_comb(`word:num->int64`,mk_small_numeral k)) in
  let r = ISPECL [addr; s] rd in
  let e = TRANS r (AP_TERM w th) in
  CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (PURE_REWRITE_RULE [S2N_HCD_WADD2] e);;

(* CERT: if one of the match flags of the server name is not 0 the hello has *)
(* a server_name extension (from the conclusions of S2N_HCPA_SNI)            *)
let hcd_pl_cert0 (c:term) : thm =
  let pool = !hcd_plugin_pool in
  (match c with
     Comb(Comb(Const("==>",_),a),b) ->
       if not (is_neg a && is_neg b) then failwith "no"
   | _ -> failwith "no");
  if not (can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "tls_ext_server_name")) c)
  then failwith "no" else
  let f1 = hcd_pf pool "read (memory :> bytes8 (word_add conn (word 2128))) \
    s' = word 0 ==> read (memory :> bytes8 (word_add conn (word 1504))) s' = \
    word 0 /\\ read (memory :> bytes8 (word_add conn (word 1505))) s' = word 0"
    in
  let f2 = hcd_pf pool "~(read (memory :> bytes8 (word_add conn (word 2128))) \
    s' = word 0) ==> (?dx h r. tls_ch_ext (tls_ch_repair (ClientHello hv hr \
    hsid hcs hcm hes)) (word 0) = SOME dx /\\ s2n_get_server_name_gcc13_O2 dx \
    = SOME(h,r) /\\ ~(h = []) /\\ LENGTH h < 256 /\\ read (memory :> bytes8 \
    (word_add conn (word 2128))) s' = HD h)" in
  let wf = hcd_pf pool "read (memory :> bytes (word_add conn (word 1440),66)) \
    s' = win2'" in
  let e1 = hcd_win_word wf 64 1 and e2 = hcd_win_word wf 65 1 in
  let g1 = hcd_pf pool "word (s2n_elp_bytes_gcc13_O2 win2' 64 1) = fex6'" in
  let g2 = hcd_pf pool "word (s2n_elp_bytes_gcc13_O2 win2' 65 1) = fwc6'" in
  TAC_PROOF(([], c),
    MAP_EVERY ASSUME_TAC [f1; f2; e1; e2; g1; g2] THEN
    REWRITE_TAC[tls_ext_server_name] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `read (memory :> bytes8 (word_add conn (word 2128))) s' =
      word 0:byte` THENL
     [FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
         can (find_term (fun t -> t = `1504`)) (concl th)
         then MP_TAC(MP th (ASSUME `read (memory :> bytes8 (word_add conn (word
           2128))) s' = word 0:byte`)) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> if is_neg(concl th) &&
         is_conj(rand(concl th)) then
         MP_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
         is_neg(lhand(concl th)) then
         MP_TAC(MP th (ASSUME `~(read (memory :> bytes8 (word_add conn (word
           2128))) s' = word 0:byte)`)) else NO_TAC) THEN
      STRIP_TAC THEN
      UNDISCH_TAC `tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm
        hes)) (word 0) = NONE` THEN
      ASM_REWRITE_TAC[option_DISTINCT]]);;

(* two names of the same read: the equations between them (read X s = a and  *)
(* read X s = b give a = b)                                                  *)
let hcd_atom_unify (pool:thm list) : thm list =
  let atoms = filter (fun th -> let c = concl th in is_eq c &&
      (try fst(dest_const(fst(strip_comb(lhs c)))) = "read" with _ -> false) &&
      hcd_size c < 80) pool in
  let rec groups acc l =
    match l with
      [] -> acc
    | th::r ->
        let lh = lhs (concl th) in
        let (same,others) = partition (fun t -> aconv (lhs (concl t)) lh) r in
        groups ((th::same)::acc) others in
  let gs = groups [] atoms in
  flat (map (fun g ->
    match g with
      th0::rest ->
        mapfilter (fun th ->
          let a = rhs (concl th0) and b = rhs (concl th) in
          if aconv a b then failwith "same" else TRANS (SYM th0) th) rest
    | [] -> []) gs);;

(* the initial crypto parameters block is read the same at the exit *)
let hcd_ini_kept (pool:thm list) : thm list =
  let pick nm = find (fun f -> hcd_head_is nm f && hcd_at_s0 f) pool in
  let heap = hcd_unfold_fact s2n_int_heap (pick "s2n_int_heap") in
  let own = find (fun f -> let c = concl f in
      (try fst(dest_const(rator(rator c))) = "PAIRWISE" with _ -> false) &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "s2n_owned")) c) heap in
  let pool1 = pool @ [own] in
  let mem = hcd_match_inst S2N_HCD_INI_OWNED_MEM pool1 in
  let apart = hcd_match_inst S2N_HCD_INI_SEC_APART pool1 in
  let ini = `read (memory :> bytes64 (word_add (conn:int64) (word 168)))
    (s0:armstate)` in
  let refl = ISPECL [ini; `952`] CONTAINED_REFL in
  let same = hcd_match_inst
    (hcd_partial_inst S2N_HCD_OWNED_SAME
       [ini,`p:int64`; `952`,`m:num`; ini,`a:int64`; `952`,`k:num`])
    (pool1 @ [mem; apart; refl]) in
  [mem; apart; refl; same];;

(* the key share extension of the hello that is not in an exit class, and    *)
(* the presence of the extension 2 in the table of the parse                 *)
let hcd_noexit (pool:thm list) : thm =
  hcd_match_inst S2N_HCD_NOEXIT pool;;

let hcd_ks_derive (pool:thm list) : thm list =
  let nx = hcd_noexit pool in
  let hd = hcd_match_inst S2N_HCD_HRR_DISJ pool in
  let ksp = hcd_match_inst S2N_HCD_KS_PRESENT (pool @ [nx; hd]) in
  let pres = hcd_find_pres pool in
  let p2 = MP (SPEC `2` pres) (EQT_ELIM(NUM_REDUCE_CONV `2 < 20`)) in
  let p2' = REWRITE_RULE [CONJUNCT2 S2N_HCD_KT_IANA12;
                          GSYM tls_ext_key_share] p2 in
  let pr2 = MP (snd(EQ_IMP_RULE p2')) ksp in
  [nx; hd; ksp; p2'; pr2];;

(* the unfolded hypotheses of the K/T closure *)
let hcd_hyp_unfold (pool:thm list) : thm list =
  flat (map (fun f -> hcd_conjuncts_of (REWRITE_RULE [S2N_KT_HYP] f))
          (filter (hcd_head_is "S2N_KT_HYP") pool));;

(* the algorithm of the scheme stored: the post of the selection has it as a *)
(* witness alg (the tie: alg is the field of the scheme of the preferences   *)
(* that is stored), which is the field read at the exit state; the facts     *)
(* about alg become facts about that read                                    *)
let hcd_alg_elim (pool:thm list) : thm list =
  let tr = find (fun f -> let c = concl f in is_forall c &&
      (let (_,b) = dest_forall c in is_imp b && is_conj (rand b) &&
         exists (fun v -> try fst(dest_var v) = "a_count" with _ -> false)
                (frees c) &&
         can (find_term (fun t -> t = `a_alg:num->int32`)) c)) pool in
  let exs = filter (fun th -> let c = concl th in is_exists c &&
      (try fst(dest_var(fst(dest_exists c))) = "alg" with _ -> false)) pool in
  flat (map (fun ex ->
    let (alg,body) = dest_exists (concl ex) in
    let cs = conjuncts body in
    let tie = last cs in
    let (iv,tb) = dest_exists tie in
    let tcs = conjuncts tb in
    let x = lhs (el 1 tcs) in
    let y = vsubst [x,`x:int64`]
      `read (memory :> bytes32 (word_add (x:int64) (word 20))) (s':armstate)`
        in
    let e = TAC_PROOF(([], mk_imp(tie, mk_eq(alg,y))),
      DISCH_THEN(X_CHOOSE_THEN iv STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC iv tr) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ACCEPT_TAC(SYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
        th)))))) in
    let bth = ASSUME body in
    let cj = CONJUNCTS bth in
    let eq = MP e (last cj) in
    mapfilter (fun c ->
      if not (free_in alg (concl c)) then failwith "no" else
      let c' = PURE_REWRITE_RULE [NOT_LE] (REWRITE_RULE [eq] c) in
      CHOOSE (alg,ex) c') (butlast cj)) exs);;


(* the plugins, the specific ones before the general one *)
let () = hcd_plugin_list := [hcd_plugin_guard; hcd_pl_suite; hcd_pl_cert0;
                             hcd_plugin_norm2];;

(* ------------------------------------------------------------------------- *)
(* The key share facts of a hello after a HelloRetryRequest: the facts of    *)
(* the K/T closure about the extension 2 as the hypotheses of               *)
(* S2N_HCD_RECV_KS (the presence iff, the key shares decode, the count of    *)
(* the shares after the retry, the retry bit of the entry, the data of the   *)
(* extension).                                                               *)
(* ------------------------------------------------------------------------- *)

(* the equation iana 2 = tls_ext_key_share, from the static table *)
let hcd_iana2 (pool:thm list) : thm =
  let st = find (fun f -> hcd_head_is "S2N_KT_STATIC" f) pool in
  let cs = hcd_conjuncts_of (REWRITE_RULE [S2N_KT_STATIC] st) in
  let fa = find (fun f -> let c = concl f in is_forall c) cs in
  let i2 = MP (SPEC `2` fa) (EQT_ELIM(NUM_REDUCE_CONV `2 < 20`)) in
  let e = CONJUNCT1 i2 in                       (* iana 2 = S2N_KT_IANA 2 *)
  let k = CONJUNCT2 S2N_HCD_KT_IANA12 in         (* S2N_KT_IANA 2 = word 51 *)
  let t = TRANS (TRANS e k) (SYM tls_ext_key_share) in
  t;;

(* the K/T fact  PRES pt 2 ==> ?ks (vc). get d = SOME(ks,[]) /\ ..  weakened *)
let hcd_pe_weaken (th:thm) : thm =
  let c = concl th in
  let (p,ex) = dest_imp c in
  let rec strip t = if is_exists t then strip (snd (dest_exists t)) else t in
  let (ks,_) = dest_exists ex in
  let body = strip ex in
  let get = el 0 (conjuncts body) in
  let goal = mk_imp(p, mk_exists(ks, get)) in
  TAC_PROOF(([],goal), MESON_TAC[th]);;

(* the word of the bytes 2028 of the connection after the callbacks is the   *)
(* handshake type of the entry (the bytes that the parse and the callbacks   *)
(* keep): word(elp ccx 2028 4) = read (bytes32 (conn+2028)) s0               *)
let hcd_ccx_w32 (pool:thm list) : thm =
  let ccx_all = hcd_match_inst S2N_HCD_CCX_C0E pool in
  let e = hcd_range_eq ccx_all 2028 4 in
  let g = rhs (concl e) in
  let c0e = el 0 (snd(strip_comb g)) in
  let rdpool = find (fun f -> let c = concl f in is_eq c && aconv (rhs c) c0e
    &&
       (try aconv (lhs c)
              `read (memory :> bytes(conn:int64,4280)) (s0:armstate)`
        with _ -> false)) pool in
  let sub = ISPECL [`conn:int64`; c0e; `s0:armstate`; `2028`; `4`]
                   S2N_HCD_ENTRY_SUB in
  let (_,arith_t) = dest_conj (lhand (concl sub)) in
  let sub = CONV_RULE (DEPTH_CONV NUM_RED_CONV)
              (MP sub (CONJ rdpool (hcd_arith arith_t))) in
  let rd32 = ISPECL [`word_add conn (word 2028):int64`; `s0:armstate`]
                    S2N_HCD_RD32 in
  let rd32' = TRANS rd32 (AP_TERM `word:num->int32` sub) in
  TRANS (AP_TERM `word:num->int32` e) (SYM rd32');;

let hcd_recv_ks_facts (pool:thm list) : thm list =
  let pp = hcd_copy_pool pool true in
  let is_pres2 t = (try fst(dest_const(fst(strip_comb t))) = "S2N_KT_PRES" &&
                        rand t = `2` with _ -> false) in
  let pe_full = find (fun th -> let c = concl th in is_imp c &&
      is_pres2 (lhand c) && is_exists (rand c)) pp in
  let pe = hcd_pe_weaken pe_full in
  let ia = hcd_iana2 pp in
  let w32 = hcd_ccx_w32 pp in
  (* the bit 4 of the type at the entry, after a retry *)
  let msn = `~(tls_ev_msgs (tls_g_tr g) = [])` in
  let rt = find (fun f -> let c = concl f in is_imp c && aconv (lhand c) msn &&
      is_conj (rand c) &&
      (try fst(dest_const(fst(strip_comb(lhand(rand c))))) = "bit"
       with _ -> false)) pool in
  let b4goal = mk_imp(msn,
    mk_comb(mk_comb(`bit:num->int32->bool`,`4`),
            mk_comb(`word:num->int32`,
              lhs (concl w32 |> fun _ -> concl w32) |> fun _ ->
              rand (lhs (concl w32))))) in
  let b4 = TAC_PROOF(([],b4goal),
    REWRITE_TAC[w32] THEN DISCH_TAC THEN
    MP_TAC(MP rt (ASSUME msn)) THEN MESON_TAC[]) in
  (* the data of the extension *)
  let dec = find (fun th -> let c = concl th in is_eq c &&
      (try fst(dest_const(fst(strip_comb(lhs c)))) =
             "s2n_get_client_hello_gcc13_O2" with _ -> false)) pp in
  let (hello,hrest) = dest_pair (rand (rand (concl dec))) in
  let l = rand (lhs (concl dec)) in
  let args = snd(strip_comb hello) in
  let ex = SPECL ([l] @ args @ [hrest]) S2N_HCD_EXTD_EQ in
  let edgoal = `!dd:byte list. tls_ch_ext (tls_ch_repair (ClientHello
    (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list) (hcm:byte list)
    (hes:tls_exts option))) tls_ext_key_share = SOME dd ==> S2N_CHV2_EXTD
    (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO (l:byte list))) ((iana:num->int16) 2) =
    dd` in
  let ed = TAC_PROOF(([],edgoal),
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ia] THEN
    MATCH_MP_TAC ex THEN CONJ_TAC THENL
     [ACCEPT_TAC dec; FIRST_ASSUM ACCEPT_TAC]) in
  [pe; ia; b4; ed];;

(* ------------------------------------------------------------------------- *)
(* The key exchange block at the exit state: the closure facts of the key    *)
(* share callback with the verdicts of the model (S2N_KT_RS2) in the old     *)
(* shape of the lemmas of the layers (a free list of verdicts vc).           *)
(* ------------------------------------------------------------------------- *)

(* PRES pt 2 ==> ?ks. dec /\ x = fold .. (zip ks (MAP f ks))  gives the old  *)
(* shape  PRES pt 2 ==> ?ks vc. dec /\ LENGTH vc = LENGTH ks /\ x = fold ..  *)
let hcd_weaken_vc (th:thm) : thm =
  let c = concl th in
  let (p,ex) = dest_imp c in
  let (ks,body) = dest_exists ex in
  let cs = conjuncts body in
  let eq = last cs in
  let fold = rhs eq in
  let zip = last (snd (strip_comb fold)) in
  let vc = last (snd (strip_comb zip)) in
  let vcv = mk_var("vc", type_of vc) in
  let eq' = subst [vcv, vc] eq in
  let dec = el 0 cs in
  let tgt = list_mk_conj [dec;
              mk_eq(mk_comb(`LENGTH:bool list->num`,vcv),
                    mk_comb(`LENGTH:(int16#byte list)list->num`,ks));
              eq'] in
  let goal = mk_imp(p, mk_exists(ks, mk_exists(vcv, tgt))) in
  TAC_PROOF(([],goal),
    DISCH_THEN(fun pth -> X_CHOOSE_THEN ks STRIP_ASSUME_TAC (MP th pth)) THEN
    EXISTS_TAC ks THEN EXISTS_TAC vc THEN
    ASM_REWRITE_TAC[LENGTH_MAP]);;

let hcd_vc_old (pool:thm list) : thm list =
  let is_new th =
    let c = concl th in
    is_imp c &&
    (try let (p,ex) = dest_imp c in
         fst(dest_const(fst(strip_comb p))) = "S2N_KT_PRES" && rand p = `2` &&
         is_exists ex && not (is_exists (snd (dest_exists ex))) &&
         (let cs = conjuncts (snd (dest_exists ex)) in
          length cs = 2 &&
          (try fst(dest_const(fst(strip_comb(rhs(last cs))))) =
                 "s2n_key_share_curve_gcc13_O2" with _ -> false) &&
          can (find_term (fun t -> is_const t && fst(dest_const t) = "MAP"))
              (rhs (last cs)))
     with _ -> false) in
  mapfilter hcd_weaken_vc (filter is_new pool);;

(* ------------------------------------------------------------------------- *)
(* The key exchange block at the exit state: the premises of S2N_HCC_KEX    *)
(* from the facts of the primed copy of the pool (the connection after the  *)
(* callbacks ccp' of the post of the call), and the conclusion resolved with *)
(* the exit class.  The two environment hypotheses H_ACC and H_RETRY and the *)
(* tie of the contents of AWS-LC's region to the callbacks of the post are  *)
(* named gaps of the development (logged by hcd_gap_fact).                  *)
(* ------------------------------------------------------------------------- *)

let hcd_gap_fact (tm:term) : thm =
  if !hcd_final then
    failwith ("hcd_gap_fact: " ^ hcd_short 300 (string_of_term tm)) else
  (hcd_oracle_log := tm :: !hcd_oracle_log;
   ASSUME tm);;

let hcd_kex_derive (pp:thm list) : thm list =
  let chs = `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)` in
  let f_ksp = hcd_pf pp "~(tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid \
    hcs hcm hes)) tls_ext_key_share = NONE)" in
  let f_ed = hcd_pf pp "forall dd. tls_ch_ext (tls_ch_repair (ClientHello hv \
    hr hsid hcs hcm hes)) tls_ext_key_share = SOME dd ==> S2N_CHV2_EXTD \
    (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l)) (iana 2) = dd" in
  let f_pres = hcd_pf pp "S2N_KT_PRES pt'' 2" in
  let f_wk = hcd_pf pp "S2N_KT_PRES pt'' 2 ==> (exists ks. \
    s2n_get_key_shares_gcc13_O2 (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS \
    (S2N_HSL_CH_HELLO l)) (iana 2)) = SOME (ks,[]))" in
  let f_keys = hcd_pf pp "forall ks r. s2n_get_key_shares_gcc13_O2 \
    (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l)) (iana 2)) = SOME \
    (ks,r) ==> S2N_KT_KEYS (val ecnt) ecv eids cvnid kv pt ks ccp' m''" in
  let ex_goal = parse_term "?ks. tls_ch_shares (tls_ch_repair (ClientHello hv \
    hr hsid hcs hcm hes)) = SOME ks" in
  let ex_shares = TAC_PROOF(([], ex_goal),
    MP_TAC(MP f_wk f_pres) THEN
    DISCH_THEN(X_CHOOSE_THEN `ks:(int16#byte list)list` ASSUME_TAC) THEN
    MP_TAC(ISPEC `tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm
      hes)) tls_ext_key_share` (cases "option")) THEN
    STRIP_TAC THENL
     [MP_TAC f_ksp THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ks:(int16#byte list)list` THEN
      MATCH_MP_TAC(SPECL [chs; `a:byte list`; `ks:(int16#byte list)list`]
        S2N_CHB_SHARES_OF) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPEC `a:byte list` f_ed) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
        FIRST_ASSUM ACCEPT_TAC]]) in
  let f1 = SELECT_RULE ex_shares in
  let ks0 = rand (rand (concl f1)) in
  let d0 = TAC_PROOF(([], mk_eq(`s2n_get_key_shares_gcc13_O2 (S2N_CHV2_EXTD
    (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l)) (iana 2))`,
                              mk_comb(`SOME:(((int16#byte list)list)#(byte
                                list))->(((int16#byte list)list)#(byte
                                list))option`, mk_pair(ks0,`[]:byte list`)))),
    MP_TAC(MATCH_MP S2N_CHB_SHARES f1) THEN STRIP_TAC THENL
     [MP_TAC f_ksp THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `d:byte list` f_ed) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC]) in
  let k0 = MP (SPECL [ks0; `[]:byte list`] f_keys) d0 in
  [f1; d0; k0];;

let hcd_kex_derive2 (pp:thm list) : thm list =
  let [f1; d0; k0] = hcd_kex_derive pp in
  let ks0 = rand (rand (concl f1)) in
  let chs = `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)` in
  let kunf = REWRITE_RULE [S2N_KT_KEYS] k0 in
  let [a1; a2] = CONJUNCTS kunf in
  (* the splice fact of the first piece at the exit *)
  let f31 = find (fun th -> let c = concl th in is_eq c &&
      aconv (lhs c) `read (memory :> bytes (word_add conn (word 4),900)) s'` &&
      (try fst(dest_const(fst(strip_comb(rhs c)))) = "s2n_prch_splice_gcc13_O2"
       with _ -> false)) pp in
  let (_,sargs) = strip_comb (rhs (concl f31)) in
  let c1v = el 0 sargs in
  let items = dest_list (el 3 sargs) in
  let v_of e = snd (dest_pair (snd (dest_pair e))) in
  let v1 = v_of (el 0 items) and v2 = v_of (el 1 items) and v3 = v_of (el 2
    items) in
  let c1eq = SYM (find (fun th -> aconv (concl th)
     (mk_eq(c1v, `s2n_elp_bytes_gcc13_O2 ccp' 4 900`))) pp) in
  let piece k =
    let th = SPECL [`conn:int64`; `s':armstate`; c1v; v1; v2; v3; `ccp':num`;
                    mk_small_numeral k] S2N_HCD_PIECE_RD in
    let cs = conjuncts (lhand (concl th)) in
    let th' = MP th (end_itlist CONJ [f31; c1eq; hcd_arith (el 2 cs);
                                      hcd_arith (el 3 cs)]) in
    CONV_RULE (DEPTH_CONV NUM_ADD_CONV) th' in
  let r648 = piece 644 and r656 = piece 652 in
  let r600 = MP (SPECL [`conn:int64`; c1v; v1; v2; v3; `s':armstate`]
                       S2N_HCD_CURVE_STORED) f31 in
  [f1; d0; k0; a1; a2; f31; r648; r656; r600];;

(* the table of the static objects of the image, from the environment at s0 *)
let hcd_static_tab (pp:thm list) : thm =
  let env0 = hcd_pf pp "s2n_srv_env pc imp hs12 sm12 s0" in
  find (fun th -> aconv (concl th) `s2n_lib_static_tab pc s0`)
       (hcd_conjuncts_of (REWRITE_RULE [s2n_srv_env] env0));;

let hcd_kex_p3 (pp:thm list) : thm =
  let s0t = `s0:armstate` in
  let cc = hcd_match_inst (hcd_fix S2N_HCD_CURVE_CLOSED ["s", s0t]) pp in
  let tab = hcd_static_tab pp in
  let f_s' = hcd_pf pp "forall i. i < val ecnt ==> read (memory :> bytes64 \
    (word_add ecurves (word (8 * i)))) s' = ecv i /\\ read (memory :> bytes16 \
    (ecv i)) s' = eids i" in
  let f_cvnid = hcd_pf pp "(\\j. read (memory :> bytes32 (word_add (ecv j) \
    (word 4))) s0) = cvnid" in
  let f_eids = hcd_pf pp "(\\i. read (memory :> bytes16 (ecv i)) s0) = eids" in
  let goal = parse_term "!j. j < val (ecnt:byte) ==> read (memory :> bytes16 \
    ((ecv:num->int64) j)) (s':armstate) = (eids:num->int16) j /\\ val \
    ((cvnid:num->int32) j) = tls_group_nid (eids j)" in
  TAC_PROOF(([], goal),
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if aconv (concl th) `j < val (ecnt:byte)` then
        ACCEPT_TAC(CONJUNCT2(MP (SPEC `j:num` f_s') th)) else NO_TAC);
      MP_TAC(SPECL [`pc:num`; `s0:armstate`; `(ecv:num->int64) j`]
        S2N_HCD_CURVE_NID) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(SPEC `j:num` cc) THEN ASM_REWRITE_TAC[]; ACCEPT_TAC tab];
        ALL_TAC] THEN
      DISCH_THEN(fun nid ->
        MP_TAC(AP_THM f_cvnid `j:num`) THEN MP_TAC(AP_THM f_eids `j:num`) THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN REPEAT DISCH_TAC THEN
        MP_TAC nid THEN ASM_REWRITE_TAC[])]);;

let hcd_hacc_wfold (pp:thm list) (f1:thm) (d0:thm) : thm =
  let s0t = `s0:armstate` and sp = `s':armstate` in
  let ks0 = rand (rand (concl f1)) in
  let pres2 = hcd_pf pp "S2N_KT_PRES pt'' 2" in
  (* the closure fact of the fold, for the witness ks0 *)
  let clo = find (fun th -> let c = concl th in is_imp c && aconv (lhand c)
    (concl pres2) &&
      (try let (vs,b) = hcd_dest_exs (rand c) in length vs = 1 &&
             (let cj = conjuncts b in length cj = 2 &&
              aconv (lhs (last cj)) `word (s2n_elp_bytes_gcc13_O2 ccp' 648
                8):int64`)
       with _ -> false)) pp in
  let ex = MP clo pres2 in
  let (ksv,_) = dest_exists (concl ex) in
  let fold_goal =
    (let (_,b) = hcd_dest_exs (concl ex) in
     let eq = last (conjuncts b) in
     subst [ks0, ksv] eq) in
  let wfold = TAC_PROOF(([], fold_goal),
    MP_TAC ex THEN
    DISCH_THEN(X_CHOOSE_THEN ksv STRIP_ASSUME_TAC) THEN
    MP_TAC d0 THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[]) in
  wfold;;

let hcd_hacc_r (pp:thm list) (p3th:thm) : thm * thm =
  let s0t = `s0:armstate` and sp = `s':armstate` in
  let numc = CONV_TAC(DEPTH_CONV NUM_ADD_CONV) in
  (* R1: the curves of the policy are not NULL *)
  let cc = hcd_match_inst (hcd_fix S2N_HCD_CURVE_CLOSED ["s", s0t]) pp in
  let bound = hcd_pf pp "pc + 1016080 + 205832 <= 2 EXP 64" in
  let r1 = TAC_PROOF(([], parse_term "!j. j < val (ecnt:byte) ==> \
    ~((ecv:num->int64) j = word 0)"),
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pc:num`; `(ecv:num->int64) j`] S2N_HCD_CURVE_NZ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPEC `j:num` cc) THEN ASM_REWRITE_TAC[]; ACCEPT_TAC bound];
      DISCH_THEN ACCEPT_TAC]) in
  (* R2: the share sizes of the curves (a gap until the table of the image
     states them) *)
  let lst = hcd_static_tab pp in
  let cvsz_d = hcd_pf pp "cvsz = (\\j. read (memory :> bytes8 (word_add (ecv \
    j) (word 16))) s0)" in
  let cvnid_d = hcd_pf pp "cvnid = (\\j. read (memory :> bytes32 (word_add \
    (ecv j) (word 4))) s0)" in
  let sz_gap = TAC_PROOF(([], parse_term "!j. j < val (ecnt:byte) ==> val \
    ((cvsz:num->byte) j) = tls_nid_share_size (val ((cvnid:num->int32) j))"),
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pc:num`; `s0:armstate`; `(ecv:num->int64) j`]
      S2N_HCD_CURVE_SZ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPEC `j:num` cc) THEN ASM_REWRITE_TAC[]; ACCEPT_TAC lst];
      ALL_TAC] THEN
    REWRITE_TAC[cvsz_d; cvnid_d] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN ACCEPT_TAC) in
  let r2 = TAC_PROOF(([], parse_term "!j. j < val (ecnt:byte) ==> val \
    ((cvsz:num->byte) j) = (\\g:int16. tls_nid_share_size (tls_group_nid g)) \
    ((eids:num->int16) j)"),
    GEN_TAC THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MP_TAC(SPEC `j:num` p3th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)]) THEN
    MP_TAC(SPEC `j:num` sz_gap) THEN ASM_REWRITE_TAC[]) in
  (r1, r2);;

let hcd_hacc_final (pp:thm list) (p6:term) (f1:thm) (wfold:thm) (r648:thm)
    (r1:thm) (r2:thm) : thm =
  let s0t = `s0:armstate` and sp = `s':armstate` in
  let ks0 = rand (rand (concl f1)) in
  let numc = CONV_TAC(DEPTH_CONV NUM_ADD_CONV) in
  let chs = `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)` in
  (* the pieces of the pointwise implication *)
  let pfact = hcd_pf pp "P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps"
    in
  let ptvdef = REWRITE_RULE [s2n_prims_of; tls_p_ptv] (AP_TERM `tls_p_ptv`
    pfact) in
  let hgq = find (fun th -> let c = concl th in is_eq c &&
      (try fst(dest_const(fst(strip_comb(lhs c)))) = "S2N_KT_GROUPS" with _ ->
        false)) pp in
  let slf0 = find (fun th -> hcd_is_slots_fact th) pp in
  let slf = PURE_REWRITE_RULE [hgq] slf0 in
  let le4 = hcd_match_inst (hcd_fix S2N_HCD_ECC_LE4 ["s", s0t]) pp in
  let grp = find (fun th -> let c = concl th in is_conj c &&
      aconv (lhand c) `tls_ch_groups (tls_ch_repair (ClientHello hv hr hsid hcs
        hcm hes)) = SOME (@l. tls_ch_groups (tls_ch_repair (ClientHello hv hr
        hsid hcs hcm hes)) = SOME l /\ ~(l = []))`) pp in
  let gs2 = rand (rand (concl (CONJUNCT1 grp))) in
  let cfgidx = hcd_match_inst (hcd_fix S2N_HCD_CFG_GROUP_IDX ["s", sp]) pp in
  let pw_goal = parse_term "!(g:int16) (k:byte list). tls_group_legal cfgr \
    (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) g /\\ tls_p_ptv P \
    (tls_group_nid g) k ==> tls_p_ptv P (tls_group_nid g) k /\\ LENGTH k = \
    tls_nid_share_size (tls_group_nid g) /\\ (?j. j < val (ecnt:byte) \
    /\\ ~(S2N_KT_SLOTS ccp' j = word 0) /\\ (eids:num->int16) j = g)" in
  let ptv_all = (let nid = `nid:num` and bs = `bs:byte list` in
     GENL [nid; bs] (CONV_RULE(DEPTH_CONV BETA_CONV)
       (AP_THM (AP_THM ptvdef nid) bs))) in
  let pw = TAC_PROOF(([], pw_goal),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH (k:byte list) = tls_nid_share_size (tls_group_nid g)`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if aconv (concl th) `tls_p_ptv P (tls_group_nid
       g) k`
                    then MP_TAC(REWRITE_RULE[ptv_all] th) else NO_TAC) THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`val (ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`; gs2;
                  `S2N_KT_SLOTS ccx'`; `S2N_KT_SLOTS ccp'`; `g:int16`]
                 S2N_HCD_SLOT_REC) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ACCEPT_TAC r1; ACCEPT_TAC slf; ACCEPT_TAC le4;
        FIRST_X_ASSUM(fun th -> if aconv (concl th) `tls_group_legal cfgr
          (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) g`
          then MP_TAC(REWRITE_RULE[tls_opt_mem] (SUBS [CONJUNCT1 grp]
            (REWRITE_RULE[tls_group_legal] th))) else NO_TAC) THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        FIRST_X_ASSUM(fun th -> if aconv (concl th) `tls_group_legal cfgr
          (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) g`
          then MP_TAC(REWRITE_RULE[tls_group_legal] th) else NO_TAC) THEN
        DISCH_THEN(fun th -> ACCEPT_TAC(MP (SPEC `g:int16` cfgidx)
          (CONJUNCT1(CONJUNCT2 th))))];
      DISCH_THEN ACCEPT_TAC]) in
  let good = parse_term "\\(g:int16,k:byte list). tls_p_ptv P (tls_group_nid \
    g) k /\\ LENGTH k = tls_nid_share_size (tls_group_nid g) /\\ (?j. j < val \
    (ecnt:byte) /\\ ~(S2N_KT_SLOTS ccp' j = word 0) /\\ (eids:num->int16) j = \
    g)" in
  let legalp = parse_term "\\(g:int16,k:byte list). tls_group_legal cfgr \
    (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)) g /\\ tls_p_ptv P \
    (tls_group_nid g) k" in
  let mono = ISPECL [legalp; good; ks0] S2N_HCD_MONO_EX in
  let pairwise = TAC_PROOF(([], lhand(lhand(concl mono))),
    REWRITE_TAC[FORALL_PAIR_THM] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ACCEPT_TAC pw) in
  let fnz0 = ISPECL [`val (ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
      `cvsz:num->byte`; `S2N_KT_SLOTS ccp'`;
      `\g:int16. tls_nid_share_size (tls_group_nid g)`;
      `\(g:int16) (k:byte list). tls_p_ptv P (tls_group_nid g) k`; ks0;
      `word 0:int64`] S2N_HCD_FOLD_NZ in
  let fnz1 = CONV_RULE(DEPTH_CONV BETA_CONV) fnz0 in
  let p6thm = TAC_PROOF(([], p6),
    numc THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if (try fst(dest_const(fst(strip_comb(concl th))))
      = "tls_opt_ex" with _ -> false)
      then (let r = REWRITE_RULE[tls_opt_ex] (SUBS [f1] th) in
            ASSUME_TAC r) else NO_TAC) THEN
    FIRST_X_ASSUM(fun exl ->
      if (try fst(dest_const(fst(strip_comb(concl exl)))) = "EX" with _ ->
        false)
      then MP_TAC(MP fnz1 (CONJ r1 (CONJ (CONV_RULE(DEPTH_CONV BETA_CONV) r2)
        (DISJ2 `~(word 0 = word 0:int64)`
             (MP mono (CONJ pairwise exl)))))) else NO_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[r648]) THEN REWRITE_TAC[GSYM wfold] THEN
      ASM_REWRITE_TAC[]) in
  p6thm;;

(* the contents of AWS-LC's region at the exit have the verdict function of  *)
(* the contents after the callbacks: the post has read (ka,kl) s' = m1 with *)
(* m1 the contents of the leaf of QC, whose block of the reach has kv m1 = *)
(* kv m'' (a chain of equations between the variables of the witnesses)      *)
let hcd_eq_path (eqs:thm list) (a:term) (b:term) : thm =
  let rec go (frontier:(term*thm) list) (seen:term list) (n:int) : thm =
    if n = 0 then failwith "hcd_eq_path" else
    match (try Some (find (fun (t,_) -> aconv t b) frontier) with Failure _ ->
      None) with
      Some (_,th) -> th
    | None ->
        let nxt = flat (map (fun (t,th) ->
          mapfilter (fun e ->
            let (l,r) = dest_eq (concl e) in
            if aconv l t && not (exists (aconv r) seen)
            then (r, TRANS th e)
            else if aconv r t && not (exists (aconv l) seen)
            then (l, TRANS th (SYM e))
            else failwith "no") eqs) frontier) in
        if nxt = [] then failwith "hcd_eq_path: no path" else
        go nxt (seen @ map fst nxt) (n-1) in
  go [(a, REFL a)] [a] 8;;

let hcd_kv_tie (pp:thm list) : thm =
  let rd = `read (memory :> bytes(ka,kl)) (s':armstate)` in
  let kvc = `kv:num->int64->kex_obj option` in
  let tgt = mk_comb(kvc, `m'':num`) in
  let c = find (fun th -> let q = concl th in is_eq q &&
      aconv (rhs q) tgt &&
      (try aconv (rator (lhs q)) kvc && is_var (rand (lhs q)) with _ -> false))
    pp in
  let x = rand (lhs (concl c)) in
  let eqs = filter (fun th -> let q = concl th in is_eq q &&
      (is_var (lhs q) || aconv (lhs q) rd) &&
      (is_var (rhs q) || aconv (rhs q) rd)) pp in
  let path = hcd_eq_path eqs rd x in
  TRANS (AP_TERM kvc path) c;;

(* H_RETRY (premise 7): the second hello (the messages are not empty) is not *)
(* in an exit class, so it has a legal valid entry for the group of the *)
(* HelloRetryRequest; H_ACC (premise 6) then gives the curve of the client *)
let hcd_retry_p7 (pp:thm list) (g6:thm) (p7:term) : thm =
  let m = `tls_handshake (word 1:byte,body)` in
  let chs = `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)` in
  let msv = `tls_ev_msgs (tls_g_tr g)` in
  let (m1,m2,hrr,gg) = (`m1:byte list`, `m2:byte list`,
                        `hrr:tls_server_hello`, `g':int16`) in
  let k0 = SPECL [`P:tls_prims`; `cfgr:tls_cfg`; m1; m2; m; chs; hrr; gg]
                 TLS_NOT_EXIT_MSG_VALID_SHARE in
  let k = GENL [m1;m2;hrr;gg] k0 in
  let chf = hcd_pf pp "tls_msg_ch (tls_handshake (word 1,body)) = SOME \
    (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))" in
  let nxf = hcd_pf pp "~tls_exit_msg P cfgr (tls_ev_msgs (tls_g_tr g)) \
    (tls_handshake (word 1,body))" in
  let hdf = find (fun th -> let c = concl th in is_disj c &&
      (try aconv (lhs (lhand c)) msv with _ -> false) &&
      (try rand (lhand c) = `[]:(byte list)list` with _ -> false)) pp in
  let cc = lhs (lhand (concl g6)) in
  let lem = SPECL [`P:tls_prims`; `cfgr:tls_cfg`; msv; m; chs; cc]
                  S2N_HCD_RETRY_ACC in
  let th = MP lem (end_itlist CONJ [k; chf; nxf; hdf; g6]) in
  TAC_PROOF(([], p7), ACCEPT_TAC th);;

let hcd_kex1 (pp:thm list) : thm list =
  let [f1; d0; k0; a1; a2; f31; r648; r656; r600] = hcd_kex_derive2 pp in
  let s0t = `s0:armstate` in
  let ks0 = rand (rand (concl f1)) in
  let chs = `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)` in
  let ms = `tls_ev_msgs (tls_g_tr g)` in
  let kex = SPECL [`P:tls_prims`; `cfgr:tls_cfg`; ms; chs; ks0; `ka:int64`;
    `kl:num`;
                   `kv:num->int64->kex_obj option`; `conn:int64`;
                     `s':armstate`;
                   `val (ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
                   `cvnid:num->int32`] S2N_HCC_KEX in
  let ants = conjuncts (lhand (concl kex)) in
  let p1 = el 0 ants and p2a = el 1 ants and p2b = el 2 ants and p3 = el 3 ants
  and p4 = el 4 ants and p5 = el 5 ants and p6 = el 6 ants and p7 = el 7 ants
    in
  let numc = CONV_TAC(DEPTH_CONV NUM_ADD_CONV) in
  let t1 = f1 in
  ignore p1;
  let t2a = TAC_PROOF(([], p2a), numc THEN REWRITE_TAC[r648; r656] THEN
    ACCEPT_TAC a1) in
  let kvtie = hcd_kv_tie pp in
  let pfact = hcd_pf pp "P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps"
    in
  let ptP = REWRITE_RULE [s2n_prims_of; tls_p_pt] (AP_TERM `tls_p_pt` pfact) in
  let a2' = SUBS [SYM ptP] (SUBS [SYM kvtie] (PURE_REWRITE_RULE [GSYM r648;
    GSYM r656] a2)) in
  let t2b = TAC_PROOF(([], p2b), numc THEN ACCEPT_TAC a2') in
  let t3 = (let th = hcd_kex_p3 pp in TAC_PROOF(([], p3), ACCEPT_TAC th)) in
  (* (4) *)
  let kdf = find (fun th -> let c = concl th in is_eq c &&
      (try fst(dest_var(lhs c)) = "kd'" with _ -> false) &&
      (try fst(dest_const(fst(strip_comb(rhs c)))) = "s2n_sks_kind_gcc13_O2"
       with _ -> false)) pp in
  let (_,kargs) = strip_comb (rhs (concl kdf)) in
  let bad = el 0 kargs and ckg = el 1 kargs and ckm = el 2 kargs
  and skg = el 3 kargs and fnd = el 4 kargs and ccc = el 5 kargs
  and cideq = el 6 kargs in
  let ckg0 = hcd_pf pp "ckg' = word 0" and skg0 = hcd_pf pp "skg' = word 0" in
  let selok = REWRITE_RULE [s2n_prch_sel_ok_gcc13_O2]
      (hcd_pf pp "s2n_prch_sel_ok_gcc13_O2 sc' skg' kd' sm''") in
  let cfg0 = hcd_pf pp "~(config = word 0)" in
  let pnn = hcd_match_inst (hcd_fix S2N_HCD_POL_NN ["s", s0t]) pp in
  let nspg = hcd_match_inst (hcd_fix S2N_HCD_NO_SPG ["s", s0t]) pp in
  let (_,fb) = dest_conj fnd in
  let nidx = rand (rator fb) in
  let gpv = rand (rand (lhand fnd)) in
  ignore gpv;
  let nspg_th = nspg in
  let (gp_t,cnt_t) = (let d = concl nspg_th in (lhs (lhand d), lhs (rand d)))
    in
  let nfnd = MP (SPECL [gp_t; cnt_t; nidx] S2N_HCD_NOT_FND) nspg_th in
  let nbad = TAC_PROOF(([], mk_neg bad),
      MESON_TAC[CONJUNCT1 selok; cfg0; pnn]) in
  let ncc_tm = mk_neg (mk_eq(ccc, `word 0:int64`)) in
  let kd3imp = DISCH ncc_tm
    (MP (SPECL [`kd':num`; bad; ckg; ckm; skg; fnd; ccc; cideq] S2N_HCD_KIND3)
        (end_itlist CONJ [kdf; nbad; ckg0; skg0; nfnd; ASSUME ncc_tm])) in
  let ccw = hcd_pf pp "cc'' = word (s2n_elp_bytes_gcc13_O2 ccp' 648 8)" in
  let t4 = TAC_PROOF(([], p4),
    numc THEN DISCH_TAC THEN
    SUBGOAL_THEN ncc_tm ASSUME_TAC THENL
     [FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[r648; ccw]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if aconv (concl th) ncc_tm
      then ASSUME_TAC (MP kd3imp th) else NO_TAC) THEN
    REWRITE_TAC[r648; r600] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_VAL; ccw]) in
  let gl = hcd_pf pp "tls_group_legal cfgr (tls_ch_repair (ClientHello hv hr \
    hsid hcs hcm hes)) (read (memory :> bytes16 (read (memory :> bytes64 \
    (word_add conn (word 600))) s')) s')" in
  let t5 = TAC_PROOF(([], p5), numc THEN ACCEPT_TAC gl) in
  let p3th = t3 in
  let wf = hcd_hacc_wfold pp f1 d0 in
  let (hr1,hr2) = hcd_hacc_r pp p3th in
  let g6 = hcd_hacc_final pp p6 f1 wf r648 hr1 hr2 in
  let g7 = hcd_retry_p7 pp g6 p7 in
  [kex; t1; t2a; t2b; t3; t4; t5; g6; g7];;


(* the conclusion of the key exchange lemma with the negated exit class, and *)
(* its last two conjuncts as the part lemma of the exchange takes them       *)
let hcd_kex1_conclusion (pp:thm list) (nx:thm) : thm list =
  let kx = hcd_kex1 pp in
  let x' = MP (hd kx) (end_itlist CONJ (tl kx)) in
  let c = concl x' in
  let a = lhand c in
  let x = DISJ_CASES x' (CONTR (rand c) (MP (NOT_ELIM nx) (ASSUME a)))
            (ASSUME (rand c)) in
  let kexl = hcd_fxs S2N_HCPA_KEX in
  let (_,b) = strip_forall (concl kexl) in
  let lp = last (conjuncts (fst (dest_imp b))) in
  let tgt = vsubst [`tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)`,
                    `ch:tls_client_hello`] lp in
  let proj = TAC_PROOF(([],tgt),
    MP_TAC x THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  [x; proj];;

(* ------------------------------------------------------------------------- *)
(* The list of signature schemes of the hello, as the RFC view has it, is    *)
(* the list stored at the exit (CERT's antecedent): for each copy of the     *)
(* witnesses (the callee's and the post's).                                  *)
(* ------------------------------------------------------------------------- *)

(* run f without the oracle; in development, with it when that fails *)
let hcd_try_oracle (n:string) (f:unit->'a) : 'a =
  let old = !hcd_oracle in
  (try hcd_oracle := false;
       let r = f () in hcd_oracle := old; r
   with Failure s ->
     let l0 = length !hcd_oracle_log in
     hcd_oracle := true;
     let r = (try f () with e -> (hcd_oracle := old; raise e)) in
     hcd_oracle := old;
     if !hcd_final && length !hcd_oracle_log > l0 then
       failwith ("hcd_try_oracle " ^ n ^ ": oracle fact used");
     r);;

let hcd_sigalgs (pool:thm list) : thm list =
  let nx = hcd_noexit pool in
  let ns = MATCH_MP S2N_HCD_NOEXIT_SIGS nx in
  let pool1 = pool @ [ns] in
  map (fun primed ->
         hcd_try_oracle "SIGS" (fun () ->
           hcd_match_inst S2N_HCD_SIGS_DERIVE (hcd_copy_pool pool1 primed)))
      [true; false];;

(* ------------------------------------------------------------------------- *)
(* The first byte of the server name at the exit, for the two copies of the  *)
(* witnesses (the premise A of the part lemma of the server name): from the  *)
(* closure facts of the callbacks, the name of the first hello (the entry    *)
(* invariant) and the retry fact of the names.                               *)
(* ------------------------------------------------------------------------- *)

(* the name byte of the entry is the first byte of the name of the hello *)
let hcd_sni_nm0 (pool:thm list) : thm =
  let b0t = `read (memory :> bytes8 (word_add conn (word 2128))) s0` in
  let chs = `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)` in
  let mcht = `tls_ms_ch (tls_ev_msgs (tls_g_tr g))` in
  let fr = find (fun th -> hcd_head_is "s2n_int_fresh" th && hcd_at_s0 th)
                pool in
  let f1c = CONJUNCTS(REWRITE_RULE[s2n_int_fresh; LET_DEF; LET_END_DEF] fr) in
  let isfilter t = (try fst(dest_const(fst(strip_comb t))) = "FILTER"
                    with _ -> false) in
  let f0 = find (fun th -> let c = concl th in is_imp c && is_eq (lhand c) &&
      isfilter (lhs (lhand c)) &&
      exists (fun t -> concl t = mk_eq(b0t,`word 0:byte`))
        (CONJUNCTS(MP th (ASSUME (lhand c))))) f1c in
  let chs0t = lhand (concl f0) in
  let k1 = DISCH chs0t
    (find (fun th -> concl th = mk_eq(b0t,`word 0:byte`))
       (CONJUNCTS(MP f0 (ASSUME chs0t)))) in
  let has_msch c = can (find_term (fun t -> try fst(dest_const t) = "tls_ms_ch"
                                              with _ -> false)) c in
  let heii = find (fun th -> let c = concl th in is_imp c && is_imp (rand c) &&
      has_msch c) f1c in
  let hrn = find (fun th -> let c = concl th in is_forall c &&
      not (is_imp c) && has_msch c &&
      can (find_term (fun t -> aconv t chs)) c) pool in
  MP (SPECL [b0t; chs0t; chs; mcht] S2N_HCD_SNI_NM0)
     (CONJ k1 (CONJ heii hrn));;

let hcd_sni_a (pool:thm list) : thm list =
  let nm0 = hcd_sni_nm0 pool in
  let wf = find (fun f -> let c = concl f in is_eq c &&
      (try aconv (lhs c)
             `read (memory :> bytes(conn:int64,4280)) (s0:armstate)`
       with _ -> false)) pool in
  let e0 = hcd_win_word wf 2128 1 in
  map (fun primed ->
    let pp = hcd_copy_pool pool primed in
    let ccx_all = hcd_match_inst S2N_HCD_CCX_C0E pp in
    let e = hcd_range_eq ccx_all 2128 1 in
    let eqb = TRANS (AP_TERM `word:num->byte` e) (SYM e0) in
    hcd_try_oracle "SNI_A" (fun () ->
      hcd_match_inst S2N_HCD_SNI_A2 (pp @ [nm0; eqb])))
    [true; false];;

(* ------------------------------------------------------------------------- *)
(* D1b-xv, item 4: the blobs of the client's KEM groups (784, 72 bytes) and  *)
(* the key slot of its group (864) after the callbacks, for FRESH: zero at   *)
(* the entry (S2N_HCD_FRESH_KEMB, S2N_HCD_KEMB_ENTRY), equal in the state    *)
(* ccx at which the loop starts (the parse and the setting of the first      *)
(* curve write elsewhere), and zero in every state that the loop reaches     *)
(* (S2N_HSL_CH_KEMB of s2n_hsl_ch_kemb_spec.ml), for each copy of the       *)
(* witnesses.                                                                *)
(* ------------------------------------------------------------------------- *)

let hcd_kemb (pool:thm list) : thm list =
  let k0 = hcd_match_inst S2N_HCD_FRESH_KEMB pool in
  let ent = hcd_match_inst S2N_HCD_KEMB_ENTRY (hcd_adds pool k0) in
  let ents = CONJUNCTS ent in
  flat (mapfilter (fun primed ->
    let pp = hcd_copy_pool pool primed in
    let ccx_all = hcd_match_inst S2N_HCD_CCX_C0E pp in
    let zs = map2 (fun (k,l) z -> TRANS (hcd_range_eq ccx_all k l) z)
                  [(784,72); (864,8)] ents in
    let fin = hcd_match_inst S2N_HSL_CH_KEMB (pp @ zs) in
    zs @ [fin]) [true; false]);;

(* ------------------------------------------------------------------------- *)
(* The dispatch fact of the FL_POS lemma: the entry of the table at the      *)
(* handshake type and the message number of the entry state has the message  *)
(* type of the message (the precondition of the handler contract), and the   *)
(* message types of the table are bytes.                                     *)
(* ------------------------------------------------------------------------- *)

let hcd_dispatch (pool:thm list) : thm =
  let has_c nm t = can (find_term (fun u -> try fst(dest_const u) = nm
                                            with _ -> false)) t in
  let f = find (fun th -> let c = concl th in
      has_c "tls13_sm_writer_gcc13_O2" c && has_c
        "tls13_sm_message_type_gcc13_O2" c &&
      not (is_imp c) &&
      can (find_term (fun u -> aconv u `s0:armstate`)) c) pool in
  let u = CONV_RULE(DEPTH_CONV BETA_CONV)
            (REWRITE_RULE [LET_DEF; LET_END_DEF] f) in
  let cs = CONJUNCTS u in
  let w1 = `word 1:byte` in
  let mtc0 = find (fun th -> let c = concl th in is_eq c &&
      (aconv (lhs c) w1 || aconv (rhs c) w1) &&
      has_c "tls13_sm_message_type_gcc13_O2" c) cs in
  let mtc = if aconv (lhs (concl mtc0)) w1 then mtc0 else SYM mtc0 in
  let x = rand (rhs (concl mtc)) in
  let lt = SPEC (rand x) S2N_HCD_SM_MT_LT in
  let xe = MP (SPEC x S2N_HCD_WORD1_EQ) (CONJ lt mtc) in
  DISCH `val (read (memory :> bytes32 (word_add conn (word 2060))) s0) = 2`
    xe;;

(* ------------------------------------------------------------------------- *)
(* The chain of the lemma instances at the exit state: the facts derived     *)
(* from the entry and the post of the chain, then the lemmas of the layers   *)
(* in the order of their dependencies, each instance adding its conclusion   *)
(* to the pool.  The assumption of conjuncts that the pool lacks (the        *)
(* oracle of the matcher) is a development aid: hcd_oracle_log lists them.   *)
(* ------------------------------------------------------------------------- *)

(* a hook for the development: called with the name and the pool of a step *)
let hcd_step_hook : (string -> thm -> thm list -> unit) ref =
  ref (fun _ _ _ -> ());;

let hcd_step (n:string) (th:thm) (pool:thm list) : thm list =
  let t1 = Sys.time() in
  !hcd_step_hook n th pool;
  let l0 = length !hcd_oracle_log in
  hcd_plugin_pool := pool; hcd_plugin_memo := [];
  let go () = hcd_match_inst th pool in
  let old = !hcd_oracle in
  let r = (try hcd_oracle := false; Some (go ())
           with Failure s0 ->
             (Printf.printf "ST %s first attempt: %s\n%!" n
                (hcd_short 400 (hcd_flat s0));
              try hcd_oracle := true;
                  let r = go () in
                  if !hcd_final && length !hcd_oracle_log > l0 then
                    failwith "hcd_step: oracle fact used";
                  Some r
              with Failure s ->
                (Printf.printf "ST %s FAIL: %s (%.1f s)\n%!" n
                   (hcd_short 300 (hcd_flat s)) (Sys.time() -. t1); None))) in
  hcd_oracle := old;
  (match r with
     Some r -> Printf.printf "ST %s OK (%.1f s) oracle %d\n%!" n (Sys.time() -.
       t1)
                 (length !hcd_oracle_log - l0);
               List.iter (fun t -> Printf.printf "@@OR %s: %s\n%!" n
                  (hcd_short 110 (hcd_flat (string_of_term t))))
                 (rev (hcd_butlast_n (length !hcd_oracle_log - l0)
                   !hcd_oracle_log));
               hcd_adds pool r
   | None -> if !hcd_final then failwith ("hcd_step " ^ n) else pool);;

let hcd_msapp =
  `tls_ev_msgs (APPEND (tls_g_tr g) [EvMsg T (tls_handshake (word
    1:byte,body))])`;;
let hcd_msent = `tls_ev_msgs (tls_g_tr g)`;;

(* the facts derived from the pool of the goal *)
let hcd_derive_all (b:thm list) : thm list =
  let xc = map (PURE_REWRITE_RULE [WORD_ADD_0]) (hcd_exit_convert b) in
  let rs = hcd_psk_resolve b xc in
  let fr = flat (map hcd_ex_free rs) in
  let pu = hcd_copy_pool b false in
  let sf = hcd_same_facts pu in
  let gd = hcd_assoc_variants
    (filter (fun f -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "tls_u16")) (concl f)) b) in
  let ik = (try hcd_ini_kept b with Failure s ->
              (Printf.printf "INI_KEPT FAIL %s\n%!" (hcd_short 300 s); [])) in
  let ae = (try hcd_alg_elim (b @ xc @ rs @ fr) with Failure s ->
              (Printf.printf "ALG_ELIM FAIL %s\n%!" (hcd_short 300 s); [])) in
  xc @ rs @ fr @ sf @ gd @ hcd_atom_unify b @ ik @ ae;;

let hcd_chain (b:thm list) : thm list =
  hcd_oracle := false;
  let ne_app = SPECL [`tls_g_tr g`; `T`; `tls_handshake (word 1:byte,body)`]
                     S2N_HCD_MSGS_APPEND_NE in
  let d0 = hcd_derive_all b in
  Printf.printf "ST DERIVED %d\n%!" (length d0);
  let sf = hcd_same_facts (hcd_copy_pool b false) in
  let ks = (try hcd_ks_derive (b @ d0) with Failure s ->
              (Printf.printf "KS_DERIVE FAIL %s\n%!" (hcd_short 300 s); [])) in
  let rk = (try let fs = hcd_recv_ks_facts (b @ d0 @ ks) in
                let inst = hcd_match_inst S2N_HCD_RECV_KS2
                  (b @ d0 @ ks @ fs) in fs @ [inst]
            with Failure s -> (Printf.printf "RECV_KS FAIL %s\n%!"
                                 (hcd_short 300 s); [])) in
  let ks = ks @ rk in
  let hu = hcd_hyp_unfold (b @ d0) in
  Printf.printf "ST KS_DERIVE %d HYP %d\n%!" (length ks) (length hu);
  let vo = (try hcd_vc_old (b @ d0) with Failure s ->
              (Printf.printf "VC_OLD FAIL %s\n%!" (hcd_short 300 s); [])) in
  Printf.printf "ST VC_OLD %d\n%!" (length vo);
  let p0 = b @ d0 @ [ne_app] @ ks @ hu @ vo in
  let pp = hcd_copy_pool p0 true in
  let hg = hcd_add_variants p0 S2N_HCD_HELLO_GROUPS in
  let hgp = hd hg in
  let ian = find (fun th -> let c = concl th in is_eq c &&
              (try rand c = `tls_ext_supported_groups` with _ -> false)) pp in
  let hg2 = hd (hcd_add_variants pp
    (hcd_fix S2N_HCD_HELLO_GROUPS2 ["ig", `(iana:num->int16) 1`])) in
  let g' = hcd_fix (hcd_fxs S2N_HCC_GROUP) ["oldc", `S2N_KT_SLOTS ccx'`] in
  let gi = hcd_group_instance pp g' hgp ian (hcd_find_pres pp) hg2 in
  let p1 = hcd_adds p0 gi in
  Printf.printf "ST GROUP OK\n%!";
  let p2 = hcd_step "SUITE" (hcd_fxs S2N_HCC_SUITE) p1 in
  let suite_cs = hcd_conjuncts_of (hcd_match_inst (hcd_fxs S2N_HCC_SUITE) p1)
    in
  let prf = hcd_prf_fact p1 suite_cs in
  let p3 = hcd_step "CHOSEN"
    (hcd_fix (hcd_fxs S2N_HCC_CHOSEN) ["eph",`eph:num->byte`]) p2 in
  let p6a = hcd_step "NAME_RETRY" (hcd_fxs S2N_HCD_NAME_RETRY2) p3 in
  let sa = hcd_sni_a p6a in
  Printf.printf "ST SNI_A OK %d\n%!" (length sa);
  let p6a2 = List.fold_left hcd_adds p6a sa in
  let p6b = hcd_step "SNI" (hcd_fxs S2N_HCPA_SNI) p6a2 in
  let p6c = hcd_step "SNI_WIN" (hcd_fxs S2N_HCD_SNI_WIN) p6b in
  let sg = hcd_sigalgs p6c in
  Printf.printf "ST SIGS OK %d\n%!" (length sg);
  let p6d = List.fold_left hcd_adds p6c sg in
  let p4 = hcd_step "CERT"
    (hcd_fix (hcd_fxs S2N_HCC_CERT) ["eph",`eph:num->byte`]) p6d in
  let p5 = hcd_step "STATIC"
    (hcd_fix (hcd_fxs S2N_HCC_STATIC) ["ms",hcd_msapp]) p4 in
  let p6 = hcd_step "HEAP" (hcd_fxs S2N_HCPA_HEAP) p5 in
  let kb = (try hcd_kemb p6 with Failure s ->
              (Printf.printf "KEMB FAIL %s\n%!" (hcd_short 300 (hcd_flat s));
               [])) in
  Printf.printf "ST KEMB %d\n%!" (length kb);
  let p6k = List.fold_left hcd_adds p6 kb in
  let p7 = hcd_step "FRESH" (hcd_fxs S2N_HCPA_FRESH) p6k in
  let same = hcd_match_inst
    (hcd_fix (hcd_fxs S2N_HCC_SAME) ["ms",hcd_msent]) p7 in
  let p8 = hcd_adds p7 same in
  let hs = hcd_hashes_suite p8 same (el 0 sf) in
  let p9 = p8 @ [hs; prf] in
  let p10 =
    (let t1 = Sys.time() and l0 = length !hcd_oracle_log in
     try
       let pp9 = hcd_copy_pool p9 true in
       let nx = hcd_noexit p9 in
       let xs = hcd_kex1_conclusion pp9 nx in
       Printf.printf "ST KEX1 OK (%.1f s) oracle %d\n%!" (Sys.time() -. t1)
         (length !hcd_oracle_log - l0);
       List.iter (fun t -> Printf.printf "@@OR KEX1: %s\n%!"
          (hcd_short 110 (hcd_flat (string_of_term t))))
         (rev (hcd_butlast_n (length !hcd_oracle_log - l0) !hcd_oracle_log));
       p9 @ xs
     with Failure s ->
       (Printf.printf "ST KEX1 FAIL %s\n%!" (hcd_short 300 (hcd_flat s)); p9))
         in
  let p11 = hcd_step "KEX" (hcd_fxs S2N_HCPA_KEX) p10 in
  let p12 = hcd_step "HASHES" (hcd_fxs S2N_HCPA_HASHES) p11 in
  let p13 = hcd_step "RECV" (hcd_fxs S2N_HCC_RECV) p12 in
  let p17 = hcd_step "CH" (hcd_fxs S2N_HCPA_CH) p13 in
  let p18 = hcd_step "HCP_SUITE" (hcd_fxs S2N_HCP_INT_SUITE) p17 in
  let p19 = hcd_step "HCP_SCHEME" (hcd_fxs S2N_HCP_INT_SCHEME) p18 in
  let p20 = hcd_step "MISC" (hcd_fxs S2N_HCPA_MISC) p19 in
  let p21a = hcd_step "FIELDS_IN" (hcd_fxs S2N_HCPA_FIELDS_IN) p20 in
  let dsp = (try [hcd_dispatch p21a] with Failure _ -> []) in
  Printf.printf "ST DISPATCH %d\n%!" (length dsp);
  let p21b = List.fold_left hcd_adds p21a dsp in
  let p21 = hcd_step "FL_POS" (hcd_fxs S2N_HCPA_FL_POS) p21b in
  let p22 = hcd_step "CFG_OK_T" (hcd_fxs S2N_HCPA_CFG_OK_T) p21 in
  let p23 = hcd_step "BUFS" (hcd_fxs S2N_HCPA_BUFS) p22 in
  let p24 = hcd_step "SID" (hcd_fxs S2N_HCPA_SID) p23 in
  let p25 = hcd_step "OUT" (hcd_fxs S2N_HCPA_OUT) p24 in
  let p26 = hcd_step "RAW" (hcd_fxs S2N_HCPA_RAW) p25 in
  let p27 = hcd_step "RO_PLAIN" (SPEC_ALL S2N_HCA_RO_PLAIN) p26 in
  p27;;

(* ------------------------------------------------------------------------- *)
(* The case of the post with the flag bit 5 set: it is excluded, the flags   *)
(* byte after the call is the byte that the parse stored.                    *)
(* ------------------------------------------------------------------------- *)

(* ~bit 5 fle': the flags byte after the call, from the entry and the chain *)
let hcd_nobit5 (pp:thm list) : thm =
  let f_cc = find (fun th -> let c = concl th in is_eq c &&
      aconv (lhs c) `s2n_elp_bytes_gcc13_O2 cc 1858 2422` &&
      (try fst(dest_const(fst(strip_comb(rhs c)))) = "s2n_elp_bytes_gcc13_O2"
        with _ -> false) &&
      (try fst(dest_const(fst(strip_comb(el 0 (snd(strip_comb(rhs c))))))) =
        "s2n_prch_splice_gcc13_O2" with _ -> false)) pp in
  let sp = el 0 (snd(strip_comb (rhs (concl f_cc)))) in
  let (_,sargs) = strip_comb sp in
  let c2v = el 0 sargs in
  let items = dest_list (el 3 sargs) in
  let v_of e = snd (dest_pair (snd (dest_pair e))) in
  let e1v = v_of (el 0 items) and f1v = v_of (el 1 items) and g1v = v_of (el 2
    items) in
  let f_c2 = find (fun th -> aconv (concl th) (mk_eq(c2v,
    `s2n_elp_bytes_gcc13_O2 ccp' 912 3368`))) pp in
  let cc3586 = MP (SPECL [`cc:num`; `ccp':num`; c2v; e1v; f1v; g1v]
    S2N_HCD_CC_3586) (CONJ f_cc f_c2) in
  let keeps = find (fun th -> aconv (concl th) `s2n_erg_keeps_gcc13_O2
    S2N_CHV2_KEEPS_LIST ccx' ccp'`) pp in
  let k3586 = MP (SPECL [`ccx':num`; `ccp':num`] S2N_HCD_KEEPS_3586) keeps in
  let f_ccx = find (fun th -> let c = concl th in is_eq c && aconv (lhs c)
    `ccx':num` &&
      (try fst(dest_const(fst(strip_comb(rhs c)))) = "s2n_prch_splice_gcc13_O2"
        with _ -> false)) pp in
  let (_,xargs) = strip_comb (rhs (concl f_ccx)) in
  let cciv = el 0 xargs in
  let uv = v_of (el 0 (dest_list (el 3 xargs))) in
  let f_cci = find (fun th -> let c = concl th in is_disj c && is_eq (lhand c)
    &&
      aconv (lhs (lhand c)) cciv) pp in
  let (_,iargs) = strip_comb (rhs (rand (concl f_cci))) in
  let c0v = rand (lhand (concl f_cci)) in
  let vv = v_of (el 0 (dest_list (el 3 iargs))) in
  let cc0 = MP (SPECL [cciv; `ccx':num`; c0v; uv; vv] S2N_HCD_CCX_C0_3586)
    (CONJ f_cci f_ccx) in
  let w1 = find (fun th -> aconv (concl th) `word (s2n_elp_bytes_gcc13_O2 cc
    3586 1):byte = fle'`) pp in
  let w0 = find (fun th -> let c = concl th in is_eq c &&
      aconv (lhs c) (mk_comb(`word:num->byte`,
        mk_comb(mk_comb(mk_comb(`s2n_elp_bytes_gcc13_O2`, c0v), `3586`), `1`)))
        ) pp in
  let nb = hcd_pf pp "~bit 5 fle" in
  let eq = TRANS (TRANS cc3586 k3586) cc0 in
    (* elp cc 3586 1 = elp c0 3586 1 *)
  let fl8 = TRANS (SYM w1) (TRANS (AP_TERM `word:num->byte` eq) w0) in
    (* fle' = fl8 *)
  let rhs8 = rhs (concl fl8) in
  (* rhs8 = word_or (word_or (if c then word 0 else fle) (word 16)) (if d
     then word 0 else word 2) *)
  let (_,oa) = strip_comb rhs8 in
  let inner = el 0 oa and dd = el 1 oa in
  let (_,ia) = strip_comb inner in
  let cnd = el 0 ia in
  let (cb,_) = dest_cond cnd in
  let (db,_) = dest_cond dd in
  let bit5 = MP (SPECL [`fle:byte`; cb; db] S2N_HCD_BIT5_PARSE) nb in
  let e = CONV_RULE(DEPTH_CONV BETA_CONV) (AP_TERM `\x:byte. ~bit 5 x` (SYM
    fl8)) in
  EQ_MP e bit5;;

(* ------------------------------------------------------------------------- *)
(* The final assembly: the invariant at the exit state from the facts of the *)
(* pool.  A part that the pool lacks is accepted by the oracle (logged) in   *)
(* the development; the delivery has none.                                   *)
(* ------------------------------------------------------------------------- *)

let hcd_assumed : term list ref = ref [];;

let hcd_get (pool:thm list) (tm:term) : thm =
  try hcd_find_fact pool tm
  with Failure _ ->
    (if !hcd_final then
       failwith ("hcd_get: " ^ hcd_short 300 (string_of_term tm)) else
     (hcd_assumed := tm :: !hcd_assumed; ASSUME tm));;

let rec hcd_conj_of2 (pool:thm list) (tm:term) : thm =
  if is_conj tm then CONJ (hcd_conj_of2 pool (lhand tm)) (hcd_conj_of2 pool
    (rand tm))
  else hcd_get pool tm;;

(* the facts of the head h of the pool, as theorems (unquantified) *)
let hcd_by_head (pool:thm list) (h:string) : thm list =
  filter (hcd_head_is h) pool;;

let hcd_chrep : term =
  `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)`;;
let hcd_msg1 : term = `tls_handshake (word 1:byte,body)`;;

(* the hello is not in an exit class: from ~tls_exit_msg *)
let S2N_HCD_NOEXIT = prove
 (`!P cfg (ms:(byte list)list) (m:byte list) (ch:tls_client_hello).
     ~tls_exit_msg P cfg ms m /\ tls_msg_ch m = SOME ch
     ==> ~tls_exit_ch P cfg ms ch`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_exit_msg] THEN MESON_TAC[]);;

let hcd_noexit (pool:thm list) : thm =
  hcd_match_inst S2N_HCD_NOEXIT pool;;

(* the resolution of the receive lemma with the negated exit class *)
let hcd_recv_resolve (pool:thm list) (nx:thm) : thm =
  let rv = find (fun th -> let c = concl th in is_disj c &&
                   (try fst(dest_const(fst(strip_comb(lhand c)))) =
                     "tls_exit_ch"
                    with _ -> false) &&
                   (try fst(dest_const(fst(strip_comb(lhand(rand c))))) =
                     "tls_srv_ch_ok"
                    with _ -> false)) pool in
  let c = concl rv in
  let a = lhand c in
  DISJ_CASES rv (CONTR (rand c) (MP (NOT_ELIM nx) (ASSUME a))) (ASSUME (rand
    c));;

let hcd_msgs_append_eq : thm = prove
 (`!(tr:tls_ev list) (m:byte list).
     tls_ev_msgs (APPEND tr [EvMsg T m]) = APPEND (tls_ev_msgs tr) [m]`,
  REWRITE_TAC[TLS_EV_MSGS_APPEND; tls_ev_msgs; APPEND]);;

(* the io part: the region (io,iol) is read the same at the exit *)
let hcd_io_part (pool:thm list) (io_same:thm) (p:term) : thm =
  let p0 = vsubst [`s0:armstate`,`s':armstate`] p in
  let entry = hcd_get pool p0 in
  PURE_REWRITE_RULE [SYM io_same] entry;;

let hcd_choice_part (rr:thm) (p:term) : thm =
  let th = PURE_REWRITE_CONV [hcd_msgs_append_eq] p in
  let p' = rand (concl th) in
  let c2 = CONJUNCT2 rr in
  if aconv (concl c2) p' then EQ_MP (SYM th) c2
  else failwith "hcd_choice_part: shape";;

let hcd_bufs_split (pool:thm list) : thm =
  let b = find (fun th -> aconv (concl th) `s2n_int_bufs (conn:int64)
    (live0:H->(int64#num)list) (h1:H) (s':armstate)`) pool in
  EQ_MP (SPECL [`conn:int64`; `live0:H->(int64#num)list`; `h1:H`;
                `s':armstate`] S2N_HSL_INT_BUFS_SPLIT) b;;

let hcd_part (pool:thm list) (io_same:thm) (rr:thm) (p:term) : thm =
  let hn = (try fst(dest_const(fst(strip_comb p))) with Failure _ -> "") in
  if hn = "s2n_srv_mem_in" then
    (let th = REWR_CONV s2n_srv_mem_in p in
     EQ_MP (SYM th) (hcd_conj_of2 pool (rand (concl th))))
  else if hn = "s2n_hsl_int_bufs_nohio" then
    CONJUNCT1 (hcd_bufs_split pool)
  else if hn = "s2n_int_choice" then hcd_choice_part rr p
  else if is_eq p && (try fst(dest_var(fst(dest_comb(lhs p)))) = "inpf" ||
                          fst(dest_var(fst(dest_comb(lhs p)))) = "outpf"
                      with _ -> false)
  then hcd_io_part pool io_same p
  else hcd_get pool p;;

let hcd_rest (pool:thm list) (io_same:thm) (rr:thm) (rest_t:term) : thm =
  let lem = SPEC_ALL S2N_HCA_REST_RECV_HELLO in
  let (_,eqv) = dest_imp (concl lem) in
  let inst = term_match [] (lhs eqv) rest_t in
  let lem_i = INSTANTIATE inst lem in
  let lem_c = INST [hcd_chrep,`ch:tls_client_hello`] lem_i in
  let (a2,_) = dest_imp (concl lem_c) in
  let prem = hcd_conj_of2 pool a2 in
  let iff = MP lem_c prem in
  let parts = conjuncts (rand (concl iff)) in
  let ths = map (hcd_part pool io_same rr) parts in
  EQ_MP (SYM iff) (end_itlist CONJ ths);;

(* the existential of the view of the entry: a conjunct of the entry        *)
(* invariant (the pending-input part)                                        *)
let hcd_view_ex (pool:thm list) : thm =
  let inv = find (hcd_head_is "s2n_srv_inv_pend_in") pool in
  let cs = hcd_conjuncts_of (REWRITE_RULE[s2n_srv_inv_pend_in] inv) in
  find (fun th -> let c = concl th in is_exists c &&
          can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "tls_srv_view")) c) cs;;

let hcd_abs (pool:thm list) (rr:thm) : thm =
  let ex = hcd_view_ex pool in
  hcd_match_inst (hcd_fix S2N_HCA_INV_ABS_RECV_HELLO ["ch",hcd_chrep])
    (pool @ [ex; CONJUNCT1 rr]);;

(* the invariant send_in at the exit from the pool: abs, rest, stuffer, hio *)
let hcd_inv_send_in (pool:thm list) (w:term) : thm =
  let tinv0 = find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                       "s2n_srv_inv_send_in" with _ -> false) w
                                         in
  let tinv = vsubst [`h1:H`,`h':H`] tinv0 in
  let args = snd(strip_comb tinv) in
  let split = SPECL args S2N_HSL_INV_SPLIT in
  let (abs_t, rest_t, stuf_t, hio_t) =
    (match conjuncts (rand (concl split)) with
       [a;b;c;d] -> (a,b,c,d) | _ -> failwith "hcd_inv_send_in: split") in
  ignore abs_t; ignore stuf_t;
  let nx = hcd_noexit pool in
  let rr = hcd_recv_resolve pool nx in
  let io_same = hcd_io pool in
  let abs = SPEC `tls_g_inp g` (hcd_abs pool rr) in
  let rest = hcd_rest pool io_same rr rest_t in
  let stuf = CONJUNCT2 (hcd_bufs_split pool) in
  let hth = PURE_REWRITE_CONV [tls_g_tr] hio_t in
  let hio = EQ_MP (SYM hth) (hcd_get pool (rand (concl hth))) in
  EQ_MP (SYM split) (CONJ abs (CONJ rest (CONJ stuf hio)));;

(* the heap: the witness h1 of the carved representation, with the heap and *)
(* the block of the connection live (the post of the chain)                  *)
let hcd_heap_facts (pool:thm list) : thm * thm =
  let hr = find (fun th -> aconv (concl th)
     `(heap_repr0:H->armstate->bool) (h1:H) (s':armstate)`) pool in
  let mc = find (fun th -> aconv (concl th)
     `MEM (conn:int64,4280) ((live0:H->(int64#num)list) (h1:H))`) pool in
  (hr,mc);;

(* the success disjunct: pc, the heap and the invariant, and the frame      *)
let hcd_success_tac (pool:thm list) : tactic =
  fun (asl,w) ->
    let inv_th = hcd_inv_send_in pool w in
    let (hr,mc) = hcd_heap_facts pool in
    let x0 = find (fun th -> aconv (concl th) `read X0 s' = word 0:int64`) pool
      in
    let kv = find (fun th -> aconv (concl th)
      `s2n_hsl_keepv conn s' = kept`) pool in
    let flp = find (hcd_head_is "s2n_srv_fl_pos") pool in
    let pool1 = hcd_entry_pool asl in
    let d = hcd_entry_derived pool1 in
    let regs = map (hcd_regeq pool1) ["X19"; "X20"; "X29"; "X30"; "SP"] in
    let frame = hcd_match_inst S2N_HCD_FRAME (pool1 @ d @ regs) in
    (CONJ_TAC THENL
      [CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC;
         EXISTS_TAC `h1:H` THEN
         CONJ_TAC THENL
          [ACCEPT_TAC hr;
           CONJ_TAC THENL
            [ACCEPT_TAC mc;
             DISJ2_TAC THEN
             CONJ_TAC THENL [ACCEPT_TAC x0;
                             CONJ_TAC THENL [ACCEPT_TAC kv;
                                             CONJ_TAC THENL
                                              [ACCEPT_TAC inv_th;
                                               ACCEPT_TAC flp]]]]]];
       MATCH_ACCEPT_TAC frame]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The final tactic of the lift: the prefix (the entry, the discharge of     *)
(* the callee, the post of s2n_establish_session, the cases of its result),  *)
(* the pool of the facts of each case, the chain of the lemmas of the        *)
(* layers and the assembly of the invariant at the exit.                     *)
(* ------------------------------------------------------------------------- *)

(* the abstract facts of the entry: the existential of the pending view of   *)
(* the invariant is destructured                                             *)
(* the conclusions that the tactic added (the pool of the stages is built   *)
(* without them, as the facts of the entry are derived before the view)     *)
let hcd_pend_added : term list ref = ref [];;

let hcd_pend_tac : tactic =
  fun (asl,w) ->
    let pend = snd(find (fun (_,th) ->
      hcd_head_is "s2n_srv_inv_pend_in" th) asl) in
    let th1 = REWRITE_RULE[s2n_srv_inv_pend_in] pend in
    let cs = hcd_conjuncts_of th1 in
    let exv = find (fun th -> is_exists (concl th)) cs in
    let (mt,gl,jf) =
      (MAP_EVERY ASSUME_TAC (filter (fun th -> th != exv) cs) THEN
       X_CHOOSE_THEN `st:tls_server_state`
         (fun v -> STRIP_ASSUME_TAC (REWRITE_RULE[tls_srv_view] v)) exv)
      (asl,w) in
    (match gl with
       [(asl',_)] ->
         let old = map (fun (_,th) -> concl th) asl in
         hcd_pend_added :=
           filter (fun t -> not (exists (aconv t) old))
                  (map (fun (_,th) -> concl th) asl')
     | _ -> ());
    (mt,gl,jf);;

(* the stages of the pool of a goal *)
let hcd_all_stages (asl:(string*thm)list) : thm list =
  hcd_node_limit := 20000; hcd_variants := false;
  hcd_plugin_pool := []; hcd_plugin_memo := [];
  let lp = ref (hcd_pool_all asl) in
  lp := hcd_stage2 !lp;
  lp := hcd_stage3 !lp;
  lp := !lp @ [hcd_cfg_same !lp];
  lp := hcd_stage4 !lp;
  lp := !lp @ hcd_ini_ne !lp;
  lp := !lp @ hcd_all_filter !lp;
  lp := !lp @ hcd_carve_filter !lp;
  lp := !lp @ hcd_group_oldc !lp;
  !lp;;

(* the case of the flags with bit 5 set is excluded *)
let hcd_goal_a_tac : tactic =
  fun (asl,w) ->
    let bit5 = snd(find (fun (_,th) ->
      aconv (concl th) `bit 5 (fle':byte)`) asl) in
    let asl0 = filter (fun (_,th) ->
      not (exists (aconv (concl th)) !hcd_pend_added)) asl in
    let pool0 = hcd_all_stages asl0 in
    let pp = hcd_copy_pool pool0 true in
    let nb5 = hcd_nobit5 pp in
    CONTR_TAC (MP (NOT_ELIM nb5) bit5) (asl,w);;

(* the success case: the invariant at the exit from the pool and the chain *)
let hcd_goal_b_tac : tactic =
  fun (asl,w) ->
    let asl0 = filter (fun (_,th) ->
      not (exists (aconv (concl th)) !hcd_pend_added)) asl in
    let pool0 = hcd_all_stages asl0 in
    let pn = hcd_pool (map snd asl) in
    let newf = filter (fun f ->
      not (exists (fun g -> aconv (concl g) (concl f)) pool0)) pn in
    let fi = hcd_unfold_fact s2n_srv_fields_in
      (find (fun f -> hcd_head_is "s2n_srv_fields_in" f && hcd_at_s0 f)
            pool0) in
    let baseU = hcd_unify_hello (pool0 @ newf @ fi) @ !hcd_extra_facts in
    let poolF = hcd_chain baseU in
    hcd_success_tac poolF (asl,w);;

let hcd_close_tac : tactic =
  fun (asl,w) ->
    if exists (fun (_,th) -> aconv (concl th) `bit 5 (fle':byte)`) asl
    then hcd_goal_a_tac (asl,w) else hcd_goal_b_tac (asl,w);;

(* the existential of the discharge lemma of the call, destructured *)
let hcd_esd_strip_tac : tactic =
  fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_exists (concl th)) asl) in
    (UNDISCH_THEN (concl th) STRIP_ASSUME_TAC) (asl,w);;

(* The dispatch fact of the contract (the table entry of the handshake type  *)
(* and the message number) mentions two reads that the ghosts of the entry   *)
(* replace: the invariant of the instance tactics has it with the reads, so  *)
(* the assumption is added with the ghosts replaced by their definitions     *)
let hcd_unghost_tac : tactic =
  fun (asl,w) ->
    let has_c nm t = can (find_term (fun u -> try fst(dest_const u) = nm
                                              with _ -> false)) t in
    let geqs = map (vsubst [`s0:armstate`,`s:armstate`]) s2n_hsl_ch_ghost_eqs
      in
    let geq = mapfilter (fun e ->
      snd(find (fun (_,th) -> aconv (concl th) e) asl)) geqs in
    let facts = filter (fun (_,th) -> let c = concl th in
      has_c "tls13_sm_writer_gcc13_O2" c && has_c "LET" c &&
      not (can (find_term (fun u -> aconv u `read X0 s0:int64`)) c)) asl in
    match facts with
      [] -> ALL_TAC (asl,w)
    | (_,f)::_ ->
        ASSUME_TAC (REWRITE_RULE (map SYM geq) f) (asl,w);;

(* THE TACTIC OF THE LIFT of the handler of the ClientHello: the contract    *)
(* S2N_HSL_CH_RECV_CONTRACT of s2n_hsl_ch_spec.ml                            *)
let S2N_HCD_RECV_TAC : tactic =
  S2N_HSL_CH_ENTRY_TAC THEN
  hcd_unghost_tac THEN
  S2N_HSL_CH_AT_TAC S2N_HSL_CH_ESD2_RS2 `s0:armstate` THEN
  hcd_esd_strip_tac THEN
  hcd_match_tac (INST_TYPE [s2n_hsl_ch_ko_ty,`:K`] S2N_CHV2_ES_CHR_DISCHARGE)
    THEN
  S2N_HSL_CH_AT_TAC S2N_HSL_CH_ES_ANTPRE `s0:armstate` THEN
  hcd_es_tac THEN
  (STRIP_TAC THENL [hcd_fail_tac; ALL_TAC]) THEN
  S2N_HSL_CH_AT_TAC S2N_KT_INST_HYP `s0:armstate` THEN
  S2N_HSL_CH_AT_TAC S2N_KT_INST_CLOSURE2 `s0:armstate` THEN
  S2N_HSL_CH_AT_TAC S2N_KT_INST_KT2 `s0:armstate` THEN
  S2N_HSL_CH_AT_TAC S2N_KT_INST_PRES `s0:armstate` THEN
  S2N_HSL_CH_AT_TAC S2N_HSL_CH_KT_FACTS `s0:armstate` THEN
  hcd_s0_tac THEN
  hcd_pend_tac THEN
  REPEAT hcd_split_cond THEN TRY hcd_fail_tac2 THEN
  hcd_close_tac;;
