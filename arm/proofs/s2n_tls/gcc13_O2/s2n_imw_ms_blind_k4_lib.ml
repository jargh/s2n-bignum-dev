(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE LIBRARY OF THE BLINDNESS LEMMA OF THE MESSAGE SEND THAT ALLOCATES THE *)
(* OUTPUT BUFFER (S2N_IMS_BLIND_K4 of s2n_imw_ms_spec.ml; the proof is in    *)
(* s2n_imw_ms_blind_k4_proof.ml). The method is that of                      *)
(* s2n_imw_ms_blind_lib.ml: the part of the invariant holds at the state     *)
(* after the call by agreement with the state before on its read set, which  *)
(* the zone of the window contains. The difference is the blob of out: it is *)
(* NULL before the call (no hole) and the new block (ob,nb) of the allocator *)
(* after it, so the fields of the blob that the call changes are not pieces  *)
(* of the zone, and the heap part of the invariant, which reads them, is not *)
(* transferred by agreement: S2N_IMK_HEAP proves it for the new state from   *)
(* the old one (the read set of the heap part without those fields, the new  *)
(* block apart from the live blocks of the old heap).                        *)
(*                                                                           *)
(* The sections: the zone (the pieces of the connection without the fields   *)
(* of the blob of out) and the bytes of the window; the blob of the new      *)
(* block; the heap part; the classification lemmas and the transfer lemmas   *)
(* of the parts (the table imk_tbl).                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_blind_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* The pieces of the connection of the zone, the read set of the heap part   *)
(* without the fields of the blob of out that the call changes.              *)
(* ------------------------------------------------------------------------- *)

(* the pieces of the connection of the zone of K4: the fields of the blob of
   out are not among them (the call changes them) *)
let imk_cp = `[(0,1752); (1788,1); (1792,104); (1900,8); (1909,195);
  (2112,2168)]:(num#num)list`;;

(* the read set of the heap part without the fields of the blob of out that
   the call changes (the flags byte of out is kept, and read) *)
let s2n_imk_fpl_hi_c = new_definition
 `s2n_imk_fpl_hi_c (conn:int64) : (int64#num)list =
    APPEND (s2n_fpl_hi_stuffer conn s2n_connection__header_in)
     (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__buffer_in)
      (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__in)
       (APPEND [word_add (word_add conn (word s2n_connection__out)) (word
         36),1;
                word_add conn (word (s2n_connection__out + 36)),1]
        (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__alert_in)
         (APPEND (s2n_imb_fpl_hi_hio conn)
          [word_add conn (word s2n_connection__prf_space),8;
           word_add conn (word s2n_connection__handshake__hashes),8;
           word_add conn (word s2n_connection__initial),8;
           word_add conn (word s2n_connection__secure),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__data),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__size),4])))))`;;

let s2n_imk_fpl_heap_int = new_definition
 `s2n_imk_fpl_heap_int (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                   (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_imk_fpl_hi_c conn)
     (APPEND (s2n_fpl_roots conn s)
      (APPEND (s2n_fpl_map conn s)
       (APPEND (s2n_fp_default_certs config)
        (APPEND (s2n_fp_default_pkeys config s)
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (s2n_fp_foreign cfg conn ms s))))))`;;

(* ------------------------------------------------------------------------- *)
(* The bytes of the window of the statement for the regions of the zone: the *)
(* out stuffer is a piece of the window (36 bytes, and the flags byte kept). *)
(* ------------------------------------------------------------------------- *)

(* the bytes of the window of the statement for the regions of the zone (the
   out stuffer is a piece of the window: 36 bytes and the flags byte kept) *)
let S2N_IMK_BAG_STMT =
 `!(sp:int64) sk n (tlsb:int64) (eloc:int64) (io:int64) iol (conn:int64)
    (ka:int64) kl (t1:int64) (t2:int64)
    (C:(int64#num)list) (lv:(int64#num)list) (s:armstate) (s':armstate).
     (!a:int64. ALL (nonoverlapping (a,1))
        (APPEND [word_sub sp (word(sk + n)),sk + n; tlsb,36;
                 word_add sp (word 120),4; eloc,4; io,iol; conn,4;
                 word_add conn (word 576),16; word_add conn (word 1752),40;
                 word_add conn (word 1858),1; word_add conn (word 1896),4;
                 word_add conn (word 1908),1; word_add conn (word 2104),8;
                 ka,kl; t1,16; t2,16] C)
        ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (\blk. read (memory :> bytes blk) s' = read (memory :> bytes blk) s)
         lv /\
     read (memory :> bytes(word_add conn (word 4),1748)) s' =
     read (memory :> bytes(word_add conn (word 4),1748)) s /\
     read (memory :> bytes32 conn) s' = read (memory :> bytes32 conn) s /\
     read (memory :> bytes8 (word_add conn (word 1858))) s' =
     read (memory :> bytes8 (word_add conn (word 1858))) s /\
     read (memory :> bytes8 (word_add conn (word 1788))) s' =
     read (memory :> bytes8 (word_add conn (word 1788))) s
     ==> !a:int64.
           ALL (nonoverlapping (a,1))
             [word_sub sp (word(sk + n)),sk + n; tlsb,36;
              word_add sp (word 120),4; eloc,4; io,iol;
              word_add conn (word 1752),36; word_add conn (word 1789),3;
              word_add conn (word 1896),4; word_add conn (word 1908),1;
              word_add conn (word 2104),8; ka,kl; t1,16; t2,16] /\
           (ALL (nonoverlapping (a,1)) C \/ EX (contained (a,1)) lv)
           ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`;;

let imk_bag1_tac =
  SUBGOAL_THEN `read (memory :> bytes(conn:int64,4)) (s':armstate) = read
    (memory :> bytes(conn,4)) (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IKH_RD32_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 1788),1))
    (s':armstate) = read (memory :> bytes(word_add conn (word 1788),1))
    (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMB_RD8_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 1858),1))
    (s':armstate) = read (memory :> bytes(word_add conn (word 1858),1))
    (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMB_RD8_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let imk_bag2_tac =
  imb_kp_split `conn:int64` `4` THEN
  imb_kp_split `word_add (conn:int64) (word 4)` `1748` THEN
  imb_kp_split `word_add (conn:int64) (word 1788)` `1` THEN
  imb_kp_split `word_add (conn:int64) (word 1858)` `1`;;

let imk_bag3_tac : tactic = fun g ->
  let a = `a:int64` and c = `conn:int64` in
  let nov r = subst [r,`RR:int64#num`] `nonoverlapping (a:int64,1) RR` in
  let f t = ims_find t g in
  let w_all = CONJUNCTS (REWRITE_RULE[ALL] (f `ALL (nonoverlapping (a:int64,1))
      [word_sub (sp:int64) (word (sk + n)),sk + n; (tlsb:int64),36;
       word_add sp (word 120),4; (eloc:int64),4; (io:int64),(iol:num);
       word_add (conn:int64) (word 1752),36; word_add conn (word 1789),3;
       word_add conn (word 1896),4; word_add conn (word 1908),1;
       word_add conn (word 2104),8; (ka:int64),(kl:num);
       (t1:int64),16; (t2:int64),16]`)) in
  let wf r = find (fun th -> aconv (concl th) (nov r)) w_all in
  let cn k m = mk_pair(mk_comb(mk_comb(`word_add:int64->int64->int64`,c),
                  mk_comb(`word:num->int64`, mk_small_numeral k)),
                    mk_small_numeral m) in
  let p5 = wf (cn 1752 36) and p6 = f (nov (cn 1788 1))
  and p7 = wf (cn 1789 3) in
  let u5 = imb_union a c 1752 36 1 p5 p6 in
  let u7 = imb_union a c 1752 37 3 u5 p7 in
  let ct = MP (ISPECL [c; `4`; `576`; `16`; `1748`] S2N_NEGW_CONTAINED_OFF2)
              (EQT_ELIM (NUM_REDUCE_CONV `4 <= 576 /\ 576 + 16 <= 4 + 1748
                /\ 1748 < 2 EXP 64`)) in
  let u576 = MP (SPECL [a; cn 576 16; cn 4 1748] S2N_IMB_NOV_SUB)
                (CONJ (f (nov (cn 4 1748))) ct) in
  MAP_EVERY ASSUME_TAC (u7 :: u576 :: w_all) g;;

let imk_bag4_tac : tactic =
  FIRST_X_ASSUM(fun asm0 ->
    if (try (is_forall (concl asm0) && can (find_term (fun t -> t = `word_add
      (conn:int64) (word 576)`)) (concl asm0)) with _ -> false)
    then
      SUBGOAL_THEN `ALL (nonoverlapping (a:int64,1))
        (APPEND [word_sub (sp:int64) (word(sk + n)),sk + n; (tlsb:int64),36;
                 word_add sp (word 120),4; (eloc:int64),4;
                   (io:int64),(iol:num); (conn:int64),4;
                 word_add conn (word 576),16; word_add conn (word 1752),40;
                 word_add conn (word 1858),1; word_add conn (word 1896),4;
                 word_add conn (word 1908),1; word_add conn (word 2104),8;
                 (ka:int64),(kl:num); (t1:int64),16; (t2:int64),16] C)`
        (fun th -> ACCEPT_TAC(MP (SPEC `a:int64` asm0) th)) THEN
      REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM
        ACCEPT_TAC] THEN
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
        NO_TAC]
    else NO_TAC);;

let S2N_IMK_BAG = prove(S2N_IMK_BAG_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  X_GEN_TAC `a:int64` THEN STRIP_TAC THENL
   [imk_bag1_tac THEN imk_bag2_tac THEN imk_bag3_tac THEN imk_bag4_tac;
     imb_bag5_tac]);;

(* ------------------------------------------------------------------------- *)
(* The zone with the crypto parameter blocks as the only holes; the new      *)
(* block does not wrap around the address space.                             *)
(* ------------------------------------------------------------------------- *)

(* a window apart from the zone with the crypto parameter blocks as live
   blocks is apart from the zone that has their prefixes in place of the
   blocks (the out blob is not a hole: it is NULL) *)
let S2N_IMK_ZONE_MONO = prove
 (`!conn CP K0 (live:H->(int64#num)list) (h:H)
    (b1:int64#num) (b2:int64#num) (p1:int64#num) (p2:int64#num)
    (w:int64#num).
     ALL (nonoverlapping w) (s2n_ikh_zone conn CP K0 (live h)) /\
     MEM b1 (live h) /\ MEM b2 (live h) /\
     ~(b1 = (conn,s2n_connection_size)) /\
     ~(b2 = (conn,s2n_connection_size)) /\
     contained p1 b1 /\ contained p2 b2
     ==> ALL (nonoverlapping w)
           (s2n_ikh_zone conn CP (APPEND K0 [p1;p2])
              (FILTER (\b. ~(MEM b [b1;b2])) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    ikh_has_const "s2n_ikh_zone" (concl th))) THEN
  REWRITE_TAC[s2n_ikh_zone; ALL_APPEND; ALL; APPEND; GSYM ALL_MEM;
              MEM_FILTER; MEM] THEN
  DISCH_TAC THEN X_GEN_TAC `x:int64#num` THEN
  REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM] THEN
  SUBGOAL_THEN `nonoverlapping (w:int64#num) b1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `b1:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (w:int64#num) b2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `b2:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM];
    FIRST_X_ASSUM(SUBST_ALL_TAC) THEN
    MATCH_MP_TAC S2N_IMB_NOV_SUB2 THEN EXISTS_TAC `b1:int64#num` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST_ALL_TAC) THEN
    MATCH_MP_TAC S2N_IMB_NOV_SUB2 THEN EXISTS_TAC `b2:int64#num` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM] THEN
    ASM_MESON_TAC[]]);;

let S2N_IMK_PARAM_BLOCKS = prove
 (`!(conn:int64) (ini:int64) (sec:int64).
     nonoverlapping (conn,4280) (ini,952) /\
     nonoverlapping (conn,4280) (sec,952)
     ==> ~((ini,952) = (conn,4280)) /\ ~((sec,952) = (conn,4280)) /\
         contained (ini,936) (ini,952) /\ contained (sec,936) (sec,952)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_NONOV_NE THEN REWRITE_TAC[SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IKH_NONOV_NE THEN REWRITE_TAC[SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`ini:int64`; `0`; `936`; `952`] S2N_NEGW_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`sec:int64`; `0`; `936`; `952`] S2N_NEGW_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* the apartness of the package without the first hole *)
let S2N_IMK_APART_TL = prove
 (`!(conn:int64) (x:int64#num) (HB:(int64#num)list) (SEL:num list)
    (s:armstate).
     s2n_imb_apart conn (CONS x HB) SEL s ==> s2n_imb_apart conn HB SEL s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imb_apart; ALL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ALL] THEN
  CONV_TAC TAUT);;

let S2N_IMK_FILTER_NIL = prove
 (`!(l:(int64#num)list). FILTER (\b. ~(MEM b ([]:(int64#num)list))) l = l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER; MEM]);;

(* the new block of out does not wrap around the address space: it is
   inside a region of the allocator, whose end is below the top *)
let S2N_IMK_CONTAINED_STRICT = prove
 (`!(x:int64) k (a:int64) n.
     contained (x,k) (a,n) /\ val a + n < 2 EXP 64
     ==> val x + k < 2 EXP 64`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?j. j < n /\ (2 EXP 64 - 1 == val(a:int64) + j) (mod (2 EXP 64))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 EXP 64 - val(x:int64) - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    SUBGOAL_THEN `val(x:int64) + 2 EXP 64 - val x - 1 = 2 EXP 64 - 1`
     (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `j:num`)) (concl th))) THEN
  REWRITE_TAC[CONG] THEN
  SUBGOAL_THEN `(val(a:int64) + j) MOD 2 EXP 64 = val a + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(2 EXP 64 - 1) MOD 2 EXP 64 = 2 EXP 64 - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_IMK_EX_STRICT = prove
 (`!(regions:(int64#num)list) (x:int64) k.
     EX (contained (x,k)) regions /\
     ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions
     ==> val x + k < 2 EXP 64`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_IMK_CONTAINED_STRICT THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `n:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IMK_NEW_NOWRAP_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let hyp = mk_conj(env, `(heap_repr:H->armstate->bool) (h2:H) (s2:armstate)
    /\ MEM (ob2:int64,nb2:num) ((live:H->(int64#num)list) h2)`) in
  let concl_ = `val (ob2:int64) + nb2 < 2 EXP 64` in
  list_mk_forall(vs @ [`h2:H`; `s2:armstate`; `ob2:int64`; `nb2:num`],
                 mk_imp(hyp,concl_));;

let S2N_IMK_NEW_NOWRAP = prove(S2N_IMK_NEW_NOWRAP_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_env_facts_tac THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h2:H`; `s2:armstate`;
       `(ob2:int64,nb2:num)`] S2N_NEGW_LIVE_CONTAINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `ob2:int64`; `nb2:num`]
               S2N_IMK_EX_STRICT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The blocks that the connection owns after the call: the blob of out, NULL *)
(* and empty before, is the new block.                                       *)
(* ------------------------------------------------------------------------- *)

(* the blocks that the connection owns after the call: the blob of out, NULL
   and empty before, is the new block *)
let S2N_IMK_NOV_NEW = prove
 (`!(x:int64#num) (r:int64#num) (L:(int64#num)list).
     (SND x = 0 \/ MEM x L) /\ ALL (nonoverlapping r) L
     ==> nonoverlapping x r /\ nonoverlapping r x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`xa:int64`; `xn:num`; `ra:int64`; `rn:num`;
                       `L:(int64#num)list`] THEN
  REWRITE_TAC[SND] THEN STRIP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (nonoverlapping (ra:int64,rn:num))
                   (L:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(xa:int64,xn:num)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]]);;

let S2N_IMK_ALL_NOV = prove
 (`!(l:(int64#num)list) (r:int64#num) (L:(int64#num)list).
     ALL (\b. SND b = 0 \/ MEM b L) l /\ ALL (nonoverlapping r) L
     ==> ALL (\x. nonoverlapping x r /\ nonoverlapping r x) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
                             ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMK_NOV_NEW THEN EXISTS_TAC `L:(int64#num)list` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`r:int64#num`; `L:(int64#num)list`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_IMK_FOREIGN_UPD = prove
 (`!(x0:int64#num) x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 (ob:int64) (nb:num)
    (live:H->(int64#num)list) (h:H) (h':H)
    (FR:(int64#num)list) (K3:(int64#num)list).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     ALL (nonoverlapping (ob,nb)) (live h) /\
     ALL (\r. EX (contained r) K3 \/
              (EX (contained r) (live h) /\
               ALL (nonoverlapping r)
                 [x0;x1;x2;x3;x4;x5;x6;x7;(word 0,0);x9;x10;x11])) FR
     ==> ALL (\r. EX (contained r) K3 \/
                  (EX (contained r) (live h') /\
                   ALL (nonoverlapping r)
                     [x0;x1;x2;x3;x4;x5;x6;x7;(ob,nb);x9;x10;x11])) FR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (\r. EX (contained r) K3 \/
              (EX (contained r) ((live:H->(int64#num)list) (h:H)) /\
               ALL (nonoverlapping r)
                 [x0;x1;x2;x3;x4;x5;x6;x7;(word 0:int64,0);x9;x10;x11])) FR`
                   THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `r:int64#num` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[S2N_IMB_EX_MONO];
      UNDISCH_TAC `ALL (nonoverlapping r)
        [x0;x1;x2;x3;x4;x5;x6;x7;(word 0:int64,0);x9;x10;x11]` THEN
      REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      (* the region r is inside a live block of h, apart from the new one *)
      UNDISCH_TAC `EX (contained r) ((live:H->(int64#num)list) (h:H))` THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC S2N_IMB_NOV_SUB_L THEN EXISTS_TAC `b:int64#num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ALL (nonoverlapping (ob:int64,nb:num))
                    ((live:H->(int64#num)list) (h:H))` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `b:int64#num`)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]]]);;

let S2N_IMK_ALL_MONO = prove
 (`!(l:(int64#num)list) (L:(int64#num)list) (L':(int64#num)list).
     ALL (\b. SND b = 0 \/ MEM b L) l /\ (!b. MEM b L ==> MEM b L')
     ==> ALL (\b. SND b = 0 \/ MEM b L') l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (\b. SND b = 0 \/ MEM b (L:(int64#num)list))
                   (l:(int64#num)list)` THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `b:int64#num` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let S2N_IMK_OWNED_UPD = prove
 (`!(x0:int64#num) x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 (ob:int64) (nb:num)
    (live:H->(int64#num)list) (h:H) (h':H) (C:int64#num).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     MEM (ob,nb) (live h') /\ ALL (nonoverlapping (ob,nb)) (live h) /\
     nonoverlapping (ob,nb) C /\
     ALL (\b. SND b = 0 \/ MEM b (live h))
         [x0;x1;x2;x3;x4;x5;x6;x7;(word 0,0);x9;x10;x11] /\
     PAIRWISE nonoverlapping
         [x0;x1;x2;x3;x4;x5;x6;x7;(word 0,0);x9;x10;x11] /\
     ALL (\r. SND r = 0 \/ nonoverlapping r C)
         [x0;x1;x2;x3;x4;x5;x6;x7;(word 0,0);x9;x10;x11]
     ==> ALL (\b. SND b = 0 \/ MEM b (live h'))
           [x0;x1;x2;x3;x4;x5;x6;x7;(ob,nb);x9;x10;x11] /\
         PAIRWISE nonoverlapping
           [x0;x1;x2;x3;x4;x5;x6;x7;(ob,nb);x9;x10;x11] /\
         ALL (\r. SND r = 0 \/ nonoverlapping r C)
           [x0;x1;x2;x3;x4;x5;x6;x7;(ob,nb);x9;x10;x11]`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let mono = el 0 cs and memnew = el 1 cs and novlive = el 2 cs
    and novc = el 3 cs and allmem = el 4 cs and pw = el 5 cs
    and allc = el 6 cs in
    let lst = `[x0;x1;x2;x3;x4;x5;x6;x7;(word 0:int64,0);x9;x10;x11]:
               (int64#num)list` in
    let allmem' = MATCH_MP S2N_IMK_ALL_MONO (CONJ allmem mono) in
    let allnov = MATCH_MP S2N_IMK_ALL_NOV (CONJ allmem novlive) in
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV)
                   (REWRITE_RULE[ALL] allmem')) @
       CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV)
                   (REWRITE_RULE[ALL] allnov)) @
       CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV)
                   (REWRITE_RULE[PAIRWISE; ALL] pw)) @
       CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV)
                   (REWRITE_RULE[ALL] allc))) THEN
    ASSUME_TAC memnew THEN ASSUME_TAC novc) THEN
  REWRITE_TAC[ALL; PAIRWISE] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The heap part after the call that allocates the blob of out.              *)
(* ------------------------------------------------------------------------- *)

(* the heap part after the call that allocates the blob of out: the read set
   without the fields of the blob that change, the blob NULL before and the
   new block (ob,nb) after *)
let S2N_IMK_HEAP_STMT =
 `!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) (h':H) ms
    (s:armstate) (s':armstate) (ob:int64) (nb:num).
     s2n_agree (s2n_imk_fpl_heap_int cfg conn ms s) s s' /\
     read (memory :> bytes64 (word_add conn (word 1752))) s' = ob /\
     read (memory :> bytes32 (word_add conn (word 1760))) s' = word nb /\
     read (memory :> bytes32 (word_add conn (word 1764))) s' = word nb /\
     bit 0 (read (memory :> bytes8 (word_add conn (word 1768))) s') /\
     read (memory :> bytes8 (word_add conn (word 1788))) s' = word 3 /\
     read (memory :> bytes8 (word_add conn (word 1788))) s = word 3 /\
     read (memory :> bytes64 (word_add conn (word 1752))) s = word 0 /\
     ~(ob = word 0) /\ nb < 2 EXP 32 /\ val ob + nb < 2 EXP 64 /\
     MEM (ob,nb) (live h') /\ ALL (nonoverlapping (ob,nb)) (live h) /\
     (!b. MEM b (live h) ==> MEM b (live h'))
     ==> s2n_int_heap pc cfg conn live h ms s
         ==> s2n_int_heap pc cfg conn live h' ms s'`;;

(* the facts that the proof uses: the old heap part at s with the live blocks
   of h' (monotone), the unfolding of the definitions of the parts, the
   blocks that the connection owns (the blob of out is the empty region
   before the call and the new block after it: an update of one element of
   the list of twelve) and the foreign regions that are apart from them *)
let imk_heap_fpdefs =
  [s2n_imk_fpl_heap_int; s2n_imk_fpl_hi_c; s2n_fpl_hi_stuffer;
   s2n_imb_fpl_hi_hio; s2n_fpl_map; s2n_fpl_map_c; s2n_fpl_map_f];;

let imk_heap_defs = [s2n_int_heap; s2n_int_shape; s2n_int_blobs; ALL];;

let imk_heap_lemmas =
  [S2N_AGREE_DEFAULT_CERTS; S2N_FP_CERTS_AGREE; S2N_FP_MAP_ONLY_EQ;
   S2N_FP_FOREIGN_EQ; S2N_HEAP_PKEYS_AGREE_N];;

let imk_mono_ref = ref TRUTH;;

let imk_prep1 : tactic =
  let expand = imk_heap_fpdefs @ [S2N_AGREE_NIL; S2N_AGREE_CONS;
    S2N_AGREE_APPEND; MAP; LET_DEF; LET_END_DEF] in
  REPEAT (DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_forall c &&
       (let b = snd(strip_forall c) in is_imp b &&
          (try fst(dest_const(fst(strip_comb(lhand b)))) = "MEM"
           with _ -> false))
    then (imk_mono_ref := th; ALL_TAC) else NO_TAC) THEN
  (fun (asl,w) ->
     let facts = filter (fun th -> not(is_agree_atom th) &&
       (is_eq(concl th) || is_neg(concl th))) (map snd asl) in
     let atoms = filter is_agree_atom (map snd asl) in
     let exps = List.concat (map (fun th ->
         let th' = REWRITE_RULE (expand @ facts) th in
         if concl th' = `T` then [] else CONJUNCTS th') atoms) in
     MAP_EVERY ASSUME_TAC exps (asl,w)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (S2N_RD_NORM @ [LET_DEF; LET_END_DEF])) THEN
  S2N_DERIVE_TAC imk_heap_lemmas;;

let imk_usable th = let c = concl th in is_eq c || is_neg c ||
  (try fst(dest_const(fst(strip_comb c))) = "bit" with Failure _ -> false);;

let imk_nest th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
  (REWRITE_RULE[S2N_WORD_ADD_NEST] th);;

let rec imk_flat th = if is_conj(concl th) then imk_flat (CONJUNCT1 th) @
  imk_flat (CONJUNCT2 th) else [th];;

let S2N_IMK_NOV_MEM = prove
 (`!(r:int64#num) (x:int64#num) (L:(int64#num)list).
     ALL (nonoverlapping r) L /\ MEM x L ==> nonoverlapping r x`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* phase 2: the facts about the out blob *)
let imk_facts_tac : tactic =
  FIRST_ASSUM(fun th ->
    if aconv (concl th) `s2n_int_heap pc cfg (conn:int64)
         (live:H->(int64#num)list) (h:H) ms (s:armstate)`
    then MP_TAC(MATCH_MP S2N_IMB_OUT_FACTS th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word nb:int32) = nb` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY (fun th -> ASSUME_TAC th)
   [WORD_BLAST `bit 0 (word 3:byte)`; WORD_BLAST `bit 1 (word 3:byte)`;
    WORD_BLAST `~bit 2 (word 3:byte)`];;

let imk_prep2 : tactic =
  REWRITE_TAC (imk_heap_defs @ S2N_RD_NORM @ [LET_DEF; LET_END_DEF]) THEN
  ASM_REWRITE_TAC[] THEN S2N_SUBREG_TAC THEN ASM_REWRITE_TAC[];;

let imk_prep3 : tactic =
  REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[];;

(* the old heap part (with the live blocks of h') and its pieces *)
let imk_rest_facts : tactic = fun (asl,w) ->
  let asm tm = snd(find (fun (_,th) -> aconv (concl th) tm) asl) in
  let h0 = asm `s2n_int_heap pc cfg (conn:int64) (live:H->(int64#num)list)
    (h:H) ms (s:armstate)` in
  let h1 = MATCH_MP S2N_IMB_HEAP_MONO (CONJ !imk_mono_ref h0) in
  let facts = filter imk_usable (map snd asl) in
  let u1 = imk_nest (REWRITE_RULE (imk_heap_defs @ S2N_RD_NORM @
                                   [LET_DEF; LET_END_DEF] @ facts) h1) in
  (MAP_EVERY ASSUME_TAC (imk_flat u1)) (asl,w);;

(* the owned blocks and the foreign regions with the new block of out *)
let imk_owned_facts : tactic = fun (asl,w) ->
  let asm tm = snd(find (fun (_,th) -> aconv (concl th) tm) asl) in
  let facts = filter imk_usable (map snd asl) in
  let facts_n = facts @ map imk_nest facts in
  let conv = REWRITE_CONV ([s2n_owned; LET_DEF; LET_END_DEF; s2n_fp_blk;
                            S2N_WORD_ADD_NEST] @ S2N_RD_NORM) THENC
             DEPTH_CONV NUM_ADD_CONV in
  let simp = REWRITE_RULE (COND_ID :: facts_n) in
  let own0 = simp (conv `s2n_owned conn (s:armstate)`)
  and own1 = simp (conv `s2n_owned conn (s':armstate)`) in
  let xs = dest_list (rand (concl own0)) in
  let (x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11) =
    (match xs with [a;b;c;d;e;f;g;h;i;j;k;l] -> (a,b,c,d,e,f,g,h,i,j,k,l)
                 | _ -> failwith "imk_owned_facts: length") in
  if x8 <> `word 0:int64,0` then failwith "imk_owned_facts: slot 8 of s" else
  let ys = dest_list (rand (concl own1)) in
  if el 8 ys <> `ob:int64,nb:num` then failwith "imk_owned_facts: slot 8 of s'"
    else
  let h0 = asm `s2n_int_heap pc cfg (conn:int64) (live:H->(int64#num)list)
    (h:H) ms (s:armstate)` in
  let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap] h0) in
  let norm th = simp (imk_nest (REWRITE_RULE (own0 :: S2N_RD_NORM @ [LET_DEF;
    LET_END_DEF]) th)) in
  let allmem0 = norm (el 2 cs) and pw0 = norm (el 3 cs) and allc0 = norm (el 7
    cs) in
  let cfgpart = imk_nest (REWRITE_RULE (S2N_RD_NORM @ [LET_DEF; LET_END_DEF])
    (el 4 cs)) in
  let memc = CONJUNCT1 cfgpart in
  let cterm = rand (rator (concl memc)) in
  let novlive = asm `ALL (nonoverlapping (ob:int64,nb:num))
    ((live:H->(int64#num)list) (h:H))` in
  let novc = MP (ISPECL [`(ob:int64,nb:num)`; cterm; `(live:H->(int64#num)list)
    (h:H)`] S2N_IMK_NOV_MEM) (CONJ novlive memc) in
  let upd = ISPECL [x0;x1;x2;x3;x4;x5;x6;x7;x9;x10;x11; `ob:int64`; `nb:num`;
      `live:H->(int64#num)list`; `h:H`; `h':H`; cterm] S2N_IMK_OWNED_UPD in
  let memnew = asm `MEM (ob:int64,nb:num) ((live:H->(int64#num)list) (h':H))`
    in
  let res = MP upd (end_itlist CONJ [!imk_mono_ref; memnew; novlive; novc;
    allmem0; pw0; allc0]) in
  let fo0 = norm (el 6 cs) in
  let fo1 = simp (MATCH_MP S2N_IMK_FOREIGN_UPD (end_itlist CONJ [!imk_mono_ref;
    novlive; fo0])) in
  (MAP_EVERY ASSUME_TAC (own1 :: fo1 :: imk_flat (simp res))) (asl,w);;

let imk_goal_tac : tactic =
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `read (memory :> bytes64 (word_add (read (memory :> bytes64
    (word_add (conn:int64) (word s2n_connection__config))) (s:armstate))
    (word s2n_config__domain_name_to_cert_map))) s = word 0` THEN
  imk_prep1 THEN imk_facts_tac THEN imk_prep2 THEN imk_prep3 THEN
  imk_rest_facts THEN imk_owned_facts THEN ASM_REWRITE_TAC[LE_REFL];;

let S2N_IMK_HEAP = prove(S2N_IMK_HEAP_STMT, imk_goal_tac);;

let () = if frees S2N_IMK_HEAP_STMT <> [] then failwith "S2N_IMK_HEAP_STMT";;

(* ------------------------------------------------------------------------- *)
(* The classification lemmas of the read sets of the parts and their         *)
(* transfer lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

(* the template of the classification of the read set of the heap part of K4 *)
let imk_templates : (string * term * tactic) list = [
 "HEAP_INT_K4",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_imb_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_imk_fpl_heap_int cfg conn ms s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_imb_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IMB_PKG_FACTS pk) else NO_TAC) THEN
  REWRITE_TAC[s2n_imk_fpl_heap_int; LET_DEF; LET_END_DEF; S2N_IKH_ZC_APPEND]
    THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_IKH_FIELDS_TAC [s2n_imk_fpl_hi_c; s2n_fpl_hi_stuffer;
                        s2n_imb_fpl_hi_hio];
    (* the roots *)
    REWRITE_TAC[s2n_fpl_roots; LET_DEF; LET_END_DEF; S2N_IKH_ZC_NIL;
                S2N_IKH_ZC_CONS; S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IMB_ATOM_TAC];
    (* the map *)
    REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
                S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
    CONJ_TAC THENL
     [S2N_IMB_ATOM_TAC;
      MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
      EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
      ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];
    (* the slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IMB_ATOM_TAC];
    (* the private key slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
      `\p:num#int64. (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key),8)`
      S2N_IKH_ZC_MAP_LIST)) THEN
    X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                  `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
                 S2N_CFG_REL_CERT_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[SND] THEN
    MATCH_MP_TAC S2N_IKH_ZC_MEM2 THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    EXISTS_TAC `SND (p:num#int64)` THEN
    EXISTS_TAC `(s2n_cert_chain_and_key_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    (* the certificates of cfg_rel *)
    MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FP_CERTS_IN_CFG_REL];
    (* the foreign regions *)
    REWRITE_TAC[s2n_fp_foreign; S2N_IKH_ZC_APPEND] THEN ASM_REWRITE_TAC[]]];;

let imk_all_templates =
  filter (fun (n,_,_) -> n <> "HEAP_INT_NK") imb_all_templates @
  imk_templates;;

let (imk_ok, imk_bad) = ikh_prove_all imk_cp imb_kk imb_sel imk_all_templates;;

let () = if imk_bad <> [] then
  failwith ("imk_ok: no classification lemma for " ^
            String.concat "," imk_bad);;

let imk_parts_dec : (string * thm * string) list =
  map (fun (n,a,t) ->
        if n = "s2n_int_heap" then (n, S2N_IMK_HEAP, "HEAP_INT_K4")
        else (n,a,t)) imb_parts_dec;;

let imk_tbl =
  List.concat (map (fun (n,a,t) ->
    try [n, s2n_ikh_xf_build_rio a (assoc t imk_ok)]
    with Failure m -> failwith ("imk_tbl: " ^ n ^ ": " ^ m)) imb_parts_plain) @
  List.concat (map (fun (n,a,t) ->
    try [n, imb_xf_build_rio a (assoc t imk_ok)]
    with Failure m -> failwith ("imk_tbl: " ^ n ^ ": " ^ m)) imk_parts_dec);;
