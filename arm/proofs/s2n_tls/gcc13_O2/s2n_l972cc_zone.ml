(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ZONE OF THE TAIL L972 OF THE WRITE PASS FOR A change_cipher_spec      *)
(* RECORD (the statement is in s2n_l972_ccs_blind_spec.ml, the glue in       *)
(* s2n_l972_ccs_glue_spec.ml).                                               *)
(*                                                                           *)
(* For that record the tail writes only the eight regions of s2n_l972cc_W:   *)
(* the stack window, the thread-local block, errno, the 13 bytes from the    *)
(* read cursor of out and of handshake.io, the bytes of their blobs up to    *)
(* their high water marks, and the message number. It writes neither         *)
(* AWS-LC's region nor the hashes, the secrets or the crypto parameters, so  *)
(* the parts of the invariant that read those are blind to it as well, and   *)
(* the zone keeps them readable. It is the zone of s2n_ikh_zone.ml (the      *)
(* package of facts about the blocks s2n_ikh_pkg, with the hashes and the    *)
(* secure parameters) with:                                                  *)
(*  - the holes: the blobs of out and of handshake.io (s2n_l972cc_hb: those  *)
(*    that are not NULL), apart from the other blocks that the connection    *)
(*    owns by the pairwise facts of s2n_owned (S2N_L972CC_PW12,              *)
(*    S2N_L972CC_APART_OF);                                                  *)
(*  - the pieces of the connection (l972cc_cp): all but the cursors and the  *)
(*    flags byte of out (1776 to 1788), those of handshake.io (1896 to       *)
(*    1908) and the message number (2032 to 2035);                           *)
(*  - the known regions (l972cc_k): the first page, the image and its data,  *)
(*    AWS-LC's region and the region of the callbacks;                       *)
(*  - the selected stuffers of the package (l972cc_sel): header_in,          *)
(*    buffer_in, in and alert_in.                                            *)
(* S2N_L972CC_ENV gives the facts about the environment for the known        *)
(* regions, and S2N_L972CC_ZF says that the eight regions are apart from the *)
(* zone, from the facts about the blobs (as S2N_L972K_ZF of s2n_l972_zone.ml *)
(* does for the 25 regions of all the cases).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hfrk_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ccs_blind_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__out__blob__data"; "s2n_connection__out__blob__size";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size"; "s2n_connection_size"];;

(* the hole blocks: the blobs of out and of handshake.io, when they are not  *)
(* NULL                                                                      *)
let s2n_l972cc_hb = new_definition
 `s2n_l972cc_hb (conn:int64) (s:armstate) : (int64#num)list =
    let obd = read (memory :> bytes64
               (word_add conn (word s2n_connection__out__blob__data))) s
    and obs = val(read (memory :> bytes32
               (word_add conn (word s2n_connection__out__blob__size))) s)
    and iod = read (memory :> bytes64
               (word_add conn
                 (word s2n_connection__handshake__io__blob__data))) s
    and ios = val(read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__handshake__io__blob__size))) s) in
    FILTER (\b. ~(FST b = word 0))
      [s2n_fp_blk obd obs; s2n_fp_blk iod ios]`;;

(* the pieces of the connection that the tail does not write, and the       *)
(* selected stuffers                                                        *)
let l972cc_cp =
  `[(0,1776); (1789,107); (1909,123); (2036,2244)]:(num#num)list`;;
let l972cc_sel = `[1632;1672;1712;1816]:num list`;;

(* the twelve owned regions are pairwise apart: the blobs of out and of    *)
(* handshake.io (the ninth and the eleventh) are apart from the other      *)
(* blocks and from the connection                                          *)
let S2N_L972CC_PW12 = prove
 (`!(x0:int64#num) (x1:int64#num) (x2:int64#num) (x3:int64#num)
    (x4:int64#num) (x5:int64#num) (x6:int64#num) (x7:int64#num)
    (x8:int64#num) (x9:int64#num) (x10:int64#num) (x11:int64#num).
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> ALL (\q. ALL (nonoverlapping q) [x8;x10])
             [x1;x2;x3;x4;x5;x6;x7;x9;x11] /\
         ALL (nonoverlapping x0) [x8;x10]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]);;

(* the package of apartness facts of a list of holes holds for a sublist   *)
let S2N_L972CC_APART_FILTER = prove
 (`!conn (HB:(int64#num)list) SEL (s:armstate) (Q:int64#num->bool).
     s2n_ikh_apart conn HB SEL s ==> s2n_ikh_apart conn (FILTER Q HB) SEL s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ikh_apart] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC S2N_HFRK_ALL_FILTER THEN FIRST_ASSUM ACCEPT_TAC THEN
      NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_is_all (concl th) && ikh_has_const "MEM" (concl th)
    then MP_TAC th else NO_TAC) THEN
  MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HFRK_ALL_FILTER THEN
  ASM_MESON_TAC[]);;

(* the other blocks that the connection owns are apart from the two blobs  *)
(* (the flags byte of out has the bit alloced, a fact of the shape of      *)
(* s2n_int_heap)                                                           *)
let S2N_L972CC_APART0 = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s
   ==> s2n_ikh_apart conn
        [s2n_fp_blk (read (memory :> bytes64
           (word_add conn (word 1752))) s)
           (val (read (memory :> bytes32 (word_add conn (word 1760))) s));
         s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872))) s)
           (val (read (memory :> bytes32 (word_add conn (word 1880))) s))]
        [1632;1672;1712;1816] s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the stuffer out owns its blob (the shape) *)
  SUBGOAL_THEN `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp then
       MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_heap; s2n_int_shape; LET_DEF; LET_END_DEF]
            hp)) else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun hp ->
      if negw_has_head "s2n_int_heap" hp then
        let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF]
                              hp) in
        let pw = find (fun t -> ikh_head_is "PAIRWISE" (concl t)) cs in
        let cfgap = find (fun t -> ikh_is_all (concl t) &&
           ikh_has_const "s2n_owned" (concl t) &&
           ikh_has_const "nonoverlapping" (concl t) &&
           not (ikh_has_const "MEM" (concl t)) &&
           not (ikh_has_const "s2n_fp_foreign" (concl t))) cs in
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE[ALL] (MATCH_MP S2N_L972CC_PW12
             (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pw))) @
           CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
                        cfgap))
      else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))`]) THEN
  REWRITE_TAC[s2n_ikh_apart; ALL; S2N_WORD_ADD_NEST; MEM] THEN
  CONV_TAC(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV)) THEN
  REWRITE_TAC[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES; AND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST [hfrk_close_tac;
         DISCH_THEN(fun bit0 -> ASSUME_TAC bit0 THEN
                      RULE_ASSUM_TAC(REWRITE_RULE[bit0])) THEN
         REPEAT CONJ_TAC THEN hfrk_close_tac]);;

(* the same for the holes that are not NULL (the list s2n_l972cc_hb)       *)
let S2N_L972CC_APART_OF = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s
   ==> s2n_ikh_apart conn (s2n_l972cc_hb conn s) [1632;1672;1712;1816] s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_l972cc_hb; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC S2N_L972CC_APART_FILTER THEN
  MP_TAC(SPEC_ALL S2N_L972CC_APART0) THEN ASM_REWRITE_TAC[]);;

(* the holes are owned regions (the blob of out needs the bit alloced) and *)
(* not NULL, and the pointers that are not NULL are in the list of the     *)
(* holes                                                                   *)
let S2N_L972CC_HB_OWNED = prove
 (`!(conn:int64) (s:armstate).
     bit 0 (read (memory :> bytes8 (word_add conn (word 1788))) s)
     ==> ALL (\hb. MEM hb (s2n_owned conn s)) (s2n_l972cc_hb conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_l972cc_hb; s2n_owned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HFRK_ALL_FILTER THEN REWRITE_TAC[ALL; MEM]);;

let S2N_L972CC_HB_NONNULL = prove
 (`!conn (s:armstate). ALL (\hb. ~(FST hb = word 0)) (s2n_l972cc_hb conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_l972cc_hb; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

let S2N_L972CC_HB_MEM = prove
 (`!conn (s:armstate).
     (~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1752))) s,
               val(read (memory :> bytes32 (word_add conn (word 1760))) s))
              (s2n_l972cc_hb conn s)) /\
     (~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
               val(read (memory :> bytes32 (word_add conn (word 1880))) s))
              (s2n_l972cc_hb conn s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_l972cc_hb; LET_DEF; LET_END_DEF; MEM_FILTER; MEM; FST;
              s2n_fp_blk] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The environment and the windows apart from the zone.                      *)
(* ------------------------------------------------------------------------- *)

(* the known regions with the region of AWS-LC, the blocks of the          *)
(* allocator and the windows                                               *)
let S2N_L972CC_ENV = prove
 (`!pc sk n (stackpointer:int64) (tlsb:int64) (ea:int64) el (ka:int64) kl
    (blocked:int64) (io:int64) iol (eloc:int64) (regions:(int64#num)list)
    align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     s2n_srv_apart_stack pc sk n stackpointer tlsb ea el ka kl blocked io iol
       eloc regions /\
     heap_repr h s
     ==> PAIRWISE nonoverlapping (live h) /\
         ALL (\b. EX (contained b) regions) (live h) /\
         ALL (\b. ALL (\x. nonoverlapping x b)
                [word 0,4096; word pc,846976; word(pc + 1016080),205832;
                 ka,kl; io,iol]) (live h) /\
         (ALL (nonoverlapping (word_sub stackpointer (word (sk + n)),sk + n))
              regions /\
          ALL (nonoverlapping (word_sub stackpointer (word (sk + n)),sk + n))
              [word 0,4096; word pc,846976; word(pc + 1016080),205832;
               ka,kl; io,iol]) /\
         (ALL (nonoverlapping (tlsb:int64,36)) regions /\
          ALL (nonoverlapping (tlsb:int64,36))
              [word 0,4096; word pc,846976; word(pc + 1016080),205832;
               ka,kl; io,iol]) /\
         (ALL (nonoverlapping (eloc:int64,4)) regions /\
          ALL (nonoverlapping (eloc:int64,4))
              [word 0,4096; word pc,846976; word(pc + 1016080),205832;
               ka,kl; io,iol])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\b. EX (contained b) (regions:(int64#num)list))
                    ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_LIVE_ALL_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_LIVE_PAIRWISE THEN
    MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if negw_has_head "s2n_srv_apart_fixed" th then
      MP_TAC(REWRITE_RULE[s2n_srv_apart_fixed; ALLPAIRS; ALL; ALL_APPEND] th)
      else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if negw_has_head "s2n_srv_apart_stack" th then
      MP_TAC(REWRITE_RULE[s2n_srv_apart_stack; ALLPAIRS; ALL; ALL_APPEND] th)
      else NO_TAC) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `EX (contained (b:int64#num)) (regions:(int64#num)list)`
      ASSUME_TAC THENL
     [UNDISCH_TAC `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    REPEAT CONJ_TAC THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[]]);;

(* the known regions of the zone                                           *)
let l972cc_k =
  `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
    ka:int64,kl:num; io:int64,iol:num]`;;

(* the eight regions are apart from the zone                               *)
let S2N_L972CC_ZF_STMT =
 `!pc sk n (stackpointer:int64) (tlsb:int64) (ea:int64) el (ka:int64) kl
    (blocked:int64) (io:int64) iol (eloc:int64) (regions:(int64#num)list)
    align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (conn:int64) (iod:int64) ios hwm (obd:int64) obs ohwm
    (HB:(int64#num)list).
     allocator_model regions align heap_repr live alloc free /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     s2n_srv_apart_stack pc sk n stackpointer tlsb ea el ka kl blocked io iol
       eloc regions /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h) /\
     hwm <= ios /\ ios < 2 EXP 64 /\
     (iod = word 0 ==> hwm = 0) /\
     (~(iod = word 0)
      ==> MEM (iod,ios) (live h) /\ MEM (iod,ios) HB /\ ~(iod = conn) /\
          17413 <= ios) /\
     ohwm <= obs /\ obs < 2 EXP 64 /\
     (obd = word 0 ==> ohwm = 0) /\
     (~(obd = word 0)
      ==> MEM (obd,obs) (live h) /\ MEM (obd,obs) HB /\
          ~((obd,obs) = (conn,s2n_connection_size)))
     ==> s2n_ikh_zf conn [(0,1776); (1789,107); (1909,123); (2036,2244)]
           [word 0,4096; word pc,846976; word(pc + 1016080),205832; ka,kl;
            io,iol]
           (FILTER (\b. ~(MEM b HB)) (live h))
           (s2n_l972cc_W stackpointer sk n tlsb eloc conn iod hwm obd ohwm)`;;

(* the known regions are apart from a live block                           *)
let l972cc_kn_at (b:term) : tactic =
  MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`; b; l972cc_k]
                S2N_HFRK_KB_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* the windows of the environment                                          *)
let l972cc_env_win_tac : tactic =
  MATCH_MP_TAC S2N_HFRK_ZF_ENV THEN EXISTS_TAC `regions:(int64#num)list` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC];;

(* a window inside a hole block (a blob), or nothing                       *)
let l972cc_blob_tac (bd:term) (sz:term) (extra:tactic) : tactic =
  ASM_CASES_TAC (mk_eq(bd,`word 0:int64`)) THENL
   [MATCH_MP_TAC S2N_HFRK_NONOV_EMPTY_ALL THEN REWRITE_TAC[SND] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && aconv (lhand(concl th)) (mk_eq(bd,`word 0:int64`))
      then ACCEPT_TAC(MP th (ASSUME (mk_eq(bd,`word 0:int64`)))) else NO_TAC);
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) &&
         aconv (lhand(concl th)) (mk_neg(mk_eq(bd,`word 0:int64`))) &&
         can (find_term (fun t -> t = sz)) (concl th)
      then STRIP_ASSUME_TAC(MP th (ASSUME (mk_neg(mk_eq(bd,`word 0:int64`)))))
      else NO_TAC) THEN
    MATCH_MP_TAC S2N_HFRK_ZF_HOLE THEN EXISTS_TAC (mk_pair(bd,sz)) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[];
      extra;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_IKH_ALL_APART_SUB THEN
      EXISTS_TAC (mk_pair(bd,sz)) THEN CONJ_TAC THENL
       [l972cc_kn_at (mk_pair(bd,sz)) THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[]];
      FIRST_ASSUM ACCEPT_TAC]];;

let S2N_L972CC_ZF = prove(S2N_L972CC_ZF_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
    `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`]
    S2N_L972CC_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  l972cc_kn_at `(conn:int64,s2n_connection_size)` THEN
  SUBGOAL_THEN `ALL (\p. FST p + SND p <= s2n_connection_size)
                  [(0,1776); (1789,107); (1909,123); (2036,2244)]`
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[s2n_ikh_zf; s2n_l972cc_W; ALL] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [l972cc_env_win_tac; ALL_TAC] THENL
   [hfrk_field_tac;
    l972cc_blob_tac `obd:int64` `obs:num`
      (FIRST_ASSUM ACCEPT_TAC);
    hfrk_field_tac;
    l972cc_blob_tac `iod:int64` `ios:num`
      (REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[]);
    hfrk_field_tac]);;
