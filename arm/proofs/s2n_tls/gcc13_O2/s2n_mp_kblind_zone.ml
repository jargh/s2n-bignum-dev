(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ZONE OF THE CALLEES OF s2n_handshake_message_process: THE PART K OF   *)
(* THE INVARIANT IS BLIND TO THE REGIONS THAT THEY WRITE (s2n_mp_wbuf), THE  *)
(* STACK WINDOW AND THE TLS BLOCK (S2N_MP_KBLIND of s2n_mp_kblind_spec.ml).*)
(*                                                                           *)
(* The zone is that of s2n_ikh_zone.ml (the pieces of the connection that    *)
(* are not written, the known regions, the live blocks other than the        *)
(* holes) with:                                                              *)
(*  - the holes: the blob of buffer_in, inside which the blob of the stuffer *)
(*    `in` is a view (the bytes of `in` that the wipe overwrites), and the   *)
(*    blob of handshake.io, those that are not NULL (s2n_mpkb_hb); the       *)
(*    stuffer part of the invariant (s2n_int_bufs, s2n_int_shape and         *)
(*    s2n_int_blobs at the entry state) fixes where the written bytes of     *)
(*    `in` are (S2N_MPKB_IN_FACTS), which K does not;                        *)
(*  - the pieces of the connection (mpkb_cp): all but the fields that the    *)
(*    callees write: the inline buffer of header_in, its cursors and flags   *)
(*    byte, the cursors of buffer_in and its flags byte, the stuffer `in`,   *)
(*    in_status, and the cursors and the high water mark of handshake.io;    *)
(*  - the known regions (mpkb_k): the first page, the image and its data,    *)
(*    AWS-LC's region and the region of the callbacks;                       *)
(*  - the selected stuffers of the package of facts (mpkb_sel): header_in,   *)
(*    out and alert_in (the blob of buffer_in is a hole, `in` owns no blob). *)
(* S2N_MPKB_ZF says that the eleven regions are apart from the zone, from    *)
(* the facts about the two blobs (S2N_MPKB_IN_ALL, S2N_MPKB_IO_ALL).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hfrk_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__buffer_in__blob__data";
   "s2n_connection__buffer_in__blob__size";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size"; "s2n_connection_size"];;

(* the pieces of the connection that the callees do not write, the known    *)
(* regions and the selected stuffers                                         *)
let mpkb_cp =
  `[(0,1624); (1629,27); (1669,27); (1704,4); (1709,3); (1752,40);
    (1796,100); (1908,2372)]:(num#num)list`;;
let mpkb_k =
  `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
    ka:int64,kl:num; io:int64,iol:num]`;;
let mpkb_sel = `[1632;1752;1816]:num list`;;

(* ------------------------------------------------------------------------- *)
(* The holes and their apartness.                                            *)
(* ------------------------------------------------------------------------- *)

(* the hole blocks: the blob of buffer_in (the blob of the stuffer in is a   *)
(* view inside it) and the blob of handshake.io, when they are not NULL      *)
let s2n_mpkb_hb = new_definition
 `s2n_mpkb_hb (conn:int64) (s:armstate) : (int64#num)list =
    let bd = read (memory :> bytes64
               (word_add conn (word s2n_connection__buffer_in__blob__data)))
               s
    and bs = val(read (memory :> bytes32
               (word_add conn (word s2n_connection__buffer_in__blob__size)))
               s)
    and iod = read (memory :> bytes64
               (word_add conn
                 (word s2n_connection__handshake__io__blob__data))) s
    and ios = val(read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__handshake__io__blob__size))) s) in
    FILTER (\b. ~(FST b = word 0))
      [s2n_fp_blk bd bs; s2n_fp_blk iod ios]`;;

(* the twelve owned regions are pairwise apart: the blobs of buffer_in and *)
(* of handshake.io (the seventh and the eleventh) are apart from the other *)
(* blocks and from the connection                                          *)
let S2N_MPKB_PW12 = prove
 (`!(x0:int64#num) (x1:int64#num) (x2:int64#num) (x3:int64#num)
    (x4:int64#num) (x5:int64#num) (x6:int64#num) (x7:int64#num)
    (x8:int64#num) (x9:int64#num) (x10:int64#num) (x11:int64#num).
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> ALL (\q. ALL (nonoverlapping q) [x6;x10])
             [x1;x2;x3;x4;x5;x7;x8;x9;x11] /\
         ALL (nonoverlapping x0) [x6;x10]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]);;

(* the package of apartness facts of a list of holes holds for a sublist   *)
let S2N_MPKB_APART_FILTER = prove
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
(* (the flags bytes of buffer_in and out have the bit alloced, a fact of   *)
(* the shape of s2n_int_heap)                                              *)
let S2N_MPKB_APART0 = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s
   ==> s2n_ikh_apart conn
        [s2n_fp_blk (read (memory :> bytes64
           (word_add conn (word 1672))) s)
           (val (read (memory :> bytes32 (word_add conn (word 1680))) s));
         s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872))) s)
           (val (read (memory :> bytes32 (word_add conn (word 1880))) s))]
        [1632;1752;1816] s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the stuffers buffer_in and out own their blobs (the shape) *)
  SUBGOAL_THEN `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1708))) (s:armstate)) /\
                bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) s)` ASSUME_TAC THENL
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
          (CONJUNCTS (REWRITE_RULE[ALL] (MATCH_MP S2N_MPKB_PW12
             (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pw))) @
           CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
                        cfgap))
      else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
        can (find_term (fun t -> t = `1708`)) (concl th) &&
        can (find_term (fun t -> t = `1788`)) (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1708))) (s:armstate))`;
                              ASSUME `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))`]) THEN
  REWRITE_TAC[s2n_ikh_apart; ALL; S2N_WORD_ADD_NEST; MEM] THEN
  CONV_TAC(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV)) THEN
  REWRITE_TAC[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES; AND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST [hfrk_close_tac;
         DISCH_THEN(fun bit0 -> ASSUME_TAC bit0 THEN
                      RULE_ASSUM_TAC(REWRITE_RULE[bit0])) THEN
         REPEAT CONJ_TAC THEN hfrk_close_tac]);;

(* the same for the holes that are not NULL (the list s2n_mpkb_hb)         *)
let S2N_MPKB_APART_OF = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s
   ==> s2n_ikh_apart conn (s2n_mpkb_hb conn s) [1632;1752;1816] s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_mpkb_hb; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC S2N_MPKB_APART_FILTER THEN
  MP_TAC(SPEC_ALL S2N_MPKB_APART0) THEN ASM_REWRITE_TAC[]);;

(* the holes are owned regions (the blob of buffer_in needs the bit        *)
(* alloced) and not NULL, and the pointers that are not NULL are in the    *)
(* list of the holes                                                       *)
let S2N_MPKB_HB_OWNED = prove
 (`!(conn:int64) (s:armstate).
     bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s)
     ==> ALL (\hb. MEM hb (s2n_owned conn s)) (s2n_mpkb_hb conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_mpkb_hb; s2n_owned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HFRK_ALL_FILTER THEN REWRITE_TAC[ALL; MEM]);;

let S2N_MPKB_HB_NONNULL = prove
 (`!conn (s:armstate). ALL (\hb. ~(FST hb = word 0)) (s2n_mpkb_hb conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_mpkb_hb; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

let S2N_MPKB_HB_MEM = prove
 (`!conn (s:armstate).
     (~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1672))) s,
               val(read (memory :> bytes32 (word_add conn (word 1680))) s))
              (s2n_mpkb_hb conn s)) /\
     (~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
               val(read (memory :> bytes32 (word_add conn (word 1880))) s))
              (s2n_mpkb_hb conn s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_mpkb_hb; LET_DEF; LET_END_DEF; MEM_FILTER; MEM; FST;
              s2n_fp_blk] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The environment and the facts about the blobs.                            *)
(* ------------------------------------------------------------------------- *)

(* the facts of the environment: the allocator model and the apartness of  *)
(* the regions and of the window, from the environment hypothesis          *)
let S2N_MPKB_ENV_OF = prove
 (`!pc imp sk w cbw (stackpointer:int64) (tlsb:int64) (ea:int64) el ev
    (ka:int64) kl (conn:int64) (blocked:int64) (io:int64) iol (eloc:int64)
    fair_r fair_w (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    inpf outpf intr (regions:(int64#num)list) align
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) mdr (mo:num->K) mds
    (H:tls_hashf) HL aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads
    SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
    (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
    (ro:num->Q) tl tt.
     s2n_srv_env_hyp pc imp sk w cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
       intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
       blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc
       ksz sko SIGN dps xv xo dhv dho rko ro tl tt
     ==> allocator_model regions align heap_repr live alloc free /\
         s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
         s2n_srv_apart_stack pc sk w stackpointer tlsb ea el ka kl blocked io
           iol eloc regions`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_srv_env_stack] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the known regions with the region of AWS-LC, the blocks of the          *)
(* allocator and the windows                                               *)
let S2N_MPKB_ENV = prove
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

(* the facts about the blob of `in` (a view inside the blob of buffer_in)  *)
(* and the data pointer of `in`, from the stuffer part of the invariant    *)
let S2N_MPKB_IN_FACTS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s /\ s2n_int_shape conn s /\
     s2n_int_blobs conn live h s
     ==> (read (memory :> bytes64 (word_add conn (word 1712))) s = word 0
          ==> val(read (memory :> bytes32 (word_add conn (word 1744))) s) =
              0) /\
         (~(read (memory :> bytes64 (word_add conn (word 1712))) s = word 0)
          ==> ~(read (memory :> bytes64 (word_add conn (word 1672))) s =
                word 0) /\
              read (memory :> bytes64 (word_add conn (word 1712))) s =
              word_add (read (memory :> bytes64
                         (word_add conn (word 1672))) s) (word 5) /\
              5 + val(read (memory :> bytes32
                           (word_add conn (word 1744))) s) <=
              val(read (memory :> bytes32 (word_add conn (word 1680))) s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_bufs" th then
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_bufs; ALL; S2N_WORD_ADD_NEST; LET_DEF;
                       LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if negw_has_head "s2n_int_stuffer" th &&
        can (find_term (fun t -> t = `1712`)) (concl th)
      then MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                       S2N_WORD_ADD_NEST] th))
      else NO_TAC) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if negw_has_head "s2n_int_shape" th then
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1720)))
                      (s:armstate)) = 0` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_EQ_0] THEN
      FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
          aconv (lhand(concl th)) `read (memory :> bytes64
            (word_add conn (word 1712))) (s:armstate) = word 0` &&
          can (find_term (fun t -> t = `1720`)) (concl th)
        then ACCEPT_TAC(MP th (ASSUME `read (memory :> bytes64
            (word_add conn (word 1712))) (s:armstate) = word 0`))
        else NO_TAC);
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(read (memory :> bytes32 (word_add conn (word 1744))) (s:armstate))
       <= val(read (memory :> bytes32 (word_add conn (word 1720))) s)`;
      `val(read (memory :> bytes32 (word_add conn (word 1720))) (s:armstate))
       = 0`] THEN ARITH_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
        can (find_term (fun t -> t = `5`)) (concl th)
      then DISJ_CASES_THEN2
             (fun h0 -> CONTR_TAC(MP (NOT_ELIM(ASSUME `~(read (memory :>
                 bytes64 (word_add conn (word 1712))) (s:armstate) =
                 word 0)`)) h0))
             STRIP_ASSUME_TAC th
      else NO_TAC) THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
          aconv (lhand(concl th)) `read (memory :> bytes64
            (word_add conn (word 1672))) (s:armstate) = word 0` &&
          can (find_term (fun t -> t = `1680`)) (concl th)
        then MP_TAC(MP th (ASSUME `read (memory :> bytes64
            (word_add conn (word 1672))) (s:armstate) = word 0`))
        else NO_TAC) THEN
      REWRITE_TAC[GSYM VAL_EQ_0] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(read (memory :> bytes32 (word_add conn (word 1720)))
            (s:armstate)) + 5 <=
         val(read (memory :> bytes32 (word_add conn (word 1680))) s)`] THEN
      ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(read (memory :> bytes32 (word_add conn (word 1744)))
            (s:armstate)) <=
         val(read (memory :> bytes32 (word_add conn (word 1720))) s)`;
        `val(read (memory :> bytes32 (word_add conn (word 1720)))
            (s:armstate)) + 5 <=
         val(read (memory :> bytes32 (word_add conn (word 1680))) s)`] THEN
      ARITH_TAC]]);;

(* the blob of buffer_in is a live block that is not the connection        *)

let S2N_MPKB_BD_FACTS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s /\ s2n_int_shape conn s
     ==> (~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)
          ==> MEM (read (memory :> bytes64 (word_add conn (word 1672))) s,
                   val(read (memory :> bytes32
                         (word_add conn (word 1680))) s)) (live h) /\
              ~((read (memory :> bytes64 (word_add conn (word 1672))) s,
                 val(read (memory :> bytes32
                       (word_add conn (word 1680))) s) =
                 (conn,s2n_connection_size))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_bufs" th then
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_bufs; ALL; S2N_WORD_ADD_NEST; LET_DEF;
                       LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if negw_has_head "s2n_int_stuffer" th &&
        can (find_term (fun t -> t = `1672`)) (concl th)
      then MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                       S2N_WORD_ADD_NEST] th))
      else NO_TAC) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if negw_has_head "s2n_int_shape" th then
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1680)))
                    (s:armstate)) = 16384` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        aconv (lhand(concl th)) `~(read (memory :> bytes64
          (word_add conn (word 1672))) (s:armstate) = word 0)` &&
        can (find_term (fun t -> t = `16384`)) (concl th)
      then ACCEPT_TAC(MP th (ASSUME `~(read (memory :> bytes64
          (word_add conn (word 1672))) (s:armstate) = word 0)`))
      else NO_TAC);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        aconv (lhand(concl th)) `bit 0 (read (memory :> bytes8
          (word_add conn (word 1708))) (s:armstate))` then MP_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
        can (find_term (fun t -> t = `1672`)) (concl th) then
      DISJ_CASES_THEN2
        (fun h0 -> CONTR_TAC(MP (NOT_ELIM(ASSUME `~(read (memory :> bytes64
           (word_add conn (word 1672))) (s:armstate) = word 0)`)) h0))
        ACCEPT_TAC th else NO_TAC);
    REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* the instances q of the assumptions of the shape p ==> q, with p the     *)
(* given term (which is among the assumptions)                             *)
let mpkb_discharge_tac (ante:term) : tactic =
  fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      if is_imp (concl th) && aconv (lhand (concl th)) ante
      then MP th (ASSUME ante) else failwith "") asl in
    MAP_EVERY ASSUME_TAC ths (asl,w);;

(* the facts about the blob of `in` in the form that the lemma of the zone *)
(* asks for: the blob of buffer_in is a live block and a hole              *)
let S2N_MPKB_IN_ALL = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s /\ s2n_int_shape conn s /\
     s2n_int_blobs conn live h s
     ==> (read (memory :> bytes64 (word_add conn (word 1712))) s = word 0
          ==> val(read (memory :> bytes32 (word_add conn (word 1744))) s) =
              0) /\
         (~(read (memory :> bytes64 (word_add conn (word 1712))) s = word 0)
          ==> read (memory :> bytes64 (word_add conn (word 1712))) s =
              word_add (read (memory :> bytes64
                         (word_add conn (word 1672))) s) (word 5) /\
              5 + val(read (memory :> bytes32
                           (word_add conn (word 1744))) s) <=
              val(read (memory :> bytes32 (word_add conn (word 1680))) s) /\
              MEM (read (memory :> bytes64 (word_add conn (word 1672))) s,
                   val(read (memory :> bytes32
                         (word_add conn (word 1680))) s)) (live h) /\
              MEM (read (memory :> bytes64 (word_add conn (word 1672))) s,
                   val(read (memory :> bytes32
                         (word_add conn (word 1680))) s))
                  (s2n_mpkb_hb conn s) /\
              ~((read (memory :> bytes64 (word_add conn (word 1672))) s,
                 val(read (memory :> bytes32
                       (word_add conn (word 1680))) s) =
                 (conn,s2n_connection_size))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `s:armstate`] S2N_MPKB_IN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `s:armstate`] S2N_MPKB_BD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_MPKB_HB_MEM) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        aconv (lhand(concl th)) `~(read (memory :> bytes64
          (word_add conn (word 1712))) (s:armstate) = word 0)` &&
        can (find_term (fun t -> t = `1744`)) (concl th)
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(read (memory :> bytes64
          (word_add conn (word 1712))) (s:armstate) = word 0)`))
      else NO_TAC) THEN
    mpkb_discharge_tac `~(read (memory :> bytes64
               (word_add conn (word 1672))) (s:armstate) = word 0)` THEN
    ASM_REWRITE_TAC[]]);;

(* the facts about the blob of handshake.io in that form                   *)

let S2N_MPKB_IO_ALL = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_shape conn s /\ s2n_int_hio conn live h ms s
     ==> (read (memory :> bytes64 (word_add conn (word 1872))) s = word 0
          ==> val(read (memory :> bytes32 (word_add conn (word 1880))) s) =
              0) /\
         (~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0)
          ==> MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
                   val(read (memory :> bytes32
                         (word_add conn (word 1880))) s)) (live h) /\
              MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
                   val(read (memory :> bytes32
                         (word_add conn (word 1880))) s))
                  (s2n_mpkb_hb conn s) /\
              ~(read (memory :> bytes64 (word_add conn (word 1872))) s =
                conn) /\
              17413 <= val(read (memory :> bytes32
                            (word_add conn (word 1880))) s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_MPKB_HB_MEM) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_shape" th then
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_hio" th then
    MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (REWRITE_RULE[s2n_int_hio; LET_DEF; LET_END_DEF] th))
    else NO_TAC) THEN
  STRIP_TAC THEN CONJ_TAC THEN
  FIRST [DISCH_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN
         FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
           aconv (lhand(concl th)) `read (memory :> bytes64
             (word_add conn (word 1872))) (s:armstate) = word 0` &&
           can (find_term (fun t -> t = `1880`)) (concl th)
         then ACCEPT_TAC(MP th (ASSUME `read (memory :> bytes64
             (word_add conn (word 1872))) (s:armstate) = word 0`))
         else NO_TAC);
         DISCH_TAC THEN
         mpkb_discharge_tac `~(read (memory :> bytes64
             (word_add conn (word 1872))) (s:armstate) = word 0)` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         DISCH_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The eleven regions are apart from the zone.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_MPKB_ZF_STMT =
 `!pc sk n (stackpointer:int64) (tlsb:int64) (ea:int64) el (ka:int64) kl
    (blocked:int64) (io:int64) iol (eloc:int64) (regions:(int64#num)list)
    align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (conn:int64) (HB:(int64#num)list).
     allocator_model regions align heap_repr live alloc free /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     s2n_srv_apart_stack pc sk n stackpointer tlsb ea el ka kl blocked io iol
       eloc regions /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h) /\
     (read (memory :> bytes64 (word_add conn (word 1872))) s = word 0
      ==> val(read (memory :> bytes32 (word_add conn (word 1880))) s) = 0) /\
     (~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
               val(read (memory :> bytes32 (word_add conn (word 1880))) s))
              (live h) /\
          MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
               val(read (memory :> bytes32 (word_add conn (word 1880))) s))
              HB /\
          ~(read (memory :> bytes64 (word_add conn (word 1872))) s = conn) /\
          17413 <= val(read (memory :> bytes32
                        (word_add conn (word 1880))) s)) /\
     (read (memory :> bytes64 (word_add conn (word 1712))) s = word 0
      ==> val(read (memory :> bytes32 (word_add conn (word 1744))) s) = 0) /\
     (~(read (memory :> bytes64 (word_add conn (word 1712))) s = word 0)
      ==> read (memory :> bytes64 (word_add conn (word 1712))) s =
          word_add (read (memory :> bytes64 (word_add conn (word 1672))) s)
                   (word 5) /\
          5 + val(read (memory :> bytes32 (word_add conn (word 1744))) s) <=
          val(read (memory :> bytes32 (word_add conn (word 1680))) s) /\
          MEM (read (memory :> bytes64 (word_add conn (word 1672))) s,
               val(read (memory :> bytes32 (word_add conn (word 1680))) s))
              (live h) /\
          MEM (read (memory :> bytes64 (word_add conn (word 1672))) s,
               val(read (memory :> bytes32 (word_add conn (word 1680))) s))
              HB /\
          ~((read (memory :> bytes64 (word_add conn (word 1672))) s,
             val(read (memory :> bytes32 (word_add conn (word 1680))) s) =
            (conn,s2n_connection_size))))
     ==> s2n_ikh_zf conn
           [(0,1624); (1629,27); (1669,27); (1704,4); (1709,3); (1752,40);
            (1796,100); (1908,2372)]
           [word 0,4096; word pc,846976; word(pc + 1016080),205832; ka,kl;
            io,iol]
           (FILTER (\b. ~(MEM b HB)) (live h))
           (APPEND (s2n_mp_wbuf conn s)
                   [word_sub stackpointer (word(sk + n)),sk + n;
                    tlsb,libs2n_tls_size])`;;

(* the known regions are apart from a live block                           *)

let mpkb_kn_at (b:term) : tactic =
  MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`; b; mpkb_k]
                S2N_HFRK_KB_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* the windows of the environment                                          *)

let mpkb_env_win_tac : tactic =
  MATCH_MP_TAC S2N_HFRK_ZF_ENV THEN EXISTS_TAC `regions:(int64#num)list` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC];;

(* a window inside a hole block                                            *)

let mpkb_hole_tac (hb:term) (cont:tactic) : tactic =
  MATCH_MP_TAC S2N_HFRK_ZF_HOLE THEN EXISTS_TAC hb THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    cont;
    FIRST_ASSUM ACCEPT_TAC ORELSE
    (REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[]);
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_IKH_ALL_APART_SUB THEN EXISTS_TAC hb THEN CONJ_TAC THENL
     [mpkb_kn_at hb THEN FIRST_ASSUM ACCEPT_TAC; cont];
    FIRST_ASSUM ACCEPT_TAC];;

let mpkb_ind_t = `read (memory :> bytes64 (word_add conn (word 1712)))
                    (s:armstate)`
and mpkb_iod_t = `read (memory :> bytes64 (word_add conn (word 1872)))
                    (s:armstate)`;;

(* the window of the blob of `in`: nothing, or inside the blob of          *)
(* buffer_in                                                               *)

let mpkb_in_tac : tactic =
  ASM_CASES_TAC `read (memory :> bytes64 (word_add conn (word 1712)))
                   (s:armstate) = word 0` THENL
   [MATCH_MP_TAC S2N_HFRK_NONOV_EMPTY_ALL THEN REWRITE_TAC[SND] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && aconv (lhand(concl th)) `read (memory :> bytes64
           (word_add conn (word 1712))) (s:armstate) = word 0` &&
         can (find_term (fun t -> t = `1744`)) (concl th)
      then ACCEPT_TAC(MP th (ASSUME `read (memory :> bytes64
           (word_add conn (word 1712))) (s:armstate) = word 0`))
      else NO_TAC);
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && aconv (lhand(concl th)) `~(read (memory :>
           bytes64 (word_add conn (word 1712))) (s:armstate) = word 0)` &&
         can (find_term (fun t -> t = `1744`)) (concl th)
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(read (memory :> bytes64
           (word_add conn (word 1712))) (s:armstate) = word 0)`))
      else NO_TAC) THEN
    mpkb_hole_tac
      `(read (memory :> bytes64 (word_add conn (word 1672))) (s:armstate),
        val(read (memory :> bytes32 (word_add conn (word 1680))) s))`
      (FIRST_ASSUM(fun th -> if is_eq(concl th) && aconv (lhand(concl th))
            `read (memory :> bytes64 (word_add conn (word 1712)))
               (s:armstate)` then SUBST1_TAC th else NO_TAC) THEN
       MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC])];;

(* the window of the blob of handshake.io: nothing, or the whole blob      *)

let mpkb_io_tac : tactic =
  ASM_CASES_TAC `read (memory :> bytes64 (word_add conn (word 1872)))
                   (s:armstate) = word 0` THENL
   [MATCH_MP_TAC S2N_HFRK_NONOV_EMPTY_ALL THEN REWRITE_TAC[SND] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && aconv (lhand(concl th)) `read (memory :> bytes64
           (word_add conn (word 1872))) (s:armstate) = word 0` &&
         can (find_term (fun t -> t = `1880`)) (concl th)
      then ACCEPT_TAC(MP th (ASSUME `read (memory :> bytes64
           (word_add conn (word 1872))) (s:armstate) = word 0`))
      else NO_TAC);
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && aconv (lhand(concl th)) `~(read (memory :>
           bytes64 (word_add conn (word 1872))) (s:armstate) = word 0)` &&
         can (find_term (fun t -> t = `17413`)) (concl th)
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(read (memory :> bytes64
           (word_add conn (word 1872))) (s:armstate) = word 0)`))
      else NO_TAC) THEN
    mpkb_hole_tac
      `(read (memory :> bytes64 (word_add conn (word 1872))) (s:armstate),
        val(read (memory :> bytes32 (word_add conn (word 1880))) s))`
      (MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN REWRITE_TAC[LE_REFL] THEN
       FIRST_ASSUM ACCEPT_TAC)];;

let S2N_MPKB_ZF = prove(S2N_MPKB_ZF_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
    `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`]
    S2N_MPKB_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  mpkb_kn_at `(conn:int64,s2n_connection_size)` THEN
  SUBGOAL_THEN `ALL (\p. FST p + SND p <= s2n_connection_size)
                  [(0,1624); (1629,27); (1669,27); (1704,4); (1709,3);
                   (1752,40); (1796,100); (1908,2372)]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1680)))
                  (s:armstate)) < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word 1680)`; `s:armstate`]
                 S2N_RD32_LT) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1880)))
                  (s:armstate)) < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word 1880)`; `s:armstate`]
                 S2N_RD32_LT) THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_ikh_zf; s2n_mp_wbuf; APPEND; ALL] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [mpkb_env_win_tac; ALL_TAC] THENL
   [hfrk_field_tac; hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    mpkb_in_tac; mpkb_io_tac]);;
