(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ZONE OF THE TAIL L972 OF THE WRITE PASS: THE KEPT PARTS OF THE        *)
(* INVARIANT ARE BLIND TO THE REGIONS THAT THE TAIL WRITES (s2n_l972_W of    *)
(* s2n_l972_kept_spec.ml, s2n_l972k_spec.ml).                                *)
(*                                                                           *)
(* Besides the stack window, the thread-local block, the region of AWS-LC    *)
(* and errno, the tail writes fields of the connection (the cursors and the  *)
(* flags byte of out and of handshake.io, the message number, the extract    *)
(* secret type, seven of the eight secrets, the pointers client and server,  *)
(* the two finished keys and their length) and parts of four blocks that the *)
(* connection owns: the handshake hashes, the secure crypto parameters (the  *)
(* last 48 bytes) and the blobs of out and of handshake.io (up to their high *)
(* water marks). The zone is built as that of the call of s2n_finish_read    *)
(* (s2n_hfrk_zone.ml: the pieces of the connection that are not written, the *)
(* known regions, the live blocks other than the holes), with:               *)
(*  - the holes: the four blocks above (s2n_l972k_hb: those that are not     *)
(*    NULL), apart from each other and from the connection by the pairwise   *)
(*    facts of s2n_owned (S2N_L972K_PW12, S2N_L972K_APART_OF);               *)
(*  - the pieces of the connection (l972k_cp): the fields before the         *)
(*    secrets, the early secret, the four bytes before the extract secret    *)
(*    type, the fields from the pointer client to the cursors of out, from   *)
(*    the flags byte of out to the cursors of handshake.io, from its flags   *)
(*    byte to the finished keys, and from the message number on;             *)
(*  - the selected stuffers of the package of facts (l972k_sel): header_in,  *)
(*    buffer_in, in and alert_in (out and handshake.io are written).         *)
(* S2N_L972K_ZF says that the 25 regions are apart from the zone, from the   *)
(* facts about the blobs of out and of handshake.io (the data NULL has no    *)
(* bytes; otherwise a live block, a hole, and not the connection or the      *)
(* secure parameters); S2N_L972K_OUT_FACTS gives the facts about the blob of *)
(* out from s2n_int_heap and the stuffer.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hfrk_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972k_spec.ml";;

(* the pieces of the connection that the tail does not write, and the        *)
(* selected stuffers                                                         *)
let l972k_cp =
  `[(0,184); (232,48); (568,4); (592,1184); (1789,107); (1909,20);
    (2026,6); (2036,2244)]:(num#num)list`;;
let l972k_sel = `[1632;1672;1712;1816]:num list`;;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__out__blob__data"; "s2n_connection__out__blob__size";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__hashes"; "s2n_connection__secure";
   "s2n_handshake_hashes_size"; "s2n_crypto_parameters_size";
   "s2n_connection_size"];;

(* ------------------------------------------------------------------------- *)
(* The holes and their apartness.                                            *)
(* ------------------------------------------------------------------------- *)

(* the hole blocks: the hashes (496 bytes), the secure crypto parameters     *)
(* (952 bytes), the blob of out and the blob of handshake.io, when they are  *)
(* not NULL                                                                  *)
let s2n_l972k_hb = new_definition
 `s2n_l972k_hb (conn:int64) (s:armstate) : (int64#num)list =
    let hs = read (memory :> bytes64
               (word_add conn (word s2n_connection__handshake__hashes))) s
    and sec = read (memory :> bytes64
               (word_add conn (word s2n_connection__secure))) s
    and obd = read (memory :> bytes64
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
      [s2n_fp_blk hs s2n_handshake_hashes_size;
       s2n_fp_blk sec s2n_crypto_parameters_size;
       s2n_fp_blk obd obs;
       s2n_fp_blk iod ios]`;;

(* the twelve owned regions are pairwise apart: the four holes are apart   *)
(* from the seven other regions (the blobs of the other stuffers, the raw  *)
(* message, the preferences and the initial parameters) and from the       *)
(* connection                                                              *)
let S2N_L972K_PW12 = prove
 (`!(x0:int64#num) (x1:int64#num) (x2:int64#num) (x3:int64#num)
    (x4:int64#num) (x5:int64#num) (x6:int64#num) (x7:int64#num)
    (x8:int64#num) (x9:int64#num) (x10:int64#num) (x11:int64#num).
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> ALL (\q. ALL (nonoverlapping q) [x2;x4;x8;x10])
             [x1;x3;x5;x6;x7;x9;x11] /\
         ALL (nonoverlapping x0) [x2;x4;x8;x10]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]);;

(* the facts of s2n_hfrk_apart for the four holes and the selected         *)
(* stuffers: the other blocks of the connection are apart from the holes   *)
(* (the flags byte of out has the bit alloced, a fact of the shape of      *)
(* s2n_int_heap)                                                           *)
let S2N_L972K_APART0 = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s /\
   ~(read (memory :> bytes64 (word_add conn (word 1912))) s = word 0) /\
   ~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
   ==> s2n_hfrk_apart conn
        [s2n_fp_blk (read (memory :> bytes64
           (word_add conn (word 1912))) s) 496;
         s2n_fp_blk (read (memory :> bytes64
           (word_add conn (word 176))) s) 952;
         s2n_fp_blk (read (memory :> bytes64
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
          (CONJUNCTS (REWRITE_RULE[ALL] (MATCH_MP S2N_L972K_PW12
             (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pw))) @
           CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
                        cfgap))
      else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))`]) THEN
  SUBGOAL_THEN `~(SND (s2n_fp_blk (read (memory :> bytes64
        (word_add conn (word 1912))) (s:armstate)) 496) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_blk; SND] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(SND (s2n_fp_blk (read (memory :> bytes64
        (word_add conn (word 176))) (s:armstate)) 952) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_blk; SND] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `~(SND (s2n_fp_blk (read (memory :> bytes64
        (word_add conn (word 1912))) (s:armstate)) 496) = 0)`;
    ASSUME `~(SND (s2n_fp_blk (read (memory :> bytes64
        (word_add conn (word 176))) (s:armstate)) 952) = 0)`]) THEN
  REWRITE_TAC[s2n_hfrk_apart; ALL; S2N_WORD_ADD_NEST; MEM] THEN
  CONV_TAC(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV)) THEN
  REWRITE_TAC[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES; AND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST [hfrk_close_tac;
         DISCH_THEN(fun bit0 -> ASSUME_TAC bit0 THEN
                      RULE_ASSUM_TAC(REWRITE_RULE[bit0])) THEN
         REPEAT CONJ_TAC THEN hfrk_close_tac]);;

(* the same for the holes that are not NULL (the list s2n_l972k_hb)        *)
let S2N_L972K_APART_OF = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s /\
   ~(read (memory :> bytes64 (word_add conn (word 1912))) s = word 0) /\
   ~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
   ==> s2n_hfrk_apart conn (s2n_l972k_hb conn s) [1632;1672;1712;1816] s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_l972k_hb; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC S2N_HFRK_APART_FILTER THEN
  MP_TAC(SPEC_ALL S2N_L972K_APART0) THEN ASM_REWRITE_TAC[]);;

(* the holes are owned regions (the blob of out needs the bit alloced) and *)
(* not NULL, and the pointers that are not NULL are in the list of the     *)
(* holes                                                                   *)
let S2N_L972K_HB_OWNED = prove
 (`!(conn:int64) (s:armstate).
     bit 0 (read (memory :> bytes8 (word_add conn (word 1788))) s)
     ==> ALL (\hb. MEM hb (s2n_owned conn s)) (s2n_l972k_hb conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_l972k_hb; s2n_owned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HFRK_ALL_FILTER THEN REWRITE_TAC[ALL; MEM]);;

let S2N_L972K_HB_NONNULL = prove
 (`!conn (s:armstate). ALL (\hb. ~(FST hb = word 0)) (s2n_l972k_hb conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_l972k_hb; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

let S2N_L972K_HB_MEM = prove
 (`!conn (s:armstate).
     (~(read (memory :> bytes64 (word_add conn (word 1912))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1912))) s,496)
              (s2n_l972k_hb conn s)) /\
     (~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 176))) s,952)
              (s2n_l972k_hb conn s)) /\
     (~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1752))) s,
               val(read (memory :> bytes32 (word_add conn (word 1760))) s))
              (s2n_l972k_hb conn s)) /\
     (~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
               val(read (memory :> bytes32 (word_add conn (word 1880))) s))
              (s2n_l972k_hb conn s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_l972k_hb; LET_DEF; LET_END_DEF; MEM_FILTER; MEM; FST;
              s2n_fp_blk] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The 25 written regions are apart from the zone.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_L972K_ZF_STMT =
 `!pc sk n (stackpointer:int64) (tlsb:int64) (ea:int64) el (ka:int64) kl
    (blocked:int64) (io:int64) iol (eloc:int64) (regions:(int64#num)list)
    align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (conn:int64) (hs:int64) (sec:int64) (iod:int64) ios hwm (obd:int64) obs
    ohwm (HB:(int64#num)list).
     allocator_model regions align heap_repr live alloc free /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     s2n_srv_apart_stack pc sk n stackpointer tlsb ea el ka kl blocked io iol
       eloc regions /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h) /\
     MEM (hs,496) (live h) /\ MEM (hs,496) HB /\
     MEM (sec,952) (live h) /\ MEM (sec,952) HB /\
     hwm <= ios /\ ios < 2 EXP 64 /\
     (iod = word 0 ==> hwm = 0) /\
     (~(iod = word 0)
      ==> MEM (iod,ios) (live h) /\ MEM (iod,ios) HB /\ ~(iod = conn) /\
          17413 <= ios) /\
     ohwm <= obs /\ obs < 2 EXP 64 /\
     (obd = word 0 ==> ohwm = 0) /\
     (~(obd = word 0)
      ==> MEM (obd,obs) (live h) /\ MEM (obd,obs) HB /\
          ~((obd,obs) = (conn,s2n_connection_size)) /\
          ~((obd,obs) = (sec,952)))
     ==> s2n_ikh_zf conn [(0,184); (232,48); (568,4); (592,1184); (1789,107);
                          (1909,20); (2026,6); (2036,2244)]
           [word 0,4096; word pc,846976; word(pc + 1016080),205832; io,iol;
            sec,8]
           (FILTER (\b. ~(MEM b HB)) (live h))
           (s2n_l972_W stackpointer sk n tlsb ka kl eloc conn hs sec iod hwm
              obd ohwm)`;;

(* a window inside the blob of out, or nothing *)
let l972k_out_tac : tactic =
  ASM_CASES_TAC `obd:int64 = word 0` THENL
   [MATCH_MP_TAC S2N_HFRK_NONOV_EMPTY_ALL THEN REWRITE_TAC[SND] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && aconv (lhand(concl th)) `obd:int64 = word 0`
      then ACCEPT_TAC(MP th (ASSUME `obd:int64 = word 0`)) else NO_TAC);
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) &&
         aconv (lhand(concl th)) `~(obd:int64 = word 0)` &&
         can (find_term (fun t -> t = `obs:num`)) (concl th)
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(obd:int64 = word 0)`))
      else NO_TAC) THEN
    MATCH_MP_TAC S2N_HFRK_ZF_HOLE THEN EXISTS_TAC `(obd:int64,obs:num)` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_IKH_ALL_APART_SUB THEN
      EXISTS_TAC `(obd:int64,obs:num)` THEN CONJ_TAC THENL
       [hfrk_kn_at `(obd:int64,obs:num)` THEN
        MATCH_MP_TAC S2N_HFRK_K1_APART THEN
        REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[]];
      FIRST_ASSUM ACCEPT_TAC]];;

let l972k_zf_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
    `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`]
    S2N_HFRK_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  hfrk_kn_at `(conn:int64,s2n_connection_size)` THEN
  hfrk_kn_at `(hs:int64,496)` THEN
  hfrk_kn_at `(sec:int64,952)` THEN
  SUBGOAL_THEN `ALL (\p. FST p + SND p <= s2n_connection_size)
                  [(0,184); (232,48); (568,4); (592,1184); (1789,107);
                   (1909,20); (2026,6); (2036,2244)]`
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
      [word 0,4096; word pc,846976; word(pc + 1016080),205832; io:int64,iol;
       sec:int64,8]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HFRK_K1_APART THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (hs:int64,496))
      [word 0,4096; word pc,846976; word(pc + 1016080),205832; io:int64,iol;
       sec:int64,8]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HFRK_K1_APART THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_ikh_zf; s2n_l972_W; ALL] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [hfrk_env_win_tac; ALL_TAC] THENL
   [hfrk_hs_tac; hfrk_hs_tac; hfrk_hs_tac;
    hfrk_field_tac; l972k_out_tac; hfrk_field_tac; hfrk_io_tac;
    hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_sec_tac;
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac];;

let S2N_L972K_ZF = prove(S2N_L972K_ZF_STMT, l972k_zf_tac);;

(* ------------------------------------------------------------------------- *)
(* The facts about the blob of out.                                          *)
(* ------------------------------------------------------------------------- *)

(* the blobs of out and of handshake.io are apart from each other          *)
let S2N_L972K_PW_HH = prove
 (`!(x0:int64#num) (x1:int64#num) (x2:int64#num) (x3:int64#num)
    (x4:int64#num) (x5:int64#num) (x6:int64#num) (x7:int64#num)
    (x8:int64#num) (x9:int64#num) (x10:int64#num) (x11:int64#num).
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> nonoverlapping x4 x8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]);;

(* two apart regions, the first one not empty, are different               *)
let S2N_L972K_NE2 = prove
 (`!(x:int64#num) (y:int64#num).
     nonoverlapping x y /\ ~(SND x = 0) ==> ~(y = x)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`x:int64#num`; `y:int64#num`]
                                     S2N_IKH_NONOV_NE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the facts about the blob of out: NULL data has no bytes, and the blob is  *)
(* a live block, not the connection, and not the secure parameters           *)
let S2N_L972K_OUT_FACTS = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s /\
   s2n_int_stuffer (word_add conn (word 1752)) live h s /\
   ~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
   ==> (read (memory :> bytes64 (word_add conn (word 1752))) s = word 0
        ==> val(read (memory :> bytes32 (word_add conn (word 1760))) s) = 0) /\
       (~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0)
        ==> MEM (read (memory :> bytes64 (word_add conn (word 1752))) s,
                 val(read (memory :> bytes32 (word_add conn (word 1760))) s))
                (live h) /\
            ~((read (memory :> bytes64 (word_add conn (word 1752))) s,
               val(read (memory :> bytes32 (word_add conn (word 1760))) s)) =
              (conn,s2n_connection_size)) /\
            ~((read (memory :> bytes64 (word_add conn (word 1752))) s,
               val(read (memory :> bytes32 (word_add conn (word 1760))) s)) =
              (read (memory :> bytes64 (word_add conn (word 176))) s,952)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp then
       MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_heap; s2n_int_shape; LET_DEF; LET_END_DEF]
            hp)) else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* data NULL has size 0 (the shape) *)
  SUBGOAL_THEN `read (memory :> bytes64 (word_add conn (word 1752)))
                  (s:armstate) = word 0
                ==> val(read (memory :> bytes32
                      (word_add conn (word 1760))) s) = 0` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp then
       MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_heap; s2n_int_shape; ALL; LET_DEF;
                       LET_END_DEF] hp)) else NO_TAC) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        aconv (lhand(concl th)) `read (memory :> bytes64
          (word_add conn (word 1752))) (s:armstate) = word 0` &&
        can (find_term (fun t -> t = `1760`)) (concl th)
      then MP_TAC(MP th (ASSUME `read (memory :> bytes64
          (word_add conn (word 1752))) (s:armstate) = word 0`))
      else NO_TAC) THEN
    REWRITE_TAC[VAL_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  (* the blob is live *)
  SUBGOAL_THEN `MEM (read (memory :> bytes64 (word_add conn (word 1752)))
                      (s:armstate),
                     val(read (memory :> bytes32
                           (word_add conn (word 1760))) s))
                    ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_stuffer" th then
       MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                       S2N_WORD_ADD_NEST] th)) else NO_TAC) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        aconv (lhand(concl th)) `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))`
      then MP_TAC(MP th (ASSUME `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))`))
      else NO_TAC) THEN
    STRIP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* apart from the connection and from the secure parameters *)
  FIRST_ASSUM(fun hp ->
      if negw_has_head "s2n_int_heap" hp then
        let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF]
                              hp) in
        let pw = find (fun t -> ikh_head_is "PAIRWISE" (concl t)) cs in
        let pw12 = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pw in
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE[ALL] (MATCH_MP S2N_L972K_PW12 pw12)) @
           [MATCH_MP S2N_L972K_PW_HH pw12])
      else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1788))) (s:armstate))`]) THEN
  SUBGOAL_THEN `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 176)))
                  (s:armstate)) 952 =
                (read (memory :> bytes64 (word_add conn (word 176))) s,952)`
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_blk] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_fp_blk (read (memory :> bytes64
                  (word_add conn (word 1752))) (s:armstate))
                (val(read (memory :> bytes32 (word_add conn (word 1760))) s))
                = (read (memory :> bytes64 (word_add conn (word 1752))) s,
                   val(read (memory :> bytes32
                         (word_add conn (word 1760))) s))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_blk] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 176)))
                  (s:armstate)) 952 =
                (read (memory :> bytes64 (word_add conn (word 176))) s,952)`;
    ASSUME `s2n_fp_blk (read (memory :> bytes64
                  (word_add conn (word 1752))) (s:armstate))
                (val(read (memory :> bytes32 (word_add conn (word 1760))) s))
                = (read (memory :> bytes64 (word_add conn (word 1752))) s,
                   val(read (memory :> bytes32
                         (word_add conn (word 1760))) s))`]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_L972K_NE2 THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC S2N_L972K_NE2 THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV]]);;
