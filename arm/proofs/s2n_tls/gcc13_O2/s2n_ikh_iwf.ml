(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ZONE WITH HOLES FOR THE FLUSH OF THE WRITE PASS: THE PARTS THAT       *)
(* s2n_iwf_rest HAS, AND THEIR FACTS.                                        *)
(*                                                                           *)
(* The flush of the write iteration of s2n_negotiate_impl (S2N_IWF_BLIND of  *)
(* s2n_imw_flush_lift_spec.ml) writes, besides the stack window, the thread- *)
(* local block, the status blocked, errno and the region of the callbacks    *)
(* (io,iol), three regions of the connection: its flags word (4 bytes at the *)
(* start), the cursors of the stuffer out (8 bytes at the read cursor) and   *)
(* the counter wire_bytes_out (8 bytes). The part s2n_iwf_rest of the        *)
(* invariant of the drivers has to be blind to them. The generator of        *)
(* s2n_ikh_gen.ml is extended to it: the parts that s2n_hsl_rest does not    *)
(* have (s2n_iwf_bufs: the stuffers without out but with handshake.io;       *)
(* s2n_iwf_misc: the miscellaneous fields without wire_bytes_out;            *)
(* s2n_iwf_outi: the part of s2n_int_out that does not read the cursors;     *)
(* s2n_srv_hs_in and s2n_srv_io_sending, the state of handshake.io,          *)
(* s2n_srv_io_ro, and the equation of the pending input) get read sets,      *)
(* agreement lemmas and classification templates, and ikh_build_table_x      *)
(* builds the transfer lemmas with them (and with the parts of               *)
(* s2n_ikh_gen.ml) for a zone.                                               *)
(*                                                                           *)
(* The flags word is not a hole of the zone: a part reads it (s2n_cfg_ok),   *)
(* and the statement has the premise that its contents are those of the      *)
(* entry state. S2N_IKH_AGREE_DROP removes such a region from the window of  *)
(* an agreement, given the equality of its contents. The parts that read the *)
(* cursors of out and wire_bytes_out (s2n_srv_out, the stuffers with out of  *)
(* s2n_ikh_gen.ml, s2n_int_misc, s2n_int_out: they are in s2n_iwf_keep, or   *)
(* split) are the ones that the generator reports as uncovered, as they must *)
(* be.                                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_flush_lift_spec.ml";;

(* ========================================================================= *)
(* Read sets and agreement lemmas of the parts of the flush window           *)
(* ========================================================================= *)

let s2n_ikh_fpl_iwf_bufs = new_definition
 `s2n_ikh_fpl_iwf_bufs (conn:int64) : (int64#num)list =
    APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__header_in)))
     (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__buffer_in)))
      (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__in)))
       (APPEND (s2n_fp_stuffer
                  (word_add conn (word s2n_connection__alert_in)))
        (APPEND (s2n_fp_stuffer
                  (word_add conn (word s2n_connection__handshake__io)))
                [word_add conn (word s2n_connection__in),8;
                 word_add conn (word (s2n_connection__in + 8)),4;
                 word_add conn (word s2n_connection__buffer_in),8;
                 word_add conn (word (s2n_connection__buffer_in + 8)),4]))))`;;

let S2N_AGREE_IWF_BUFS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_agree (s2n_ikh_fpl_iwf_bufs conn) s s'
     ==> (s2n_iwf_bufs conn live h s' <=> s2n_iwf_bufs conn live h s)`,
  S2N_AGREE_LEAF_TAC [s2n_ikh_fpl_iwf_bufs; s2n_fp_stuffer]
   [s2n_iwf_bufs; s2n_int_stuffer; ALL] []);;

let s2n_ikh_fpl_iwf_misc = new_definition
 `s2n_ikh_fpl_iwf_misc (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__secure),8;
     word_add conn (word s2n_connection__initial),8;
     word_add conn (word s2n_connection__early_data_state),4;
     word_add conn (word s2n_connection__wire_bytes_in),8;
     word_add conn (word s2n_connection__server),8;
     word_add conn (word s2n_connection__client),8;
     word_add conn
       (word s2n_connection__actual_protocol_version_established),1]`;;

let S2N_AGREE_IWF_MISC = prove
 (`!(conn:int64) g (s:armstate) (s':armstate).
     s2n_agree (s2n_ikh_fpl_iwf_misc conn) s s'
     ==> (s2n_iwf_misc conn g s' <=> s2n_iwf_misc conn g s)`,
  S2N_AGREE_LEAF_TAC [s2n_ikh_fpl_iwf_misc] [s2n_iwf_misc] []);;

let s2n_ikh_fpl_iwf_outi = new_definition
 `s2n_ikh_fpl_iwf_outi (conn:int64) (s:armstate) : (int64#num)list =
    let ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    [word_add conn (word s2n_connection__out),8;
     word_add conn (word s2n_connection__initial),8;
     word_add conn (word s2n_connection__server),8;
     word_add conn (word s2n_connection__client),8;
     word_add ini (word s2n_crypto_parameters__cipher_suite),8;
     word_add ini (word s2n_crypto_parameters__server_sequence_number),8]`;;

let S2N_AGREE_IWF_OUTI = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_ikh_fpl_iwf_outi conn s) s s'
     ==> (s2n_iwf_outi pc conn s' <=> s2n_iwf_outi pc conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_ikh_fpl_iwf_outi] [s2n_iwf_outi] []);;

(* ========================================================================= *)
(* A region whose contents are kept can be dropped from the window           *)
(*                                                                           *)
(* A state that agrees with s outside the window and has the same flags word *)
(* agrees outside the window without the flags word.                         *)
(* ========================================================================= *)

let S2N_IKH_BYTE_IN = prove
 (`!(a:int64) (c:int64) n.
     ~(nonoverlapping (a,1) (c,n))
     ==> ?j. j < n /\ a = word_add c (word j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nonoverlapping; NONOVERLAPPING_MODULO_WORDWISE; DIMINDEX_64] THEN
  REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_IMAGE;
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int64`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
                     (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `i = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `j:num` THEN ASM_MESON_TAC[WORD_ADD_0]);;

let S2N_IKH_RD32_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     read (memory :> bytes32 conn) s' = read (memory :> bytes32 conn) s
     ==> read (memory :> bytes(conn,4)) s' = read (memory :> bytes(conn,4)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_RD32] THEN
  SUBGOAL_THEN `!st:armstate. read (memory :> bytes(conn,4)) st < 2 EXP 32`
    ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    MP_TAC(ISPECL [`conn:int64`; `4`; `read memory (st:armstate)`]
                  READ_BYTES_BOUND) THEN
    REWRITE_TAC[ARITH_RULE `8 * 4 = 32`];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_IKH_AGREE_DROP = prove
 (`!(conn:int64) X Y (s:armstate) (s':armstate).
     s2n_negw_agree (APPEND X (CONS (conn,4) Y)) s s' /\
     read (memory :> bytes32 conn) s' = read (memory :> bytes32 conn) s
     ==> s2n_negw_agree (APPEND X Y) s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_negw_agree] THEN STRIP_TAC THEN
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  ASM_CASES_TAC `nonoverlapping (a:int64,1) (conn:int64,4)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `a:int64`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `ALL (nonoverlapping (a:int64,1)) (APPEND X Y)` THEN
      REWRITE_TAC[ALL_APPEND; ALL] THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL [`a:int64`; `conn:int64`; `4`] S2N_IKH_BYTE_IN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                 S2N_IKH_RD32_EQ) THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* Facts of the environment about the region of the callbacks, and of the    *)
(* blob of handshake.io                                                      *)
(* ========================================================================= *)

(* the facts of (io,iol) against the known regions of the zone *)
let S2N_IKH_ENV_FACTS2_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let concl_ =
    `ALL (\x. nonoverlapping x (io:int64,iol:num))
       [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
        ka:int64,kl:num]` in
  list_mk_forall(vs, mk_imp(env,concl_));;

let S2N_IKH_ENV_FACTS2 = prove(S2N_IKH_ENV_FACTS2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_env_facts_tac THEN
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

(* a member of the known regions is apart from the live blocks *)
let S2N_IKH_MEM_ALL_APART = prove
 (`!(k0:int64#num) (K:(int64#num)list) (lv:(int64#num)list).
     MEM k0 K /\ ALL (\b. ALL (\x. nonoverlapping x b) K) lv
     ==> ALL (nonoverlapping k0) lv`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `ALL (\x. nonoverlapping x (h:int64#num))
                   (K:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the facts that the classification of the blob of handshake.io needs, *)
(* from s2n_int_hio (the list of blocks is the live blocks)              *)
let S2N_IKH_HIO_FACTS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_hio conn live h ms s
     ==> (read (memory :> bytes64 (word_add conn (word 1872))) s = word 0
          ==> read (memory :> bytes32 (word_add conn (word 1880))) s =
              word 0) /\
         s2n_ikh_blk_ok conn
           (FILTER (\b. ~(MEM b ([]:(int64#num)list))) (live h))
           (read (memory :> bytes64 (word_add conn (word 1872))) s)
           (val(read (memory :> bytes32 (word_add conn (word 1880))) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[s2n_ikh_blk_ok; MEM_FILTER; MEM; PAIR_EQ];
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0]) THEN
    ASM_REWRITE_TAC[s2n_ikh_blk_ok]]);;

(* the facts of the stuffer among the assumptions, with the offsets folded *)
let S2N_IKH_STUFFER_FACTS_TAC : tactic =
  FIRST_ASSUM(fun th ->
    if ikh_head_is "s2n_int_stuffer" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE [s2n_int_stuffer; LET_DEF; LET_END_DEF;
                             S2N_WORD_ADD_NEST] th)))
    else NO_TAC);;

let ikh_templates_iwf : (string * term * tactic) list = [
 "IWF_BUFS",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_ikh_fpl_iwf_bufs conn)`,
  S2N_IKH_FIELDS_TAC [s2n_ikh_fpl_iwf_bufs; s2n_fp_stuffer];

 "IWF_MISC",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_ikh_fpl_iwf_misc conn)`,
  S2N_IKH_FIELDS_TAC [s2n_ikh_fpl_iwf_misc];

 "IO_RO",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_io_ro conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_io_ro];

 "IWF_OUTI",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_ikh_fpl_iwf_outi conn s)`,
  DISCH_THEN S2N_IKH_PKG_ASM_TAC THEN
  S2N_IKH_LIST_TAC [s2n_ikh_fpl_iwf_outi];

 "HS_IN",
  `s2n_int_stuffer (word_add (conn:int64) (word 1872))
     (live:H->(int64#num)list) (h:H) (s:armstate) /\
   (read (memory :> bytes64 (word_add conn (word 1872))) s = word 0
    ==> read (memory :> bytes32 (word_add conn (word 1880))) s = word 0) /\
   s2n_ikh_blk_ok conn (L:(int64#num)list)
     (read (memory :> bytes64 (word_add conn (word 1872))) s)
     (val(read (memory :> bytes32 (word_add conn (word 1880))) s))
   ==> s2n_ikh_zc conn (CP:(num#num)list) (K:(int64#num)list) L
         (s2n_fpl_hs_in conn s)`,
  STRIP_TAC THEN S2N_IKH_STUFFER_FACTS_TAC THEN
  REWRITE_TAC[s2n_fpl_hs_in; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_IKH_ATOM2_TAC; S2N_IKH_RANGE_ATOM_TAC];

 "IO_SENDING",
  `s2n_int_stuffer (word_add (conn:int64) (word 1872))
     (live:H->(int64#num)list) (h:H) (s:armstate) /\
   (read (memory :> bytes64 (word_add conn (word 1872))) s = word 0
    ==> read (memory :> bytes32 (word_add conn (word 1880))) s = word 0) /\
   s2n_ikh_blk_ok conn (L:(int64#num)list)
     (read (memory :> bytes64 (word_add conn (word 1872))) s)
     (val(read (memory :> bytes32 (word_add conn (word 1880))) s)) /\
   s2n_srv_io_sending conn (m:byte list) s
   ==> s2n_ikh_zc conn (CP:(num#num)list) (K:(int64#num)list) L
         (s2n_fpl_io_sending conn m s)`,
  STRIP_TAC THEN S2N_IKH_STUFFER_FACTS_TAC THEN
  FIRST_ASSUM(fun th ->
    if ikh_head_is "s2n_srv_io_sending" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE [s2n_srv_io_sending; LET_DEF; LET_END_DEF;
                             S2N_WORD_ADD_NEST] th)))
    else NO_TAC) THEN
  REWRITE_TAC[s2n_fpl_io_sending; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THENL
   [S2N_IKH_ATOM2_TAC; S2N_IKH_ATOM2_TAC; S2N_IKH_ATOM2_TAC;
    FIRST_ASSUM(fun th ->
      if (try rand(concl th) = `LENGTH (m:byte list)` with Failure _ -> false)
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_IKH_ZC_RANGE0 THEN
    EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1880))) s)`
      THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1904)))
                        (s:armstate))` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[S2N_RD32_LT];
      REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                   FIRST_ASSUM ACCEPT_TAC)]]]];;

(* ========================================================================= *)
(* The transfer lemmas of the parts of the flush window                      *)
(* ========================================================================= *)

let ikh_parts_iwf : (string * thm * string) list = [
  "s2n_iwf_bufs", S2N_AGREE_IWF_BUFS, "IWF_BUFS";
  "s2n_iwf_misc", S2N_AGREE_IWF_MISC, "IWF_MISC";
  "s2n_iwf_outi", S2N_AGREE_IWF_OUTI, "IWF_OUTI";
  "s2n_srv_io_ro", S2N_AGREE_IO_RO, "IO_RO";
  "s2n_srv_in_rel", S2N_AGREE_IN_REL, "PENDING_IN";
  "s2n_srv_hs_in", S2N_AGREE_HS_IN, "HS_IN";
  "s2n_srv_io_sending", S2N_AGREE_IO_SENDING, "IO_SENDING"];;

(* the two parts that are not found by their head: the equation of the    *)
(* pending input, and the byte of the change_cipher_spec record           *)
let ikh_extra_iwf : (string * thm * string) list = [
  "pending_in_eq", S2N_AGREE_PENDING_IN_EQ, "PENDING_IN";
  "io_ccs", S2N_AGREE_IO_CCS, "IO_SENDING"];;

let ikh_build_table_x (cp:term) (k:term) (sel:term)
    : (string * thm) list * (string * thm) list * string list =
  let (ok,bad) = ikh_prove_all cp k sel
                   (ikh_templates_all @ ikh_templates_iwf) in
  let build l = List.concat (map (fun (n,a,t) ->
      try [n, s2n_ikh_xf_build a (assoc t ok)] with Failure _ -> []) l) in
  let tbl = build (ikh_parts @ ikh_parts_iwf) in
  let extra = build ikh_extra_iwf in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) (tbl @ extra) then [] else [n ^ " (" ^ t ^ ")"])
      (ikh_parts @ ikh_parts_iwf @ ikh_extra_iwf)) in
  (tbl, extra, uncovered);;

(* ========================================================================= *)
(* The state of handshake.io and the byte of the change_cipher_spec record:  *)
(* by cases on the message in flight                                         *)
(* ========================================================================= *)

let S2N_IKH_IO_STATE_TAC tbl : tactic =
  REWRITE_TAC[s2n_srv_io_state] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `s2n_srv_hs_in (conn:int64) (tls_g_hb g) (s:armstate)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_io_state" th
        then ACCEPT_TAC(MP (CONJUNCT1(REWRITE_RULE[s2n_srv_io_state] th))
                           (ASSUME `tls_g_fl g = []`))
        else NO_TAC);
      ALL_TAC] THEN
    S2N_XFER_TAC (assoc "s2n_srv_hs_in" tbl);
    X_GEN_TAC `m:byte list` THEN DISCH_TAC THEN
    SUBGOAL_THEN `s2n_srv_io_sending (conn:int64) (m:byte list) (s:armstate)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_io_state" th
        then ACCEPT_TAC(MP (SPEC `m:byte list`
                              (CONJUNCT2(REWRITE_RULE[s2n_srv_io_state] th)))
                           (ASSUME `tls_g_fl g = [EvMsg F m]`))
        else NO_TAC);
      ALL_TAC] THEN
    S2N_XFER_TAC (assoc "s2n_srv_io_sending" tbl)];;

let S2N_IKH_IO_CCS_TAC extra : tactic =
  DISCH_TAC THEN
  SUBGOAL_THEN `s2n_srv_io_ccs (conn:int64) (s:armstate)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if aconv (concl th) `tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs
          (conn:int64) (s:armstate)`
      then ACCEPT_TAC(MP th (ASSUME `tls_g_fl g = [EvCcs F]`))
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_srv_io_sending (conn:int64) [word 1:byte] (s:armstate)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if aconv (concl th) `s2n_srv_io_ccs (conn:int64) (s:armstate)`
      then ACCEPT_TAC(REWRITE_RULE[s2n_srv_io_ccs] th) else NO_TAC);
    ALL_TAC] THEN
  S2N_XFER_TAC (assoc "io_ccs" extra);;

(* the lemma of a goal at the new state: the equation of the pending input, *)
(* the implication of the byte of the record, the state of handshake.io, or  *)
(* a part found by its head                                                 *)
let S2N_IKH_FLUSH_FINAL_TAC (tbl:(string * thm) list)
    (extra:(string * thm) list) : tactic =
  fun (asl,w) ->
    (if is_imp w then S2N_IKH_IO_CCS_TAC extra
     else if is_eq w then S2N_XFER_TAC (assoc "pending_in_eq" extra)
     else if ikh_head_is "s2n_srv_io_state" w then S2N_IKH_IO_STATE_TAC tbl
     else S2N_IKH_XFER_TAC tbl) (asl,w);;
