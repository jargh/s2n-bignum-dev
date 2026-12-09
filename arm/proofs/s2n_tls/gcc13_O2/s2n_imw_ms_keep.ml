(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE MESSAGE SEND OF THE WRITE ITERATION OF s2n_negotiate_impl: the keep   *)
(* part of the invariant of the drivers after the call (s2n_ims_keep of      *)
(* s2n_imw_ms_spec.ml), for the lift S2N_IMW_MESSAGE_SEND of                 *)
(* s2n_negotiate_impl_write_spec.ml. The lemmas say that the fields of the   *)
(* connection and the blocks that the callee writes, as the postcondition of *)
(* the callee describes them, make the conjuncts of s2n_ims_keep hold for    *)
(* the new ghost state: after the change_cipher_spec record                  *)
(* (S2N_IMS_KEEP_CCS), after a message with the null cipher written whole    *)
(* (S2N_IMS_KEEP_MSG) or in part because the flush failed                    *)
(* (S2N_IMS_KEEP_MSG2), after a protected message (S2N_IMS_KEEP_MSGB,        *)
(* S2N_IMS_KEEP_MSGB2), and when the buffer of out is a new block of the     *)
(* allocator (S2N_IMS_KEEP_K4, S2N_IMS_KEEP_K4B). Each is proved one         *)
(* conjunct at a time.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_lib.ml";;

(* ---- the keep part of the invariant after the change_cipher_spec record *)
let ims_keep_stmt = `!pc P conn io iol inpf outpf ka kl (blkv:num->int64->num
  option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (live:H->(int64#num)list) (h:H) g ro' S' (s:armstate) (s':armstate)
    (H':num) (sec:int64) (ini:int64) (iodata:int64).
   s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h g s /\
   tls_g_fl g = [EvCcs F] /\
   read (memory :> bytes32 (word_add conn (word 1896))) s = word 0 /\
   ~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0) /\
   S' = APPEND (tls_g_S g) (tls_plain (word 20) [word 1]) /\
   ro' = APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F] /\
   tls_g_out P (s2n_ims_with g ro' S') = [] /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s)) (tls_plain (word 20) [word
     1]) /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' = word H' /\
   H' <= val(read (memory :> bytes32 (word_add conn (word 1760))) s) /\
   read (memory :> bytes32 (word_add conn (word 1896))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes8 (word_add conn (word 1908))) s' =
   word_or (read (memory :> bytes8 (word_add conn (word 1908))) s) (word 4) /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s) (word 6)
     /\
   aeadv (read (memory :> bytes(ka,kl)) s') =
   aeadv (read (memory :> bytes(ka,kl)) s) /\
   blkv (read (memory :> bytes(ka,kl)) s') =
   blkv (read (memory :> bytes(ka,kl)) s) /\
   cipv (read (memory :> bytes(ka,kl)) s') =
   cipv (read (memory :> bytes(ka,kl)) s) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' =
   read (memory :> bytes64 (word_add conn (word 1752))) s /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' =
   read (memory :> bytes32 (word_add conn (word 1760))) s /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' =
   read (memory :> bytes32 (word_add conn (word 1764))) s /\
   read (memory :> bytes8 (word_add conn (word 1768))) s' =
   read (memory :> bytes8 (word_add conn (word 1768))) s /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' =
   read (memory :> bytes8 (word_add conn (word 1788))) s /\
   read (memory :> bytes64 (word_add conn (word 1872))) s' =
   read (memory :> bytes64 (word_add conn (word 1872))) s /\
   read (memory :> bytes32 (word_add conn (word 1880))) s' =
   read (memory :> bytes32 (word_add conn (word 1880))) s /\
   read (memory :> bytes32 (word_add conn (word 1884))) s' =
   read (memory :> bytes32 (word_add conn (word 1884))) s /\
   read (memory :> bytes8 (word_add conn (word 1888))) s' =
   read (memory :> bytes8 (word_add conn (word 1888))) s /\
   read (memory :> bytes32 (word_add conn (word 1900))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes32 (word_add conn (word 1904))) s' =
   read (memory :> bytes32 (word_add conn (word 1904))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s /\
   read (memory :> bytes64 (word_add conn (word 584))) s' =
   read (memory :> bytes64 (word_add conn (word 584))) s /\
   read (memory :> bytes64 (word_add conn (word 576))) s' =
   read (memory :> bytes64 (word_add conn (word 576))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s' =
   read (memory :> bytes64 (word_add conn (word 168))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s' =
   read (memory :> bytes64 (word_add conn (word 176))) s /\
   read (memory :> bytes64 (word_add conn (word 1608))) s' =
   read (memory :> bytes64 (word_add conn (word 1608))) s /\
   read (memory :> bytes64 (word_add conn (word 1912))) s' =
   read (memory :> bytes64 (word_add conn (word 1912))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
   read (memory :> bytes(sec,952)) s' = read (memory :> bytes(sec,952)) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
   (!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off = 32
          ==> read (memory :> bytes64 (word_add ini (word off))) s' =
              read (memory :> bytes64 (word_add ini (word off))) s) /\
   read (memory :> bytes64 (word_add conn (word 1872))) s = iodata /\
   read (memory :> bytelist(iodata,1)) s' =
   read (memory :> bytelist(iodata,1)) s
   ==> s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h
         (s2n_ims_with g ro' S') s'`;;

let ims_keep_split_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    MP_TAC(REWRITE_RULE[s2n_ims_keep] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    ALL_TAC else NO_TAC) THEN
  REWRITE_TAC[s2n_ims_keep] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC;;

let ims_cont_off x j k n =
  MP (SPECL [x; mk_small_numeral j; mk_small_numeral k; mk_small_numeral n]
    S2N_HSL_CONTAINED_OFF)
     (EQT_ELIM (NUM_REDUCE_CONV (mk_conj(mk_binop `(<=):num->num->bool`
       (mk_binop `(+):num->num->num` (mk_small_numeral j) (mk_small_numeral k))
       (mk_small_numeral n), mk_binop `(<):num->num->bool` (mk_small_numeral n)
       `2 EXP 64`))));;

let ims_norm_tac = REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

let ims_old_conj nm (asl,w) =
  find (fun th -> ims_has nm th && rand(concl th) = `s:armstate`) (map snd
    asl);;

let ims_old_stuffer (off:int) (asl,w) =
  let tm = subst [mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                          mk_comb(`word:num->int64`, mk_small_numeral
                            off)),`st:int64`]
    `s2n_int_stuffer (st:int64) (live:H->(int64#num)list) (h:H) (s:armstate)`
      in
  find (fun th -> concl th = tm) (map snd asl);;

(* a goal a ==> c, from an assumption a ==> d with d rewriting to c *)
let ims_imp_tac : tactic = fun (asl,w) ->
  let a = lhand w in
  (DISCH_TAC THEN
   FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) = a then
      MP_TAC(MP th (ASSUME a)) else NO_TAC) THEN
   ASM_REWRITE_TAC[]) (asl,w);;

let ims_unf_stuffer off =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  W(fun (asl,w) ->
    let old = ims_old_stuffer off (asl,w) in
    let old' = ims_norm (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF]
      old) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS old'));;

let ims_mp_old nm defs =
  W(fun (asl,w) ->
    let old = ims_old_conj nm (asl,w) in
    let old' = ims_norm (REWRITE_RULE (defs @ [LET_DEF; LET_END_DEF]) old) in
    MP_TAC old');;

let ims_bytes64_keep (x:term) (ph:thm) (off:int) : thm =
  (* ph: read (bytes(sec,952)) s' = read (bytes(sec,952)) s ; x the base *)
  let c = ims_cont_off x off 8 952 in
  let b8 = MATCH_MP S2N_IMS_CONTAINED_READ (CONJ c ph) in
  REWRITE_RULE[GSYM S2N_HSL_READ_BYTES64] (AP_TERM `word:num->int64` b8);;

let ims_k3_tac =
  W(fun (asl,w) ->
    let ph = ims_find `read (memory :> bytes(sec:int64,952)) s' = read (memory
      :> bytes(sec,952)) s` (asl,w) in
    let mk off n =
      MATCH_MP S2N_IMS_BYTELIST_KEEP
        (MATCH_MP S2N_IMS_CONTAINED_READ (CONJ (ims_cont_off `sec:int64` off n
          952) ph)) in
    MAP_EVERY (fun (off,n) -> ASSUME_TAC (mk off n))
      [(920,12);(944,8);(904,12);(936,8)]) THEN
  REWRITE_TAC[s2n_rel_rec; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_rel_rec" th && rand(concl th) =
    `s:armstate` then
     MP_TAC(REWRITE_RULE[s2n_rel_rec; LET_DEF; LET_END_DEF] th) else NO_TAC)
       THEN
  ASM_REWRITE_TAC[S2N_IMS_FILTER_CCS];;

let ims_k4_tac =
  ims_unf_stuffer 1752 THEN
  SUBGOAL_THEN `val(word H':int32) = H'` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `read (memory :> bytes32 (word_add conn (word 1760)))
      (s:armstate)` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `H' <= val(read (memory :> bytes32 (word_add conn (word 1760)))
      (s:armstate))` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_0; LE_REFL; LE_0] THEN ims_imp_tac;;

let ims_k5_tac =
  ims_unf_stuffer 1872 THEN
  ASM_REWRITE_TAC[LE_REFL; S2N_IMS_BIT0_OR4] THEN TRY ims_imp_tac;;

let ims_k6_tac =
  REWRITE_TAC[s2n_ims_wbo; S2N_IMS_WITH_FIELDS] THEN
  SUBGOAL_THEN `LENGTH(APPEND (tls_g_S g) (tls_plain (word 20) [word 1:byte]))
    = LENGTH(tls_g_S g) + 6` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; S2N_IMS_PLAIN_LENGTH]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_ims_wbo" th && rand(concl th) =
    `s:armstate` then MP_TAC(REWRITE_RULE[s2n_ims_wbo] th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_IMS_VAL_ADD2 THEN FIRST_ASSUM ACCEPT_TAC;;

let ims_k7_tac =
  REWRITE_TAC[s2n_ims_outk; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_mp_old "s2n_ims_outk" [s2n_ims_outk] THEN
  ASM_REWRITE_TAC[];;

let ims_k9_tac =
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
    ims_norm_tac THEN
  ims_mp_old "s2n_int_hio" [s2n_int_hio] THEN
  ASM_REWRITE_TAC[S2N_IMS_BIT0_OR4; S2N_IMS_BIT1_OR4];;

let ims_k10_tac =
  W(fun (asl,w) ->
    let ph = ims_find `read (memory :> bytes(sec:int64,952)) s' = read (memory
      :> bytes(sec,952)) s` (asl,w) in
    MAP_EVERY (fun off -> ASSUME_TAC (ims_bytes64_keep `sec:int64` ph off))
      [8;16;24;32]) THEN
  W(fun (asl,w) ->
    let fam = find (fun th -> is_forall(concl th) &&
                    can (find_term (fun t -> t = `ini:int64`)) (concl th)) (map
                      snd asl) in
    MAP_EVERY (fun off ->
      let sp = SPEC (mk_small_numeral off) fam in
      ASSUME_TAC (MP sp (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl sp))))))
        [0;8;16;24;32]) THEN
  REWRITE_TAC[s2n_int_aead; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
    ims_norm_tac THEN
  ims_mp_old "s2n_int_aead" [s2n_int_aead] THEN
  ASM_REWRITE_TAC[];;

let ims_k11_tac =
  REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_mp_old "s2n_srv_heap" [s2n_srv_heap] THEN
  ASM_REWRITE_TAC[];;

let ims_k12_tac =
  REWRITE_TAC[s2n_srv_io_state; S2N_IMS_WITH_FIELDS] THEN
  ASM_REWRITE_TAC[S2N_IMS_EV_NE; CONS_11; distinctness "tls_ev";
    NOT_CONS_NIL];;

let ims_k13_tac =
  REWRITE_TAC[S2N_IMS_WITH_FIELDS] THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_srv_io_ccs; s2n_srv_io_sending; LET_DEF; LET_END_DEF] THEN
  ims_norm_tac THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) && has_const_named
    "s2n_srv_io_ccs" (concl th) then
     MP_TAC(REWRITE_RULE[s2n_srv_io_ccs; s2n_srv_io_sending; LET_DEF;
       LET_END_DEF] (MP th (ASSUME `tls_g_fl g = [EvCcs F]`))) else NO_TAC)
       THEN
  ims_norm_tac THEN REWRITE_TAC[LENGTH; ARITH_RULE `SUC 0 = 1`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];;

let ims_k8_tac =
  W(fun (asl,w) ->
    let fam = find (fun th -> is_forall(concl th) &&
                    can (find_term (fun t -> t = `ini:int64`)) (concl th))
                   (map snd asl) in
    let sp = SPEC `0` fam in
    ASSUME_TAC (MP sp (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl sp)))))) THEN
  REWRITE_TAC[s2n_ims_outi; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_mp_old "s2n_ims_outi" [s2n_ims_outi] THEN
  ASM_REWRITE_TAC[];;

let ims_k2_tac = ASM_REWRITE_TAC[s2n_srv_out; LET_DEF; LET_END_DEF; VAL_WORD_0;
  SUB_REFL; LE_REFL; S2N_IMS_BYTELIST_0];;

let ims_k01_tac = ASM_REWRITE_TAC[S2N_IMS_WITH_FIELDS];;

let ims_k14_tac =
  REWRITE_TAC[s2n_srv_io_ro; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
  ims_norm_tac THEN
  SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1900)))
    (s:armstate)) = 1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_imp(concl th) && has_const_named
     "s2n_srv_io_ccs" (concl th) then
       MP_TAC(REWRITE_RULE[s2n_srv_io_ccs; s2n_srv_io_sending; LET_DEF;
         LET_END_DEF] (MP th (ASSUME `tls_g_fl g = [EvCcs F]`))) else NO_TAC)
         THEN
    ims_norm_tac THEN REWRITE_TAC[LENGTH; ARITH_RULE `SUC 0 = 1`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1896)))
    (s':armstate)) = 1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_srv_io_ro" (concl th) then
      MP_TAC(REWRITE_RULE[s2n_srv_io_ro; LET_DEF; LET_END_DEF] th) else NO_TAC)
        THEN
  ASM_REWRITE_TAC[VAL_WORD_0; EQ_REFL; COND_CLAUSES; ARITH_RULE `~(1 = 0)`;
    S2N_IMS_EV_NE; CONS_11; distinctness "tls_ev"; NOT_CONS_NIL] THEN
  MATCH_ACCEPT_TAC S2N_IMS_CCS_TIE;;

let S2N_IMS_KEEP_CCS = prove(ims_keep_stmt,
  ims_keep_split_tac THENL
   [ims_k01_tac; ims_k01_tac; ims_k2_tac; ims_k3_tac; ims_k4_tac; ims_k5_tac;
     ims_k6_tac; ims_k7_tac; ims_k8_tac;
    ims_k9_tac; ims_k10_tac; ims_k11_tac; ims_k12_tac; ims_k13_tac;
      ims_k14_tac]);;

let S2N_IMS_FILTER_RECS = prove
 (`!ro t (chs:(byte list)list).
     LENGTH (FILTER tls_rec_prot (APPEND ro (s2n_ims_recs t F chs))) =
     LENGTH (FILTER tls_rec_prot ro)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FILTER_APPEND; LENGTH_APPEND] THEN
  SUBGOAL_THEN `FILTER tls_rec_prot (s2n_ims_recs t F chs) = []` SUBST1_TAC
    THENL
   [REWRITE_TAC[s2n_ims_recs] THEN
    SPEC_TAC(`chs:(byte list)list`,`chs:(byte list)list`) THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; FILTER; tls_rec_prot];
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH; ADD_CLAUSES]);;

let ims_keepm_stmt = `!pc P conn io iol inpf outpf ka kl (blkv:num->int64->num
  option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (live:H->(int64#num)list) (h:H) g ro' S' (s:armstate) (s':armstate)
    (H':num) (sec:int64) (ini:int64) (iodata:int64) (m:byte list)
    (W:byte list) (chs:(byte list)list).
   s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h g s /\
   tls_g_fl g = [EvMsg F m] /\
   tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
     (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs)) /\
   ~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0) /\
   S' = APPEND (tls_g_S g) W /\
   ro' = APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs) /\
   tls_g_out P (s2n_ims_with g ro' S') = [] /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s)) W /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' = word H' /\
   H' <= val(read (memory :> bytes32 (word_add conn (word 1760))) s) /\
   read (memory :> bytes32 (word_add conn (word 1896))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes8 (word_add conn (word 1908))) s' =
   word_or (read (memory :> bytes8 (word_add conn (word 1908))) s) (word 4) /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s) (word
     (LENGTH W)) /\
   aeadv (read (memory :> bytes(ka,kl)) s') =
   aeadv (read (memory :> bytes(ka,kl)) s) /\
   blkv (read (memory :> bytes(ka,kl)) s') =
   blkv (read (memory :> bytes(ka,kl)) s) /\
   cipv (read (memory :> bytes(ka,kl)) s') =
   cipv (read (memory :> bytes(ka,kl)) s) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' =
   read (memory :> bytes64 (word_add conn (word 1752))) s /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' =
   read (memory :> bytes32 (word_add conn (word 1760))) s /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' =
   read (memory :> bytes32 (word_add conn (word 1764))) s /\
   read (memory :> bytes8 (word_add conn (word 1768))) s' =
   read (memory :> bytes8 (word_add conn (word 1768))) s /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' =
   read (memory :> bytes8 (word_add conn (word 1788))) s /\
   read (memory :> bytes64 (word_add conn (word 1872))) s' =
   read (memory :> bytes64 (word_add conn (word 1872))) s /\
   read (memory :> bytes32 (word_add conn (word 1880))) s' =
   read (memory :> bytes32 (word_add conn (word 1880))) s /\
   read (memory :> bytes32 (word_add conn (word 1884))) s' =
   read (memory :> bytes32 (word_add conn (word 1884))) s /\
   read (memory :> bytes8 (word_add conn (word 1888))) s' =
   read (memory :> bytes8 (word_add conn (word 1888))) s /\
   read (memory :> bytes32 (word_add conn (word 1900))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes32 (word_add conn (word 1904))) s' =
   read (memory :> bytes32 (word_add conn (word 1904))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s /\
   read (memory :> bytes64 (word_add conn (word 584))) s' =
   read (memory :> bytes64 (word_add conn (word 584))) s /\
   read (memory :> bytes64 (word_add conn (word 576))) s' =
   read (memory :> bytes64 (word_add conn (word 576))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s' =
   read (memory :> bytes64 (word_add conn (word 168))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s' =
   read (memory :> bytes64 (word_add conn (word 176))) s /\
   read (memory :> bytes64 (word_add conn (word 1608))) s' =
   read (memory :> bytes64 (word_add conn (word 1608))) s /\
   read (memory :> bytes64 (word_add conn (word 1912))) s' =
   read (memory :> bytes64 (word_add conn (word 1912))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
   read (memory :> bytes(sec,952)) s' = read (memory :> bytes(sec,952)) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
   (!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off = 32
          ==> read (memory :> bytes64 (word_add ini (word off))) s' =
              read (memory :> bytes64 (word_add ini (word off))) s) /\
   read (memory :> bytes64 (word_add conn (word 1872))) s = iodata /\
   read (memory :> bytelist(iodata,LENGTH m)) s' =
   read (memory :> bytelist(iodata,LENGTH m)) s
   ==> s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h
         (s2n_ims_with g ro' S') s'`;;

let ims_keep_split_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    MP_TAC(REWRITE_RULE[s2n_ims_keep] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    ALL_TAC else NO_TAC) THEN
  REWRITE_TAC[s2n_ims_keep] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC;;

let ims_cont_off x j k n =
  MP (SPECL [x; mk_small_numeral j; mk_small_numeral k; mk_small_numeral n]
    S2N_HSL_CONTAINED_OFF)
     (EQT_ELIM (NUM_REDUCE_CONV (mk_conj(mk_binop `(<=):num->num->bool`
       (mk_binop `(+):num->num->num` (mk_small_numeral j) (mk_small_numeral k))
       (mk_small_numeral n), mk_binop `(<):num->num->bool` (mk_small_numeral n)
       `2 EXP 64`))));;

let ims_norm_tac = REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

let ims_old_conj nm (asl,w) =
  find (fun th -> ims_has nm th && rand(concl th) = `s:armstate`) (map snd
    asl);;

let ims_old_stuffer (off:int) (asl,w) =
  let tm = subst [mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                          mk_comb(`word:num->int64`, mk_small_numeral
                            off)),`st:int64`]
    `s2n_int_stuffer (st:int64) (live:H->(int64#num)list) (h:H) (s:armstate)`
      in
  find (fun th -> concl th = tm) (map snd asl);;

(* a goal a ==> c, from an assumption a ==> d with d rewriting to c *)
let ims_imp_tac : tactic = fun (asl,w) ->
  let a = lhand w in
  (DISCH_TAC THEN
   FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) = a then
      MP_TAC(MP th (ASSUME a)) else NO_TAC) THEN
   ASM_REWRITE_TAC[]) (asl,w);;

let ims_unf_stuffer off =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  W(fun (asl,w) ->
    let old = ims_old_stuffer off (asl,w) in
    let old' = ims_norm (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF]
      old) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS old'));;

let ims_mp_old nm defs =
  W(fun (asl,w) ->
    let old = ims_old_conj nm (asl,w) in
    let old' = ims_norm (REWRITE_RULE (defs @ [LET_DEF; LET_END_DEF]) old) in
    MP_TAC old');;

let ims_bytes64_keep (x:term) (ph:thm) (off:int) : thm =
  (* ph: read (bytes(sec,952)) s' = read (bytes(sec,952)) s ; x the base *)
  let c = ims_cont_off x off 8 952 in
  let b8 = MATCH_MP S2N_IMS_CONTAINED_READ (CONJ c ph) in
  REWRITE_RULE[GSYM S2N_HSL_READ_BYTES64] (AP_TERM `word:num->int64` b8);;

let ims_k3_tac =
  W(fun (asl,w) ->
    let ph = ims_find `read (memory :> bytes(sec:int64,952)) s' = read (memory
      :> bytes(sec,952)) s` (asl,w) in
    let mk off n =
      MATCH_MP S2N_IMS_BYTELIST_KEEP
        (MATCH_MP S2N_IMS_CONTAINED_READ (CONJ (ims_cont_off `sec:int64` off n
          952) ph)) in
    MAP_EVERY (fun (off,n) -> ASSUME_TAC (mk off n))
      [(920,12);(944,8);(904,12);(936,8)]) THEN
  REWRITE_TAC[s2n_rel_rec; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_rel_rec" th && rand(concl th) =
    `s:armstate` then
     MP_TAC(REWRITE_RULE[s2n_rel_rec; LET_DEF; LET_END_DEF] th) else NO_TAC)
       THEN
  ASM_REWRITE_TAC[S2N_IMS_FILTER_RECS];;

let ims_k4_tac =
  ims_unf_stuffer 1752 THEN
  SUBGOAL_THEN `val(word H':int32) = H'` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `read (memory :> bytes32 (word_add conn (word 1760)))
      (s:armstate)` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `H' <= val(read (memory :> bytes32 (word_add conn (word 1760)))
      (s:armstate))` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_0; LE_REFL; LE_0] THEN ims_imp_tac;;

let ims_k5_tac =
  ims_unf_stuffer 1872 THEN
  ASM_REWRITE_TAC[LE_REFL; S2N_IMS_BIT0_OR4] THEN TRY ims_imp_tac;;

let ims_k6_tac =
  REWRITE_TAC[s2n_ims_wbo; S2N_IMS_WITH_FIELDS] THEN
  SUBGOAL_THEN `LENGTH(APPEND (tls_g_S g) (W:byte list)) = LENGTH(tls_g_S g) +
    LENGTH W` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_ims_wbo" th && rand(concl th) =
    `s:armstate` then MP_TAC(REWRITE_RULE[s2n_ims_wbo] th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_IMS_VAL_ADD2 THEN FIRST_ASSUM ACCEPT_TAC;;

let ims_k7_tac =
  REWRITE_TAC[s2n_ims_outk; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_mp_old "s2n_ims_outk" [s2n_ims_outk] THEN
  ASM_REWRITE_TAC[];;

let ims_k9_tac =
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
    ims_norm_tac THEN
  ims_mp_old "s2n_int_hio" [s2n_int_hio] THEN
  ASM_REWRITE_TAC[S2N_IMS_BIT0_OR4; S2N_IMS_BIT1_OR4];;

let ims_k10_tac =
  W(fun (asl,w) ->
    let ph = ims_find `read (memory :> bytes(sec:int64,952)) s' = read (memory
      :> bytes(sec,952)) s` (asl,w) in
    MAP_EVERY (fun off -> ASSUME_TAC (ims_bytes64_keep `sec:int64` ph off))
      [8;16;24;32]) THEN
  W(fun (asl,w) ->
    let fam = find (fun th -> is_forall(concl th) &&
                    can (find_term (fun t -> t = `ini:int64`)) (concl th)) (map
                      snd asl) in
    MAP_EVERY (fun off ->
      let sp = SPEC (mk_small_numeral off) fam in
      ASSUME_TAC (MP sp (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl sp))))))
        [0;8;16;24;32]) THEN
  REWRITE_TAC[s2n_int_aead; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
    ims_norm_tac THEN
  ims_mp_old "s2n_int_aead" [s2n_int_aead] THEN
  ASM_REWRITE_TAC[];;

let ims_k11_tac =
  REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_mp_old "s2n_srv_heap" [s2n_srv_heap] THEN
  ASM_REWRITE_TAC[];;

let ims_k12_tac =
  REWRITE_TAC[s2n_srv_io_state; S2N_IMS_WITH_FIELDS] THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11; (injectivity "tls_ev")] THEN
  GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ims_derive(fun g ->
    let st = snd(find (fun (_,th) -> ims_has "s2n_srv_io_state" th &&
      rand(concl th) = `s:armstate`) (fst g)) in
    let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
    let th = REWRITE_RULE[s2n_srv_io_state; fl; NOT_CONS_NIL; CONS_11;
      (injectivity "tls_ev")] st in
    MP (SPEC `m:byte list` th) (REFL `m:byte list`)) THEN
  REWRITE_TAC[s2n_srv_io_sending; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_srv_io_sending" th then
     MP_TAC(ims_norm(REWRITE_RULE[s2n_srv_io_sending; LET_DEF; LET_END_DEF]
       th)) else NO_TAC) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN CONV_TAC TAUT;;

let ims_k13_tac =
  REWRITE_TAC[S2N_IMS_WITH_FIELDS] THEN
  ASM_REWRITE_TAC[CONS_11; (distinctness "tls_ev")];;

let ims_k8_tac =
  W(fun (asl,w) ->
    let fam = find (fun th -> is_forall(concl th) &&
                    can (find_term (fun t -> t = `ini:int64`)) (concl th))
                   (map snd asl) in
    let sp = SPEC `0` fam in
    ASSUME_TAC (MP sp (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl sp)))))) THEN
  REWRITE_TAC[s2n_ims_outi; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_mp_old "s2n_ims_outi" [s2n_ims_outi] THEN
  ASM_REWRITE_TAC[];;

let ims_k2_tac = ASM_REWRITE_TAC[s2n_srv_out; LET_DEF; LET_END_DEF; VAL_WORD_0;
  SUB_REFL; LE_REFL; S2N_IMS_BYTELIST_0];;

let ims_k01_tac = ASM_REWRITE_TAC[S2N_IMS_WITH_FIELDS];;

let ims_k14_tac =
  REWRITE_TAC[s2n_srv_io_ro; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
  ims_norm_tac THEN
  ims_derive(fun g ->
    let st = snd(find (fun (_,th) -> ims_has "s2n_srv_io_state" th &&
      rand(concl th) = `s:armstate`) (fst g)) in
    let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
    let th = REWRITE_RULE[s2n_srv_io_state; fl; NOT_CONS_NIL; CONS_11;
      (injectivity "tls_ev")] st in
    let th2 = MP (SPEC `m:byte list` th) (REFL `m:byte list`) in
    let th3 = ims_norm (REWRITE_RULE[s2n_srv_io_sending; LET_DEF; LET_END_DEF]
      th2) in
    CONJUNCT1(CONJUNCT2 th3)) THEN
  SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1896)))
    (s':armstate)) = LENGTH (m:byte list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m':byte list` THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[ASSUME `tls_g_fl g = [EvMsg F m]`;
      CONS_11; injectivity "tls_ev"]) THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[SUB_LIST_LENGTH];
    ASM_REWRITE_TAC[CONS_11; distinctness "tls_ev"]];;

let S2N_IMS_KEEP_MSG = prove(ims_keepm_stmt,
  ims_keep_split_tac THENL
   [ims_k01_tac; ims_k01_tac; ims_k2_tac; ims_k3_tac; ims_k4_tac; ims_k5_tac;
     ims_k6_tac; ims_k7_tac; ims_k8_tac;
    ims_k9_tac; ims_k10_tac; ims_k11_tac; ims_k12_tac; ims_k13_tac;
      ims_k14_tac]);;

let ims_keepm2_stmt = `!pc P conn io iol inpf outpf ka kl (blkv:num->int64->num
  option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (live:H->(int64#num)list) (h:H) g ro' S' (s:armstate) (s':armstate)
    (H':num) (cut:num) (L1:num) (RCH:num) (sec:int64) (ini:int64)
      (iodata:int64)
    (m:byte list) (Wd:byte list) (chs:(byte list)list).
   s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h g s /\
   tls_g_fl g = [EvMsg F m] /\
   tls_ro_ok F (tls_items T []
     (APPEND (tls_g_tr g) [EvMsg F (SUB_LIST(0,RCH) m)]))
     (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs)) /\
   ~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0) /\
   S' = APPEND (tls_g_S g) (SUB_LIST(0,cut) Wd) /\
   ro' = APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs) /\
   tls_g_out P (s2n_ims_with g ro' S') = SUB_LIST(cut,LENGTH Wd - cut) Wd /\
   LENGTH Wd = L1 /\ cut <= L1 /\ L1 <= H' /\
   read (memory :> bytelist(word_add (read (memory :> bytes64 (word_add conn
     (word 1752))) s) (word cut),L1 - cut)) s' = SUB_LIST(cut,L1 - cut) Wd /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s)) (SUB_LIST(0,cut) Wd) /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' = word cut /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = word L1 /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' = word H' /\
   H' <= val(read (memory :> bytes32 (word_add conn (word 1760))) s) /\
   read (memory :> bytes32 (word_add conn (word 1896))) s' = word RCH /\
   RCH <= val(read (memory :> bytes32 (word_add conn (word 1900))) s) /\
   read (memory :> bytes8 (word_add conn (word 1908))) s' =
   word_or (read (memory :> bytes8 (word_add conn (word 1908))) s) (word 4) /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s) (word cut)
     /\
   aeadv (read (memory :> bytes(ka,kl)) s') =
   aeadv (read (memory :> bytes(ka,kl)) s) /\
   blkv (read (memory :> bytes(ka,kl)) s') =
   blkv (read (memory :> bytes(ka,kl)) s) /\
   cipv (read (memory :> bytes(ka,kl)) s') =
   cipv (read (memory :> bytes(ka,kl)) s) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' =
   read (memory :> bytes64 (word_add conn (word 1752))) s /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' =
   read (memory :> bytes32 (word_add conn (word 1760))) s /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' =
   read (memory :> bytes32 (word_add conn (word 1764))) s /\
   read (memory :> bytes8 (word_add conn (word 1768))) s' =
   read (memory :> bytes8 (word_add conn (word 1768))) s /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' =
   read (memory :> bytes8 (word_add conn (word 1788))) s /\
   read (memory :> bytes64 (word_add conn (word 1872))) s' =
   read (memory :> bytes64 (word_add conn (word 1872))) s /\
   read (memory :> bytes32 (word_add conn (word 1880))) s' =
   read (memory :> bytes32 (word_add conn (word 1880))) s /\
   read (memory :> bytes32 (word_add conn (word 1884))) s' =
   read (memory :> bytes32 (word_add conn (word 1884))) s /\
   read (memory :> bytes8 (word_add conn (word 1888))) s' =
   read (memory :> bytes8 (word_add conn (word 1888))) s /\
   read (memory :> bytes32 (word_add conn (word 1900))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes32 (word_add conn (word 1904))) s' =
   read (memory :> bytes32 (word_add conn (word 1904))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s /\
   read (memory :> bytes64 (word_add conn (word 584))) s' =
   read (memory :> bytes64 (word_add conn (word 584))) s /\
   read (memory :> bytes64 (word_add conn (word 576))) s' =
   read (memory :> bytes64 (word_add conn (word 576))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s' =
   read (memory :> bytes64 (word_add conn (word 168))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s' =
   read (memory :> bytes64 (word_add conn (word 176))) s /\
   read (memory :> bytes64 (word_add conn (word 1608))) s' =
   read (memory :> bytes64 (word_add conn (word 1608))) s /\
   read (memory :> bytes64 (word_add conn (word 1912))) s' =
   read (memory :> bytes64 (word_add conn (word 1912))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
   read (memory :> bytes(sec,952)) s' = read (memory :> bytes(sec,952)) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
   (!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off = 32
          ==> read (memory :> bytes64 (word_add ini (word off))) s' =
              read (memory :> bytes64 (word_add ini (word off))) s) /\
   read (memory :> bytes64 (word_add conn (word 1872))) s = iodata /\
   read (memory :> bytelist(iodata,LENGTH m)) s' =
   read (memory :> bytelist(iodata,LENGTH m)) s
   ==> s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h
         (s2n_ims_with g ro' S') s'`;;

let ims_keepm2_split_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    MP_TAC(REWRITE_RULE[s2n_ims_keep] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    ALL_TAC else NO_TAC) THEN
  REWRITE_TAC[s2n_ims_keep] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `val(word H':int32) = H' /\ val(word cut:int32) = cut
    /\ val(word L1:int32) = L1 /\ val(word RCH:int32) = RCH` STRIP_ASSUME_TAC
    THENL
   [MP_TAC(ISPEC `read (memory :> bytes32 (word_add conn (word 1760)))
     (s:armstate)` VAL_BOUND) THEN
    MP_TAC(ISPEC `read (memory :> bytes32 (word_add conn (word 1900)))
      (s:armstate)` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    MP_TAC(ASSUME `H' <= val(read (memory :> bytes32 (word_add conn (word
      1760))) (s:armstate))`) THEN
    MP_TAC(ASSUME `RCH <= val(read (memory :> bytes32 (word_add conn (word
      1900))) (s:armstate))`) THEN
    MP_TAC(ASSUME `cut <= L1`) THEN MP_TAC(ASSUME `L1 <= H'`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
      ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC;;

let ims_k2m_tac =
  REWRITE_TAC[s2n_srv_out; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
    ims_norm_tac THEN
  ASM_REWRITE_TAC[];;

let ims_k4m_tac =
  ims_unf_stuffer 1752 THEN
  ASM_REWRITE_TAC[] THEN ims_imp_tac;;

let ims_k5m_tac =
  ims_unf_stuffer 1872 THEN
  ASM_REWRITE_TAC[S2N_IMS_BIT0_OR4] THEN TRY ims_imp_tac;;

let ims_k6m_tac =
  REWRITE_TAC[s2n_ims_wbo; S2N_IMS_WITH_FIELDS] THEN
  SUBGOAL_THEN `LENGTH(APPEND (tls_g_S g) (SUB_LIST(0,cut) (Wd:byte list))) =
    LENGTH(tls_g_S g) + cut` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN
    SUBGOAL_THEN `MIN cut (LENGTH (Wd:byte list) - 0) = cut` SUBST1_TAC THENL
     [MP_TAC(ASSUME `LENGTH (Wd:byte list) = L1`) THEN MP_TAC(ASSUME `cut <=
       L1`) THEN
      REWRITE_TAC[MIN] THEN ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_ims_wbo" th && rand(concl th) =
    `s:armstate` then MP_TAC(REWRITE_RULE[s2n_ims_wbo] th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_IMS_VAL_ADD2 THEN FIRST_ASSUM ACCEPT_TAC;;

let ims_k12m_tac =
  REWRITE_TAC[s2n_srv_io_state; S2N_IMS_WITH_FIELDS] THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11; (injectivity "tls_ev")] THEN
  GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ims_derive(fun g ->
    let st = snd(find (fun (_,th) -> ims_has "s2n_srv_io_state" th &&
      rand(concl th) = `s:armstate`) (fst g)) in
    let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
    let th = REWRITE_RULE[s2n_srv_io_state; fl; NOT_CONS_NIL; CONS_11;
      (injectivity "tls_ev")] st in
    MP (SPEC `m:byte list` th) (REFL `m:byte list`)) THEN
  REWRITE_TAC[s2n_srv_io_sending; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_srv_io_sending" th then
     MP_TAC(ims_norm(REWRITE_RULE[s2n_srv_io_sending; LET_DEF; LET_END_DEF]
       th)) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;;

let ims_k14m_tac =
  REWRITE_TAC[s2n_srv_io_ro; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
  ims_norm_tac THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m':byte list` THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[ASSUME `tls_g_fl g = [EvMsg F m]`;
      CONS_11; injectivity "tls_ev"]) THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[CONS_11; distinctness "tls_ev"]];;

let S2N_IMS_KEEP_MSG2 = prove(ims_keepm2_stmt,
  ims_keepm2_split_tac THENL
   [ims_k01_tac; ims_k01_tac; ims_k2m_tac; ims_k3_tac; ims_k4m_tac;
     ims_k5m_tac; ims_k6m_tac; ims_k7_tac; ims_k8_tac;
    ims_k9_tac; ims_k10_tac; ims_k11_tac; ims_k12m_tac; ims_k13_tac;
      ims_k14m_tac]);;

let ims_keepb_stmt = `!pc P conn io iol inpf outpf ka kl (blkv:num->int64->num
  option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (live:H->(int64#num)list) (h:H) g ro' S' (s:armstate) (s':armstate)
    (H':num) (sec:int64) (ini:int64) (iodata:int64) (m:byte list)
    (W:byte list) (chs:(byte list)list).
   s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h g s /\
   tls_g_fl g = [EvMsg F m] /\
   tls_sent_sh (tls_ev_msgs (tls_g_tr g)) /\
   tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0 /\
   tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
     (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) T chs)) /\
   ~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0) /\
   S' = APPEND (tls_g_S g) W /\
   ro' = APPEND (tls_g_ro g) (s2n_ims_recs (word 22) T chs) /\
   tls_g_out P (s2n_ims_with g ro' S') = [] /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s)) W /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' = word H' /\
   H' <= val(read (memory :> bytes32 (word_add conn (word 1760))) s) /\
   read (memory :> bytes32 (word_add conn (word 1896))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes8 (word_add conn (word 1908))) s' =
   word_or (read (memory :> bytes8 (word_add conn (word 1908))) s) (word 4) /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s) (word
     (LENGTH W)) /\
   aeadv (read (memory :> bytes(ka,kl)) s') =
   aeadv (read (memory :> bytes(ka,kl)) s) /\
   blkv (read (memory :> bytes(ka,kl)) s') =
   blkv (read (memory :> bytes(ka,kl)) s) /\
   cipv (read (memory :> bytes(ka,kl)) s') =
   cipv (read (memory :> bytes(ka,kl)) s) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' =
   read (memory :> bytes64 (word_add conn (word 1752))) s /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' =
   read (memory :> bytes32 (word_add conn (word 1760))) s /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' =
   read (memory :> bytes32 (word_add conn (word 1764))) s /\
   read (memory :> bytes8 (word_add conn (word 1768))) s' =
   read (memory :> bytes8 (word_add conn (word 1768))) s /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' =
   read (memory :> bytes8 (word_add conn (word 1788))) s /\
   read (memory :> bytes64 (word_add conn (word 1872))) s' =
   read (memory :> bytes64 (word_add conn (word 1872))) s /\
   read (memory :> bytes32 (word_add conn (word 1880))) s' =
   read (memory :> bytes32 (word_add conn (word 1880))) s /\
   read (memory :> bytes32 (word_add conn (word 1884))) s' =
   read (memory :> bytes32 (word_add conn (word 1884))) s /\
   read (memory :> bytes8 (word_add conn (word 1888))) s' =
   read (memory :> bytes8 (word_add conn (word 1888))) s /\
   read (memory :> bytes32 (word_add conn (word 1900))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes32 (word_add conn (word 1904))) s' =
   read (memory :> bytes32 (word_add conn (word 1904))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s /\
   read (memory :> bytes64 (word_add conn (word 584))) s' =
   read (memory :> bytes64 (word_add conn (word 584))) s /\
   read (memory :> bytes64 (word_add conn (word 576))) s' =
   read (memory :> bytes64 (word_add conn (word 576))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s' =
   read (memory :> bytes64 (word_add conn (word 168))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s' =
   read (memory :> bytes64 (word_add conn (word 176))) s /\
   read (memory :> bytes64 (word_add conn (word 1608))) s' =
   read (memory :> bytes64 (word_add conn (word 1608))) s /\
   read (memory :> bytes64 (word_add conn (word 1912))) s' =
   read (memory :> bytes64 (word_add conn (word 1912))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
   read (memory :> bytes(ini,952)) s' = read (memory :> bytes(ini,952)) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
   (!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off = 32
          ==> read (memory :> bytes64 (word_add sec (word off))) s' =
              read (memory :> bytes64 (word_add sec (word off))) s) /\
   read (memory :> bytelist(word_add sec (word 904),12)) s' =
   read (memory :> bytelist(word_add sec (word 904),12)) s /\
   read (memory :> bytelist(word_add sec (word 920),12)) s' =
   read (memory :> bytelist(word_add sec (word 920),12)) s /\
   read (memory :> bytelist(word_add sec (word 936),8)) s' =
   read (memory :> bytelist(word_add sec (word 936),8)) s /\
   read (memory :> bytelist(word_add sec (word 944),8)) s' =
   tls_uint 8 (LENGTH (FILTER tls_rec_prot (tls_g_ro g)) + LENGTH chs) /\
   read (memory :> bytes64 (word_add conn (word 1872))) s = iodata /\
   read (memory :> bytelist(iodata,LENGTH m)) s' =
   read (memory :> bytelist(iodata,LENGTH m)) s
   ==> s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h
         (s2n_ims_with g ro' S') s'`;;

let ims_kb3_tac =
  REWRITE_TAC[s2n_rel_rec; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_rel_rec" th && rand(concl th) =
    `s:armstate` then
     MP_TAC(REWRITE_RULE[s2n_rel_rec; LET_DEF; LET_END_DEF] th) else NO_TAC)
       THEN
  ASM_REWRITE_TAC[S2N_IMS_FILTER_PROT; ARITH_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[];;

let ims_kb8_tac =
  W(fun (asl,w) ->
    let ph = ims_find `read (memory :> bytes(ini:int64,952)) s' = read (memory
      :> bytes(ini,952)) s` (asl,w) in
    ASSUME_TAC (ims_bytes64_keep `ini:int64` ph 0)) THEN
  REWRITE_TAC[s2n_ims_outi; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_mp_old "s2n_ims_outi" [s2n_ims_outi] THEN
  ASM_REWRITE_TAC[];;

let ims_kb10_tac =
  W(fun (asl,w) ->
    let ph = ims_find `read (memory :> bytes(ini:int64,952)) s' = read (memory
      :> bytes(ini,952)) s` (asl,w) in
    MAP_EVERY (fun off -> ASSUME_TAC (ims_bytes64_keep `ini:int64` ph off))
      [0;8;16;24;32]) THEN
  W(fun (asl,w) ->
    let fam = find (fun th -> is_forall(concl th) &&
                    can (find_term (fun t -> t = `sec:int64`)) (concl th)) (map
                      snd asl) in
    MAP_EVERY (fun off ->
      let sp = SPEC (mk_small_numeral off) fam in
      ASSUME_TAC (MP sp (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl sp))))))
        [0;8;16;24;32]) THEN
  REWRITE_TAC[s2n_int_aead; LET_DEF; LET_END_DEF; S2N_IMS_WITH_FIELDS] THEN
    ims_norm_tac THEN
  ims_mp_old "s2n_int_aead" [s2n_int_aead] THEN
  ASM_REWRITE_TAC[];;

let S2N_IMS_KEEP_MSGB = prove(ims_keepb_stmt,
  ims_keep_split_tac THENL
   [ims_k01_tac; ims_k01_tac; ims_k2_tac; ims_kb3_tac; ims_k4_tac; ims_k5_tac;
     ims_k6_tac; ims_k7_tac;
    ims_kb8_tac; ims_k9_tac; ims_kb10_tac; ims_k11_tac; ims_k12_tac;
      ims_k13_tac; ims_k14_tac]);;

let ims_keepb2_stmt = `!pc P conn io iol inpf outpf ka kl (blkv:num->int64->num
  option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (live:H->(int64#num)list) (h:H) g ro' S' (s:armstate) (s':armstate)
    (H':num) (cut:num) (L1:num) (RCH:num) (sec:int64) (ini:int64)
      (iodata:int64)
    (m:byte list) (Wd:byte list) (chs:(byte list)list).
   s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h g s /\
   tls_g_fl g = [EvMsg F m] /\
   tls_sent_sh (tls_ev_msgs (tls_g_tr g)) /\
   tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0 /\
   tls_ro_ok F (tls_items T []
     (APPEND (tls_g_tr g) [EvMsg F (SUB_LIST(0,RCH) m)]))
     (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) T chs)) /\
   ~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0) /\
   S' = APPEND (tls_g_S g) (SUB_LIST(0,cut) Wd) /\
   ro' = APPEND (tls_g_ro g) (s2n_ims_recs (word 22) T chs) /\
   tls_g_out P (s2n_ims_with g ro' S') = SUB_LIST(cut,LENGTH Wd - cut) Wd /\
   LENGTH Wd = L1 /\ cut <= L1 /\ L1 <= H' /\
   read (memory :> bytelist(word_add (read (memory :> bytes64 (word_add conn
     (word 1752))) s) (word cut),L1 - cut)) s' = SUB_LIST(cut,L1 - cut) Wd /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s)) (SUB_LIST(0,cut) Wd) /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' = word cut /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = word L1 /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' = word H' /\
   H' <= val(read (memory :> bytes32 (word_add conn (word 1760))) s) /\
   read (memory :> bytes32 (word_add conn (word 1896))) s' = word RCH /\
   RCH <= val(read (memory :> bytes32 (word_add conn (word 1900))) s) /\
   read (memory :> bytes8 (word_add conn (word 1908))) s' =
   word_or (read (memory :> bytes8 (word_add conn (word 1908))) s) (word 4) /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s) (word cut)
     /\
   aeadv (read (memory :> bytes(ka,kl)) s') =
   aeadv (read (memory :> bytes(ka,kl)) s) /\
   blkv (read (memory :> bytes(ka,kl)) s') =
   blkv (read (memory :> bytes(ka,kl)) s) /\
   cipv (read (memory :> bytes(ka,kl)) s') =
   cipv (read (memory :> bytes(ka,kl)) s) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' =
   read (memory :> bytes64 (word_add conn (word 1752))) s /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' =
   read (memory :> bytes32 (word_add conn (word 1760))) s /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' =
   read (memory :> bytes32 (word_add conn (word 1764))) s /\
   read (memory :> bytes8 (word_add conn (word 1768))) s' =
   read (memory :> bytes8 (word_add conn (word 1768))) s /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' =
   read (memory :> bytes8 (word_add conn (word 1788))) s /\
   read (memory :> bytes64 (word_add conn (word 1872))) s' =
   read (memory :> bytes64 (word_add conn (word 1872))) s /\
   read (memory :> bytes32 (word_add conn (word 1880))) s' =
   read (memory :> bytes32 (word_add conn (word 1880))) s /\
   read (memory :> bytes32 (word_add conn (word 1884))) s' =
   read (memory :> bytes32 (word_add conn (word 1884))) s /\
   read (memory :> bytes8 (word_add conn (word 1888))) s' =
   read (memory :> bytes8 (word_add conn (word 1888))) s /\
   read (memory :> bytes32 (word_add conn (word 1900))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes32 (word_add conn (word 1904))) s' =
   read (memory :> bytes32 (word_add conn (word 1904))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s /\
   read (memory :> bytes64 (word_add conn (word 584))) s' =
   read (memory :> bytes64 (word_add conn (word 584))) s /\
   read (memory :> bytes64 (word_add conn (word 576))) s' =
   read (memory :> bytes64 (word_add conn (word 576))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s' =
   read (memory :> bytes64 (word_add conn (word 168))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s' =
   read (memory :> bytes64 (word_add conn (word 176))) s /\
   read (memory :> bytes64 (word_add conn (word 1608))) s' =
   read (memory :> bytes64 (word_add conn (word 1608))) s /\
   read (memory :> bytes64 (word_add conn (word 1912))) s' =
   read (memory :> bytes64 (word_add conn (word 1912))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
   read (memory :> bytes(ini,952)) s' = read (memory :> bytes(ini,952)) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
   (!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off = 32
          ==> read (memory :> bytes64 (word_add sec (word off))) s' =
              read (memory :> bytes64 (word_add sec (word off))) s) /\
   read (memory :> bytelist(word_add sec (word 904),12)) s' =
   read (memory :> bytelist(word_add sec (word 904),12)) s /\
   read (memory :> bytelist(word_add sec (word 920),12)) s' =
   read (memory :> bytelist(word_add sec (word 920),12)) s /\
   read (memory :> bytelist(word_add sec (word 936),8)) s' =
   read (memory :> bytelist(word_add sec (word 936),8)) s /\
   read (memory :> bytelist(word_add sec (word 944),8)) s' =
   tls_uint 8 (LENGTH (FILTER tls_rec_prot (tls_g_ro g)) + LENGTH chs) /\
   read (memory :> bytes64 (word_add conn (word 1872))) s = iodata /\
   read (memory :> bytelist(iodata,LENGTH m)) s' =
   read (memory :> bytelist(iodata,LENGTH m)) s
   ==> s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h
         (s2n_ims_with g ro' S') s'`;;

let ims_keepb2_split_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    MP_TAC(REWRITE_RULE[s2n_ims_keep] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    ALL_TAC else NO_TAC) THEN
  REWRITE_TAC[s2n_ims_keep] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `val(word H':int32) = H' /\ val(word cut:int32) = cut
    /\ val(word L1:int32) = L1 /\ val(word RCH:int32) = RCH` STRIP_ASSUME_TAC
    THENL
   [MP_TAC(ISPEC `read (memory :> bytes32 (word_add conn (word 1760)))
     (s:armstate)` VAL_BOUND) THEN
    MP_TAC(ISPEC `read (memory :> bytes32 (word_add conn (word 1900)))
      (s:armstate)` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    MP_TAC(ASSUME `H' <= val(read (memory :> bytes32 (word_add conn (word
      1760))) (s:armstate))`) THEN
    MP_TAC(ASSUME `RCH <= val(read (memory :> bytes32 (word_add conn (word
      1900))) (s:armstate))`) THEN
    MP_TAC(ASSUME `cut <= L1`) THEN MP_TAC(ASSUME `L1 <= H'`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
      ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC;;

let S2N_IMS_KEEP_MSGB2 = prove(ims_keepb2_stmt,
  ims_keepb2_split_tac THENL
   [ims_k01_tac; ims_k01_tac; ims_k2m_tac; ims_kb3_tac; ims_k4m_tac;
     ims_k5m_tac; ims_k6m_tac; ims_k7_tac;
    ims_kb8_tac; ims_k9_tac; ims_kb10_tac; ims_k11_tac; ims_k12m_tac;
      ims_k13_tac; ims_k14m_tac]);;

(* the invariant's heap conjuncts are monotone in the live blocks *)
let S2N_IMS_STUFFER_MONO = prove
 (`!st (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h1)) /\
     s2n_int_stuffer st live h s
     ==> s2n_int_stuffer st live h1 s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  MESON_TAC[]);;

let S2N_IMS_HEAP_MONO = prove
 (`!conn (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h1)) /\
     s2n_srv_heap conn live h s
     ==> s2n_srv_heap conn live h1 s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  MESON_TAC[]);;

let S2N_IMS_HIO_MONO = prove
 (`!conn (live:H->(int64#num)list) (h:H) (h1:H) ms (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h1)) /\
     s2n_int_hio conn live h ms s
     ==> s2n_int_hio conn live h1 ms s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  MESON_TAC[]);;

(* the keep part of the invariant after the first record, written into the
   new *)
(* block of out (the callee allocates it) *)
let ims_keepk4_stmt = `!pc P conn io iol inpf outpf ka kl (blkv:num->int64->num
  option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (live:H->(int64#num)list) (h:H) (h1:H) g ro' S' (s:armstate) (s':armstate)
    (H':num) (ob:int64) (nb:num) (sec:int64) (ini:int64) (iodata:int64)
    (m:byte list) (W:byte list) (chs:(byte list)list).
   s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h g s /\
   tls_g_fl g = [EvMsg F m] /\
   tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
     (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs)) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s = word 0 /\
   S' = APPEND (tls_g_S g) W /\
   ro' = APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs) /\
   tls_g_out P (s2n_ims_with g ro' S') = [] /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s)) W /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' = word H' /\
   H' <= nb /\
   read (memory :> bytes32 (word_add conn (word 1896))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes8 (word_add conn (word 1908))) s' =
   word_or (read (memory :> bytes8 (word_add conn (word 1908))) s) (word 4) /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s) (word
     (LENGTH W)) /\
   aeadv (read (memory :> bytes(ka,kl)) s') =
   aeadv (read (memory :> bytes(ka,kl)) s) /\
   blkv (read (memory :> bytes(ka,kl)) s') =
   blkv (read (memory :> bytes(ka,kl)) s) /\
   cipv (read (memory :> bytes(ka,kl)) s') =
   cipv (read (memory :> bytes(ka,kl)) s) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' = ob /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' = word nb /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' = word nb /\
   bit 0 (read (memory :> bytes8 (word_add conn (word 1768))) s') /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' = word 3 /\
   ~(ob = word 0) /\ nb < 2 EXP 32 /\ MEM (ob,nb) (live h1) /\
   (!b. MEM b (live h) ==> MEM b (live h1)) /\
   MIN (val(read (memory :> bytes16 (word_add conn (word 2064))) s)) 16384 + 22
     <= nb /\
   read (memory :> bytes64 (word_add conn (word 1872))) s' =
   read (memory :> bytes64 (word_add conn (word 1872))) s /\
   read (memory :> bytes32 (word_add conn (word 1880))) s' =
   read (memory :> bytes32 (word_add conn (word 1880))) s /\
   read (memory :> bytes32 (word_add conn (word 1884))) s' =
   read (memory :> bytes32 (word_add conn (word 1884))) s /\
   read (memory :> bytes8 (word_add conn (word 1888))) s' =
   read (memory :> bytes8 (word_add conn (word 1888))) s /\
   read (memory :> bytes32 (word_add conn (word 1900))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes32 (word_add conn (word 1904))) s' =
   read (memory :> bytes32 (word_add conn (word 1904))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s /\
   read (memory :> bytes64 (word_add conn (word 584))) s' =
   read (memory :> bytes64 (word_add conn (word 584))) s /\
   read (memory :> bytes64 (word_add conn (word 576))) s' =
   read (memory :> bytes64 (word_add conn (word 576))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s' =
   read (memory :> bytes64 (word_add conn (word 168))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s' =
   read (memory :> bytes64 (word_add conn (word 176))) s /\
   read (memory :> bytes64 (word_add conn (word 1608))) s' =
   read (memory :> bytes64 (word_add conn (word 1608))) s /\
   read (memory :> bytes64 (word_add conn (word 1912))) s' =
   read (memory :> bytes64 (word_add conn (word 1912))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
   read (memory :> bytes(sec,952)) s' = read (memory :> bytes(sec,952)) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
   (!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off = 32
          ==> read (memory :> bytes64 (word_add ini (word off))) s' =
              read (memory :> bytes64 (word_add ini (word off))) s) /\
   read (memory :> bytes64 (word_add conn (word 1872))) s = iodata /\
   read (memory :> bytelist(iodata,LENGTH m)) s' =
   read (memory :> bytelist(iodata,LENGTH m)) s
   ==> s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h1
         (s2n_ims_with g ro' S') s'`;;

let ims_keep_split_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    MP_TAC(REWRITE_RULE[s2n_ims_keep] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    ALL_TAC else NO_TAC) THEN
  REWRITE_TAC[s2n_ims_keep] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC;;

let ims_k4_mono_tac (th:thm) (args:term list) (tac:tactic) : tactic =
  MATCH_MP_TAC (SPECL args th) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; tac];;

let ims_kk5_tac =
  ims_k4_mono_tac S2N_IMS_STUFFER_MONO
    [`word_add (conn:int64) (word 1872)`; `live:H->(int64#num)list`; `h:H`;
      `h1:H`; `s':armstate`]
    ims_k5_tac;;

let ims_kk9_tac =
  ims_k4_mono_tac S2N_IMS_HIO_MONO
    [`conn:int64`; `live:H->(int64#num)list`; `h:H`; `h1:H`;
     `tls_ev_msgs (tls_g_tr (s2n_ims_with g ro' S'))`; `s':armstate`]
    ims_k9_tac;;

let ims_kk11_tac =
  ims_k4_mono_tac S2N_IMS_HEAP_MONO
    [`conn:int64`; `live:H->(int64#num)list`; `h:H`; `h1:H`; `s':armstate`]
    ims_k11_tac;;

let S2N_IMS_BIT0_WORD3 = MP (SPEC `word 3:byte` S2N_IMS_BIT0_W3) (REFL `word
  3:byte`);;

let ims_kk_val_tac =
  SUBGOAL_THEN `val(word nb:int32) = nb /\ val(word H':int32) = H'`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT
     THEN
    UNDISCH_TAC `nb < 2 EXP 32` THEN UNDISCH_TAC `H' <= nb` THEN ARITH_TAC;
    ALL_TAC];;

let ims_kk4_tac =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_kk_val_tac THEN
  ASM_REWRITE_TAC[VAL_WORD_0; LE_REFL; LE_0; S2N_IMS_BIT0_WORD3];;

let ims_kk7_tac = ims_kk_val_tac THEN ims_k7_tac THEN TRY(CONV_TAC TAUT);;

let ims_kk8_tac = ims_k8_tac THEN TRY(CONV_TAC TAUT);;

let S2N_IMS_KEEP_K4 = prove(ims_keepk4_stmt,
  ims_keep_split_tac THENL
   [ims_k01_tac; ims_k01_tac; ims_k2_tac; ims_k3_tac; ims_kk4_tac; ims_kk5_tac;
     ims_k6_tac; ims_kk7_tac;
    ims_kk8_tac; ims_kk9_tac; ims_k10_tac; ims_kk11_tac; ims_k12_tac;
      ims_k13_tac; ims_k14_tac]);;

(* the keep part after the first record, written into the new block (the     *)
(* flush failed: the part of the record sent is cut)                         *)
let ims_keepk4b_stmt = `!pc P conn io iol inpf outpf ka kl
  (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (live:H->(int64#num)list) (h:H) (h1:H) g ro' S' (s:armstate) (s':armstate)
    (H':num) (cut:num) (L1:num) (RCH:num) (ob:int64) (nb:num) (sec:int64)
      (ini:int64) (iodata:int64)
    (m:byte list) (Wd:byte list) (chs:(byte list)list).
   s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h g s /\
   tls_g_fl g = [EvMsg F m] /\
   tls_ro_ok F (tls_items T []
     (APPEND (tls_g_tr g) [EvMsg F (SUB_LIST(0,RCH) m)]))
     (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs)) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s = word 0 /\
   S' = APPEND (tls_g_S g) (SUB_LIST(0,cut) Wd) /\
   ro' = APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs) /\
   tls_g_out P (s2n_ims_with g ro' S') = SUB_LIST(cut,LENGTH Wd - cut) Wd /\
   LENGTH Wd = L1 /\ cut <= L1 /\ L1 <= H' /\
   read (memory :> bytelist(word_add ob (word cut),L1 - cut)) s' =
     SUB_LIST(cut,L1 - cut) Wd /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s)) (SUB_LIST(0,cut) Wd) /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' = word cut /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = word L1 /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' = word H' /\
   H' <= nb /\
   read (memory :> bytes32 (word_add conn (word 1896))) s' = word RCH /\
   RCH <= val(read (memory :> bytes32 (word_add conn (word 1900))) s) /\
   read (memory :> bytes8 (word_add conn (word 1908))) s' =
   word_or (read (memory :> bytes8 (word_add conn (word 1908))) s) (word 4) /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s) (word cut)
     /\
   aeadv (read (memory :> bytes(ka,kl)) s') =
   aeadv (read (memory :> bytes(ka,kl)) s) /\
   blkv (read (memory :> bytes(ka,kl)) s') =
   blkv (read (memory :> bytes(ka,kl)) s) /\
   cipv (read (memory :> bytes(ka,kl)) s') =
   cipv (read (memory :> bytes(ka,kl)) s) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' = ob /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' = word nb /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' = word nb /\
   bit 0 (read (memory :> bytes8 (word_add conn (word 1768))) s') /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' = word 3 /\
   ~(ob = word 0) /\ nb < 2 EXP 32 /\ MEM (ob,nb) (live h1) /\
   (!b. MEM b (live h) ==> MEM b (live h1)) /\
   MIN (val(read (memory :> bytes16 (word_add conn (word 2064))) s)) 16384 + 22
     <= nb /\
   read (memory :> bytes64 (word_add conn (word 1872))) s' =
   read (memory :> bytes64 (word_add conn (word 1872))) s /\
   read (memory :> bytes32 (word_add conn (word 1880))) s' =
   read (memory :> bytes32 (word_add conn (word 1880))) s /\
   read (memory :> bytes32 (word_add conn (word 1884))) s' =
   read (memory :> bytes32 (word_add conn (word 1884))) s /\
   read (memory :> bytes8 (word_add conn (word 1888))) s' =
   read (memory :> bytes8 (word_add conn (word 1888))) s /\
   read (memory :> bytes32 (word_add conn (word 1900))) s' =
   read (memory :> bytes32 (word_add conn (word 1900))) s /\
   read (memory :> bytes32 (word_add conn (word 1904))) s' =
   read (memory :> bytes32 (word_add conn (word 1904))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s /\
   read (memory :> bytes64 (word_add conn (word 584))) s' =
   read (memory :> bytes64 (word_add conn (word 584))) s /\
   read (memory :> bytes64 (word_add conn (word 576))) s' =
   read (memory :> bytes64 (word_add conn (word 576))) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s' =
   read (memory :> bytes64 (word_add conn (word 168))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s' =
   read (memory :> bytes64 (word_add conn (word 176))) s /\
   read (memory :> bytes64 (word_add conn (word 1608))) s' =
   read (memory :> bytes64 (word_add conn (word 1608))) s /\
   read (memory :> bytes64 (word_add conn (word 1912))) s' =
   read (memory :> bytes64 (word_add conn (word 1912))) s /\
   read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
   read (memory :> bytes(sec,952)) s' = read (memory :> bytes(sec,952)) s /\
   read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
   (!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off = 32
          ==> read (memory :> bytes64 (word_add ini (word off))) s' =
              read (memory :> bytes64 (word_add ini (word off))) s) /\
   read (memory :> bytes64 (word_add conn (word 1872))) s = iodata /\
   read (memory :> bytelist(iodata,LENGTH m)) s' =
   read (memory :> bytelist(iodata,LENGTH m)) s
   ==> s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv live h1
         (s2n_ims_with g ro' S') s'`;;

let ims_keepk4b_split_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    MP_TAC(REWRITE_RULE[s2n_ims_keep] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_ims_keep" (concl th) then
    ALL_TAC else NO_TAC) THEN
  REWRITE_TAC[s2n_ims_keep] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `val(word H':int32) = H' /\ val(word cut:int32) = cut
    /\ val(word L1:int32) = L1 /\ val(word RCH:int32) = RCH /\ val(word
    nb:int32) = nb` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `read (memory :> bytes32 (word_add conn (word 1900)))
     (s:armstate)` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    MP_TAC(ASSUME `RCH <= val(read (memory :> bytes32 (word_add conn (word
      1900))) (s:armstate))`) THEN
    MP_TAC(ASSUME `cut <= L1`) THEN MP_TAC(ASSUME `L1 <= H'`) THEN
    MP_TAC(ASSUME `H' <= nb`) THEN MP_TAC(ASSUME `nb < 2 EXP 32`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
      ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC;;

let ims_kk_val4b_tac =
  SUBGOAL_THEN `val(word nb:int32) = nb /\ val(word cut:int32) = cut
    /\ val(word L1:int32) = L1 /\ val(word H':int32) = H'` STRIP_ASSUME_TAC
    THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC
     MOD_LT THEN
    MAP_EVERY (fun t -> UNDISCH_TAC t) [`nb < 2 EXP 32`; `H' <= nb`; `L1 <=
      H'`; `cut <= L1`] THEN ARITH_TAC;
    ALL_TAC];;

let ims_kk4m_tac =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN ims_norm_tac THEN
  ims_kk_val4b_tac THEN
  ASM_REWRITE_TAC[S2N_IMS_BIT0_WORD3];;

let ims_kk7m_tac = ims_kk_val4b_tac THEN ims_k7_tac THEN TRY(CONV_TAC TAUT);;

let ims_kk5m_tac =
  ims_k4_mono_tac S2N_IMS_STUFFER_MONO
    [`word_add (conn:int64) (word 1872)`; `live:H->(int64#num)list`; `h:H`;
      `h1:H`; `s':armstate`]
    ims_k5m_tac;;

let S2N_IMS_KEEP_K4B = prove(ims_keepk4b_stmt,
  ims_keepk4b_split_tac THENL
   [ims_k01_tac; ims_k01_tac; ims_k2m_tac; ims_k3_tac; ims_kk4m_tac;
     ims_kk5m_tac; ims_k6m_tac; ims_kk7m_tac;
    ims_kk8_tac; ims_kk9_tac; ims_k10_tac; ims_kk11_tac; ims_k12m_tac;
      ims_k13_tac; ims_k14m_tac]);;
