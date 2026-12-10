(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE AGREEMENT LEMMAS, THE CLASSIFICATION TEMPLATES AND THE TRANSFER       *)
(* TABLE OF THE KEPT PARTS OF THE INVARIANT AT THE TAIL L972 OF THE WRITE    *)
(* PASS (s2n_l972k_kept1 of s2n_l972k_spec.ml).                              *)
(*                                                                           *)
(* The parts are those of the call of s2n_finish_read (the templates of      *)
(* s2n_hfrk_gen.ml, reused as they are: the environment, the callbacks, the  *)
(* configuration, the stored ClientHello, the choices, the freshness, the    *)
(* cipher suite, the scheme, the map, the heap of the server and the ties of *)
(* the region of the callbacks) except for:                                  *)
(*  - s2n_int_heap reads the flags byte of out, which the tail writes. The   *)
(*    footprint s2n_l972k_fpl_heap_int has the fields of out without that    *)
(*    byte, and S2N_L972K_AGREE_HEAP_INT assumes s2n_l972k_oflags (the bits  *)
(*    alloced and growable as at the entry, the bit tainted clear when the   *)
(*    data is NULL) instead: the owned blocks are the same in the two states *)
(*    (S2N_L972K_OWNED_EQ) and the invariant has the same truth value        *)
(*    (S2N_L972K_HEAP_IFF);                                                  *)
(*  - the stuffers: s2n_l972_int_bufs_keep is the part of s2n_int_bufs of    *)
(*    header_in, buffer_in, in and alert_in (the footprint                   *)
(*    s2n_l972k_fpl_bufs4);                                                  *)
(*  - the session id: its bytes (at most 32, S2N_L972K_MS_CH_SID_LEN) are    *)
(*    in the first piece of the connection;                                  *)
(*  - the input status and the pending input (s2n_srv_in_status,             *)
(*    s2n_srv_in_rel and the equation of s2n_srv_pending_in): the templates  *)
(*    IN_STATUS and PENDING_IN, with the transfer lemmas built as those of   *)
(*    s2n_ikh_gen.ml.                                                        *)
(* l972k_build_table builds the transfer lemmas of a zone (the pieces of the *)
(* connection, the known regions, the selected stuffers).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hfrk_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972k_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* the footprints without the flags byte of out                              *)
(* ------------------------------------------------------------------------- *)

let s2n_l972k_fpl_hi_stuffer_nf = new_definition
 `s2n_l972k_fpl_hi_stuffer_nf (conn:int64) (off:num) : (int64#num)list =
    [word_add conn (word off),8;
     word_add (word_add conn (word off)) (word 8),4;
     word_add (word_add conn (word off)) (word 12),4;
     word_add (word_add conn (word off)) (word 16),1;
     word_add conn (word (off + 8)),4;
     word_add conn (word (off + 12)),4;
     word_add conn (word (off + 16)),1]`;;

let s2n_l972k_fpl_hi_c = new_definition
 `s2n_l972k_fpl_hi_c (conn:int64) : (int64#num)list =
    APPEND (s2n_fpl_hi_stuffer conn s2n_connection__header_in)
     (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__buffer_in)
      (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__in)
       (APPEND (s2n_l972k_fpl_hi_stuffer_nf conn s2n_connection__out)
        (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__alert_in)
         (APPEND
           [word_add conn (word s2n_connection__handshake__io),8;
            word_add (word_add conn (word s2n_connection__handshake__io))
              (word 8),4;
            word_add (word_add conn (word s2n_connection__handshake__io))
              (word 12),4;
            word_add (word_add conn (word s2n_connection__handshake__io))
              (word 16),1;
            word_add conn (word (s2n_connection__handshake__io + 8)),4;
            word_add conn (word (s2n_connection__handshake__io + 12)),4;
            word_add conn (word (s2n_connection__handshake__io + 16)),1]
          [word_add conn (word s2n_connection__prf_space),8;
           word_add conn (word s2n_connection__handshake__hashes),8;
           word_add conn (word s2n_connection__initial),8;
           word_add conn (word s2n_connection__secure),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__data),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__size),4])))))`;;

let s2n_l972k_fpl_heap_int = new_definition
 `s2n_l972k_fpl_heap_int (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                         (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_l972k_fpl_hi_c conn)
     (APPEND (s2n_fpl_roots conn s)
      (APPEND (s2n_fpl_map conn s)
       (APPEND (s2n_fp_default_certs config)
        (APPEND (s2n_fp_default_pkeys config s)
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (s2n_fp_foreign cfg conn ms s))))))`;;

let s2n_l972k_fpl_bufs4 = new_definition
 `s2n_l972k_fpl_bufs4 (conn:int64) : (int64#num)list =
    APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__header_in)))
     (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__buffer_in)))
      (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__in)))
       (APPEND (s2n_fp_stuffer
                  (word_add conn (word s2n_connection__alert_in)))
               [word_add conn (word s2n_connection__in),8;
                word_add conn (word (s2n_connection__in + 8)),4;
                word_add conn (word s2n_connection__buffer_in),8;
                word_add conn (word (s2n_connection__buffer_in + 8)),4])))`;;

let S2N_L972K_AGREE_BUFS4 = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_agree (s2n_l972k_fpl_bufs4 conn) s s'
     ==> (s2n_l972_int_bufs_keep conn live h s' <=>
          s2n_l972_int_bufs_keep conn live h s)`,
  S2N_AGREE_LEAF_TAC [s2n_l972k_fpl_bufs4; s2n_fp_stuffer]
   [s2n_l972_int_bufs_keep; s2n_int_stuffer; ALL] []);;

(* ------------------------------------------------------------------------- *)
(* the session id of a ClientHello of the trace: at most 32 bytes            *)
(* ------------------------------------------------------------------------- *)

let S2N_L972K_VEC32 =
  let th = SPECL [`1`; `0`; `32`] TLS_DECODES_GET_VECTOR in
  let th = MP th (ARITH_RULE `32 < 256 EXP 1`) in
  REWRITE_RULE[tls_decodes; tls_bounded] th;;

let S2N_L972K_SID_LEN = prove
 (`!l (ch:tls_client_hello) r.
     tls_get_client_hello_lenient l = SOME(ch,r)
     ==> LENGTH (tls_ch_sid ch) <= 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_get_client_hello_lenient;
                                  TLS_BIND_EQ_SOME] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r0':byte list`; `x'':byte list`; `r0'':byte list`]
               S2N_L972K_VEC32) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && is_cond(lhand(concl th))
                          then MP_TAC th else NO_TAC) THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; injectivity "option"; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
                             rand(concl th) = `ch:tls_client_hello`
                          then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  ASM_REWRITE_TAC[tls_ch_sid]);;

let S2N_L972K_MS_CH_SID_LEN = prove
 (`!ms (ch:tls_client_hello).
     tls_ms_ch ms = SOME ch ==> LENGTH (tls_ch_sid ch) <= 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ms_ch] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TLS_LAST_DEC_SOME) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `tls_msg_ch m = SOME (ch:tls_client_hello)` THEN
  REWRITE_TAC[tls_msg_ch] THEN
  STRUCT_CASES_TAC(ISPEC `tls_decode tls_get_handshake m`
                         (cases "option")) THEN
  REWRITE_TAC[tls_msg_ch_aux; distinctness "option"] THEN
  X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `body:byte list` SUBST1_TAC)
    (ISPEC `a:byte#byte list` (cases "prod")) THEN
  REWRITE_TAC[tls_msg_ch_aux] THEN COND_CASES_TAC THEN
  REWRITE_TAC[distinctness "option"] THEN
  DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:tls_client_hello#byte list` ASSUME_TAC)
    (ISPEC `tls_get_client_hello_lenient body` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_ch_dec; distinctness "option"];
    X_CHOOSE_THEN `ch0:tls_client_hello` (X_CHOOSE_THEN `j:byte list`
      SUBST_ALL_TAC) (ISPEC `a:tls_client_hello#byte list` (cases "prod")) THEN
    ASM_REWRITE_TAC[tls_ch_dec; injectivity "option"] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`body:byte list`; `ch0:tls_client_hello`; `j:byte list`]
                 S2N_L972K_SID_LEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRUCT_CASES_TAC(ISPEC `ch0:tls_client_hello`
                           (cases "tls_client_hello")) THEN
    REWRITE_TAC[tls_ch_repair; tls_ch_sid]]);;

(* ------------------------------------------------------------------------- *)
(* The classification templates: the read set of the part is in the zone.    *)
(* ------------------------------------------------------------------------- *)

let l972k_templates : (string * term * tactic) list = [
 "SID",
  `s2n_int_sid (conn:int64) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn (CP:(num#num)list) (K:(int64#num)list)
         (L:(int64#num)list) (s2n_fpl_sid conn ms)`,
  DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ch:tls_client_hello`
    ASSUME_TAC) (ISPEC `tls_ms_ch ms` (cases "option")) THENL
   [ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKH_ZC_CONS;
                    S2N_IKH_ZC_NIL] THEN
    S2N_HFRK_ATOM_TAC;
    ASM_CASES_TAC `ms:(byte list)list = []` THENL
     [UNDISCH_TAC `tls_ms_ch ms = SOME (ch:tls_client_hello)` THEN
      ASM_REWRITE_TAC[tls_ms_ch; tls_last_dec; distinctness "option"];
      MP_TAC(SPECL [`ms:(byte list)list`; `ch:tls_client_hello`]
                   S2N_L972K_MS_CH_SID_LEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `s2n_int_sid conn ms (s:armstate)` THEN
      ASM_REWRITE_TAC[s2n_int_sid; tls_opt_all] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKH_ZC_CONS;
                      S2N_IKH_ZC_NIL] THEN
      CONJ_TAC THENL
       [S2N_HFRK_ATOM_TAC;
        DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
        MP_TAC(SPECL [`word_add (conn:int64) (word
          s2n_connection__session_id_len)`;
                      `s:armstate`] S2N_RD8_LT) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[EX; FST; SND] THEN ASM_ARITH_TAC]]];

 "BUFS4",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_l972k_fpl_bufs4 conn)`,
  S2N_HFRK_FIELDS_TAC [s2n_l972k_fpl_bufs4; s2n_fp_stuffer];

 "IN_STATUS",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_in_status conn)`,
  S2N_HFRK_FIELDS_TAC [s2n_fpl_in_status];

 "HEAP_INT",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_hfrk_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_l972k_fpl_heap_int cfg conn ms s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_hfrk_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_HFRK_PKG_FACTS pk) else NO_TAC) THEN
  REWRITE_TAC[s2n_l972k_fpl_heap_int; LET_DEF; LET_END_DEF;
              S2N_IKH_ZC_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_HFRK_FIELDS_TAC [s2n_l972k_fpl_hi_c; s2n_fpl_hi_stuffer;
                         s2n_l972k_fpl_hi_stuffer_nf];
    (* the roots *)
    REWRITE_TAC[s2n_fpl_roots; LET_DEF; LET_END_DEF; S2N_IKH_ZC_NIL;
                S2N_IKH_ZC_CONS; S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HFRK_ATOM_TAC];
    (* the map *)
    REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
                S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
    CONJ_TAC THENL
     [S2N_HFRK_ATOM_TAC;
      MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
      EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
      ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];
    (* the slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HFRK_ATOM_TAC];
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
    REWRITE_TAC[s2n_fp_foreign; S2N_IKH_ZC_APPEND] THEN ASM_REWRITE_TAC[]];

 "PENDING_IN",
  `s2n_int_heap pc cfg conn (live:H->(int64#num)list) (h:H)
     (ms:(byte list)list) (s:armstate) /\
   s2n_int_bufs conn live h s /\
   s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) ms s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_pending_in conn s)`,
  S2N_HFRK_FACTS_TAC THEN
  (SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1660)))
                     (s:armstate)) <= 5` ASSUME_TAC THENL
    [MAP_EVERY UNDISCH_TAC
      [`val(read (memory :> bytes32 (word_add conn (word 1660))) (s:armstate))
        <= val(read (memory :> bytes32 (word_add conn (word 1664))) s)`;
       `val(read (memory :> bytes32 (word_add conn (word 1664))) (s:armstate))
        <= val(read (memory :> bytes32 (word_add conn (word 1640))) s)`;
       `val(read (memory :> bytes32 (word_add conn (word 1640))) (s:armstate))
        = 5`] THEN ARITH_TAC;
     ALL_TAC]) THEN
  REWRITE_TAC[s2n_fpl_pending_in; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_HFRK_ATOM2_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THENL
     [MATCH_MP_TAC S2N_IKH_ZC_IN_RANGE THEN
      MAP_EVERY EXISTS_TAC
       [`read (memory :> bytes64 (word_add conn (word 1672))) s`;
        `val(read (memory :> bytes32 (word_add conn (word 1680))) s)`;
        `val(read (memory :> bytes32 (word_add conn (word 1720))) s)`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1744)))
                          (s:armstate))` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[S2N_RD32_LT];
        REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                     FIRST_ASSUM ACCEPT_TAC)]];
      S2N_HFRK_RANGE_ATOM_TAC]]
];;

(* ------------------------------------------------------------------------- *)
(* The heap part with the flags byte of out as an assumption.                *)
(* ------------------------------------------------------------------------- *)

(* the owned regions of two states that agree on the fields of the heap    *)
(* part, and have the same bit alloced of out, are the same                *)
let S2N_L972K_OWNED_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_l972k_fpl_hi_c conn) s s' /\
     (bit 0 (read (memory :> bytes8
        (word_add conn (word (s2n_connection__out + 36)))) s') <=>
      bit 0 (read (memory :> bytes8
        (word_add conn (word (s2n_connection__out + 36)))) s))
     ==> s2n_owned conn s' = s2n_owned conn s`,
  S2N_AGREE_LEAF_TAC [s2n_l972k_fpl_hi_c; s2n_fpl_hi_stuffer;
                      s2n_l972k_fpl_hi_stuffer_nf] [s2n_owned; s2n_fp_blk]
   []);;

(* the heap part holds at the final state iff it holds at the entry state, *)
(* when the states agree on its footprint and the bits of the flags byte   *)
(* of out that it reads are the same (the statement has both address forms *)
(* of the byte)                                                            *)
let S2N_L972K_HEAP_IFF_STMT =
 `!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_agree (s2n_l972k_fpl_heap_int cfg conn ms s) s s' /\
     (bit 0 (read (memory :> bytes8
        (word_add conn (word (s2n_connection__out + 36)))) s') <=>
      bit 0 (read (memory :> bytes8
        (word_add conn (word (s2n_connection__out + 36)))) s)) /\
     (bit 0 (read (memory :> bytes8
        (word_add (word_add conn (word s2n_connection__out)) (word 36))) s')
      <=>
      bit 0 (read (memory :> bytes8
        (word_add (word_add conn (word s2n_connection__out)) (word 36))) s))
     /\
     (bit 1 (read (memory :> bytes8
        (word_add conn (word (s2n_connection__out + 36)))) s') <=>
      bit 1 (read (memory :> bytes8
        (word_add conn (word (s2n_connection__out + 36)))) s)) /\
     (bit 1 (read (memory :> bytes8
        (word_add (word_add conn (word s2n_connection__out)) (word 36))) s')
      <=>
      bit 1 (read (memory :> bytes8
        (word_add (word_add conn (word s2n_connection__out)) (word 36))) s))
     /\
     ((read (memory :> bytes64 (word_add conn (word s2n_connection__out))) s =
       word 0 ==> ~bit 2 (read (memory :> bytes8
        (word_add (word_add conn (word s2n_connection__out)) (word 36)))
        s')) <=>
      (read (memory :> bytes64 (word_add conn (word s2n_connection__out))) s =
       word 0 ==> ~bit 2 (read (memory :> bytes8
        (word_add (word_add conn (word s2n_connection__out)) (word 36)))
        s)))
     ==> (s2n_int_heap pc cfg conn live h ms s' <=>
          s2n_int_heap pc cfg conn live h ms s)`;;
let l972k_hfl_ant = fst(dest_imp(snd(strip_forall S2N_L972K_HEAP_IFF_STMT)));;

let S2N_L972K_HEAP_IFF = prove(S2N_L972K_HEAP_IFF_STMT,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0` THEN
  DISCH_TAC THEN
  (SUBGOAL_THEN `s2n_owned (conn:int64) (s':armstate) = s2n_owned conn s`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_L972K_OWNED_EQ THEN
    UNDISCH_TAC l972k_hfl_ant THEN
    REWRITE_TAC[s2n_l972k_fpl_heap_int; LET_DEF; LET_END_DEF;
                S2N_AGREE_APPEND] THEN
    MESON_TAC[];
    ALL_TAC]) THEN
  UNDISCH_TAC l972k_hfl_ant THEN
  S2N_AGREE_BODY_TAC
   [s2n_l972k_fpl_heap_int; s2n_l972k_fpl_hi_c; s2n_l972k_fpl_hi_stuffer_nf;
    s2n_fpl_hi_stuffer; s2n_fpl_map; s2n_fpl_map_c; s2n_fpl_map_f]
   [s2n_int_heap; s2n_int_shape; s2n_int_blobs; ALL]
   [S2N_AGREE_DEFAULT_CERTS; S2N_FP_CERTS_AGREE; S2N_FP_MAP_ONLY_EQ;
    S2N_FP_FOREIGN_EQ; S2N_HEAP_PKEYS_AGREE_N]);;

(* the two address forms of the flags byte of out                          *)
let S2N_L972K_OUT_ADDR = prove
 (`!(conn:int64).
     word_add (word_add conn (word s2n_connection__out)) (word 36) =
     word_add conn (word (s2n_connection__out + 36))`,
  REWRITE_TAC[S2N_WORD_ADD_NEST]);;


(* the heap part transfers to a state that agrees on its footprint and has *)
(* the flags byte of out of s2n_l972k_oflags                               *)
let S2N_L972K_AGREE_HEAP_INT = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_agree (s2n_l972k_fpl_heap_int cfg conn ms s) s s' /\
     s2n_l972k_oflags conn s s' /\
     s2n_int_heap pc cfg conn live h ms s
     ==> s2n_int_heap pc cfg conn live h ms s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the clause of the tainted bit at s, from the invariant *)
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add conn (word s2n_connection__out)))
      (s:armstate) = word 0
    ==> ~bit 2 (read (memory :> bytes8
          (word_add (word_add conn (word s2n_connection__out)) (word 36)))
          s)`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_heap" th then
       MP_TAC(REWRITE_RULE[s2n_int_heap; s2n_int_blobs; ALL; LET_DEF;
                           LET_END_DEF] th) else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_l972k_oflags" th then
      MP_TAC(REWRITE_RULE[s2n_l972k_oflags; LET_DEF; LET_END_DEF] th)
      else NO_TAC) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
                `s:armstate`; `s':armstate`] S2N_L972K_HEAP_IFF) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[S2N_L972K_OUT_ADDR]) THEN
    REWRITE_TAC[S2N_L972K_OUT_ADDR] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]];
    DISCH_THEN(fun iff -> FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_int_heap" th then ACCEPT_TAC(EQ_MP (SYM iff) th)
      else NO_TAC))]);;

(* the templates of the call of s2n_finish_read that the tail reuses       *)
let l972k_reused = filter (fun (n,_,_) -> mem n
  ["ENV"; "CB"; "CFG_OK"; "CH"; "CHOICE"; "FRESH"; "SUITE"; "SCHEME"; "MAP";
   "HEAP"; "IO"]) hfrk_templates;;

(* ------------------------------------------------------------------------- *)
(* The transfer lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

(* the transfer lemma of a part whose agreement lemma is an equivalence or *)
(* an implication from the part at s, with hypotheses besides the          *)
(* agreement of the read set (they are hypotheses of the transfer lemma)   *)
let s2n_l972k_xf_build (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let (r,s,s') = xf_dest_agree agr in
  let (use_eq,q) = (match acon with
                      Comb(Comb(Const("=",_),_),rr) -> (true,rr)
                    | _ -> (false,last aants)) in
  let extras = filter (fun t -> not (xf_is_agree t) && not (t = q)) aants in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let zf = list_mk_icomb "s2n_ikh_zf" (zargs @ [w]) in
  let agw = list_mk_icomb "s2n_negw_agree" [w; s; s'] in
  let ant = list_mk_conj ([zf; agw] @ zants1 @ extras @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and agw_th = el 1 facts in
  let zca = ISPECL (zargs @ [w; r; s; s']) S2N_IKH_ZC_AGREE in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th agw_th)) in
  let ths = map (fun t -> if xf_is_agree t then ag_th
                          else xf_prove_from facts t) aants in
  let a_th = MP a (end_itlist CONJ ths) in
  let res = if use_eq then EQ_MP (SYM a_th) (last facts) else a_th in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;


(* the parts of s2n_l972k_kept1 with their agreement lemmas and templates  *)
let l972k_parts : (string * thm * string) list =
  (filter (fun (n,_,_) -> mem n
    ["s2n_srv_env"; "s2n_srv_cb"; "s2n_cfg_ok"; "s2n_int_sid"; "s2n_int_ch";
     "s2n_int_choice"; "s2n_int_fresh"; "s2n_int_suite"; "s2n_int_scheme";
     "s2n_int_map"; "s2n_srv_heap"; "s2n_srv_in_status"]) ikh_parts) @
  ["s2n_l972_int_bufs_keep", S2N_L972K_AGREE_BUFS4, "BUFS4";
   "s2n_srv_in_rel", S2N_AGREE_IN_REL, "PENDING_IN"];;

(* the transfer lemmas of the parts (with the one of the heap part), of    *)
(* the ties of the region of the callbacks and of the pending input, and   *)
(* the names of the parts that are not covered                             *)
let l972k_build_table (cp:term) (k:term) (sel:term)
    : (string * thm) list * thm option * thm * string list =
  let tpls = l972k_reused @ l972k_templates in
  let (ok,bad) = ikh_prove_all cp k sel tpls in
  let tbl = List.concat (map (fun (n,a,t) ->
      try [n, s2n_ikh_xf_build a (assoc t ok)] with Failure _ -> [])
    l972k_parts) in
  let tbl = ("s2n_int_heap",
             s2n_l972k_xf_build S2N_L972K_AGREE_HEAP_INT
               (assoc "HEAP_INT" ok)) :: tbl in
  let tie = (try Some(s2n_ikh_xf_build S2N_AGREE_TIE (assoc "IO" ok))
             with Failure _ -> None) in
  let pend = s2n_ikh_xf_build S2N_AGREE_PENDING_IN_EQ
               (assoc "PENDING_IN" ok) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) tbl then [] else [n ^ " (" ^ t ^ ")"]) l972k_parts) in
  (tbl, tie, pend, uncovered);;
