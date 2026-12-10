(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The tactics of the lift of s2n_tls13_client_finished_recv, the handler of *)
(* the client's Finished message, to the contract s2n_hs_recv_contract_rep   *)
(* with the message type 20 (the lemma is in                                 *)
(* s2n_contracts_discharged_hsfin.ml), from the assumed statement of the     *)
(* theorem strengthened with the state of the hash workspace and the flags   *)
(* of handshake.io (s2n_tls13_client_finished_recv_ws_spec.ml).              *)
(*                                                                           *)
(* The ghost values are read at the entry state as for the sender of the     *)
(* Finished message (s2n_hsl_finsend.ml, whose tactics for the facts of the  *)
(* hash states, the library and the blocks are used here); the body of the   *)
(* message pending is in handshake.io from the read cursor, and the          *)
(* footprint (s2n_hsl_finr_foot) says that the blob is not the hashes, that  *)
(* the bytes are those that the code reads and that the length is that of    *)
(* the body. After the handler: with a version other than TLS 1.3, or a      *)
(* length that is a multiple of 256, or if the digest group fails, the       *)
(* handler fails; otherwise the verify_data are the first bytes of the body, *)
(* the length of the body modulo 256 is that of the digest, the read cursor  *)
(* advances by it and the abstract machine has the Finished message of the   *)
(* client in flight (S2N_HSL_FINR_ABS).                                      *)
(*                                                                           *)
(* The contract also keeps what the driver needs after a receive handler     *)
(* (s2n_hsl_keepv conn s = kept): the cursors of header_in, buffer_in and    *)
(* `in`, the data pointer and the flags byte of `in`, the data pointer and   *)
(* the write cursor of handshake.io and the bytes of handshake.io up to the  *)
(* write cursor. All of them are outside the footprint of the theorem (it    *)
(* writes the read cursor and the flags of handshake.io): HSL_FINR_KEEPV_TAC *)
(* shows each as the same read and the bytes by the frame lemma              *)
(* (S2N_HSL_LIFT_KEEPV gives the equality of the lists).                     *)
(*                                                                           *)
(* The last conjunct of the success part is the position of the message in   *)
(* flight in the tables (s2n_srv_fl_pos: the relation of the trace and the   *)
(* event to the row of the handshake type at the number plus 1). It holds    *)
(* under the premise of the contract that the entry of the tables at the     *)
(* handshake type and the message number is a Finished message of the        *)
(* client in a handshake record (the dispatch of the driver has found it):   *)
(* the invariant alone does not say it, as the trace and the entries at the  *)
(* number of the change_cipher_spec entry and of the Finished entry of the   *)
(* row are related alike (the records of the client are not compared). The   *)
(* three words of the position are outside the footprint of the theorem      *)
(* (HSL_FINR_POSKEEP_TAC) and the relation advances by the event of the      *)
(* message (S2N_HSL_FINR_PROGRESS, S2N_HSL_FINR_POS, HSL_FINR_POS_TAC).      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_recv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_client_finished_recv_ws_spec.ml";;

(* the relation of the trace to the row advances by the Finished of the      *)
(* client at the entry that has it (the two rows of the scope: the           *)
(* handshake types 35 and 51)                                                *)

let S2N_HSL_FINR_PROGRESS = prove
 (`!(t:num) (mn:num) (tr:tls_ev list) (e:tls_ev).
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn tr /\
    tls13_sm_writer_gcc13_O2 (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
    tls13_sm_record_type_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
    (word 20:byte) = word(tls13_sm_message_type_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t))) /\
    tls_ev_event e = SOME (HandshakeEvent RecvFinished)
    ==> s2n_rel_progress 2 t (mn + 1) (APPEND tr [e])`,
  S2N_ENT_TYPES_TAC
   (fun t mn ->
     CONV_TAC S2N_ENT_CONV THEN
     REWRITE_TAC[s2n_ent_rel_th t mn; s2n_ent_rel_th t (mn + 1)] THEN
     CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
     REWRITE_TAC[] THEN
     TRY(STRIP_TAC THEN
         ASM_REWRITE_TAC[MAP_APPEND; MAP; S2N_ENT_NO_RCCS_APPEND;
                         S2N_ENT_NO_RCCS_SING;
                         TLS_SERVER_RECORD_EVENT_DISTINCT; COND_CLAUSES;
                         APPEND; CONS_11])));;

(* the same from the fields of the connection (the invariant s2n_srv_fields *)
(* and the premise of the contract): the state machine is that of TLS 1.3   *)
(* because the trace is not empty                                            *)

let S2N_HSL_FINR_POS = prove
 (`!(sm:num) (t:num) (mn:num) (tr:tls_ev list) (body:byte list).
     ~(tr = []) /\ s2n_rel_progress sm t mn tr /\
     (sm = 2 ==> (t = 35 \/ t = 51) /\ ~(tls13_handshake_gcc13_O2 t = []) /\
                 ODD(t DIV FULL_HANDSHAKE) /\ ODD(t DIV MIDDLEBOX_COMPAT) /\
                 mn < LENGTH(tls13_handshake_gcc13_O2 t)) /\
     tls13_sm_writer_gcc13_O2 (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
     tls13_sm_record_type_gcc13_O2
       (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
     (word 20:byte) = word(tls13_sm_message_type_gcc13_O2
       (EL mn (tls13_handshake_row_gcc13_O2 t))) /\
     LENGTH body < 2 EXP 24
     ==> s2n_rel_progress sm t (mn + 1)
           (APPEND tr [EvMsg T (tls_handshake (word 20,body))])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `sm = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    MP_TAC(SPECL [`t:num`; `mn:num`; `tr:tls_ev list`;
                  `EvMsg T (tls_handshake (word 20:byte,body))`]
                 S2N_HSL_FINR_PROGRESS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC ORELSE
      (MP_TAC(SPEC `body:byte list` TLS_EV_EVENT_CFINISHED) THEN
       ASM_REWRITE_TAC[tls_msg_finished]);
      DISCH_THEN ACCEPT_TAC];
    UNDISCH_TAC `s2n_rel_progress sm t mn tr` THEN
    ASM_REWRITE_TAC[s2n_rel_progress] THEN ASM_MESON_TAC[]]);;

(* the theorem of the handler, for the contract's variables *)

let hsl_finr_thm =
  SPECL [`conn:int64`; `actual:byte`; `sec:int64`; `cs:int64`; `prf:int32`;
         `hs:int64`; `fctx:int64`; `T`;
         `tls_transcript ((H:num->byte list->byte list) (val(prf:int32)))
            (tls_ev_msgs tr)`;
         `tctx:int64`;
         `fb:byte list`; `bdata:int64`; `rc:int32`; `wc:int32`;
         `fl8:byte`; `fips:byte`; `mds:num->int64`;
         `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
         `ra:int64`; `sp:int64`; `imp "__tls_get_addr":int64`;
         `imp "memset":int64`; `imp "EVP_MD_CTX_new":int64`;
         `imp "EVP_MD_CTX_free":int64`; `imp "EVP_DigestInit_ex":int64`;
         `imp "EVP_MD_CTX_md":int64`; `imp "EVP_DigestUpdate":int64`;
         `imp "EVP_MD_CTX_size":int64`; `imp "EVP_DigestFinal_ex":int64`;
         `imp "EVP_DigestFinalXOF":int64`; `imp "EVP_MD_CTX_copy_ex":int64`;
         `imp "memmove":int64`; `sk:num`; `ka:int64`; `kl:num`;
         `mdr:num->int64->num->byte list->bool`; `mo:num->K`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
        S2N_TLS13_CLIENT_FINISHED_RECV_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let HSL_FINR_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hs_recv_contract_rep] THEN
  MAP_EVERY X_GEN_TAC [`sp:int64`; `ra:int64`; `h:H`; `g:tls_ghost`;
                       `body:byte list`; `kept:(num list)#(byte list)`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri;
                              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                              tls_g_inp]) THEN
  REWRITE_TAC[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R;
              tls_g_rest; tls_g_S; tls_g_inp] THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

let HSL_FINR_GHOST_TAC =
  GHOST_INTRO_TAC `actual:byte`
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__actual_protocol_version)))` THEN
  GHOST_INTRO_TAC `sec:int64`
   `read (memory :> bytes64
          (word_add conn (word s2n_connection__secure)))` THEN
  GHOST_INTRO_TAC `cs:int64`
   `read (memory :> bytes64 (word_add sec
      (word s2n_crypto_parameters__cipher_suite)))` THEN
  GHOST_INTRO_TAC `prf:int32`
   `read (memory :> bytes32
          (word_add cs (word s2n_cipher_suite__prf_alg)))` THEN
  GHOST_INTRO_TAC `hs:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake__hashes)))` THEN
  GHOST_INTRO_TAC `tctx:int64`
   `read (memory :> bytes64 (word_add hs
      (word(s2n_handshake_hashes__hash_workspace +
            s2n_hash_state__digest__high_level__evp__ctx))))` THEN
  GHOST_INTRO_TAC `fctx:int64`
   `read (memory :> bytes64
          (word_add hs (word(56 * (val(prf:int32) - 1) + 32))))` THEN
  GHOST_INTRO_TAC `fb:byte list`
   `read (memory :> bytelist (word_add conn
      (word s2n_connection__handshake__client_finished),
      EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2))` THEN
  GHOST_INTRO_TAC `bdata:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake__io__blob__data)))` THEN
  GHOST_INTRO_TAC `bsize:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__blob__size)))` THEN
  GHOST_INTRO_TAC `rc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__read_cursor)))` THEN
  GHOST_INTRO_TAC `wc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor)))` THEN
  GHOST_INTRO_TAC `fl8:byte`
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__handshake__io__growable)))` THEN
  GHOST_INTRO_TAC `fips:byte`
   `read (memory :> bytes8 (word(pc + data_s2n_fips_mode_enabled)))` THEN
  GHOST_INTRO_TAC `m:num` `read (memory :> bytes(ka,kl))`;;

(* the facts of the precondition at the state s *)

let HSL_FINR_PRE_FACTS_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_inv_pend_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[S2N_HSL_PEND_SPLIT; tls_g_fl; tls_g_tr;
        tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
        tls_g_inp] th) else NO_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `fl:tls_ev list = []`)) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hsl_rest" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in;
                                   s2n_srv_heap] th) else NO_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_io_body") (fun th ->
   hsl_with_asms
    [`read (memory :> bytes32 (word_add conn (word 1896))) s = rc`;
     `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`]
    (fun [g1; g2] ->
      STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (REWRITE_RULE[g1; g2]
          (REWRITE_RULE[s2n_srv_io_body; LET_DEF; LET_END_DEF] th))))) THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_hio_ok") (fun th ->
    let th' = REWRITE_RULE[s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] th in
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
     (fun g1 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
     (fun g2 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes8 (word_add conn (word 1908))) s = fl8`)
     (fun g3 -> STRIP_ASSUME_TAC (REWRITE_RULE[g1;g2;g3] th'))))) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th)) THEN
  hsl_with_asm (hsl_is_app "allocator_model") (fun th ->
    hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      STRIP_ASSUME_TAC(MP (SPECL [`h:H`; `s:armstate`]
        (CONJUNCT1(REWRITE_RULE[allocator_model] th))) hr))) THEN
  hsl_with_asm hsl_is_all_live_blocks (fun allth ->
   hsl_with_asm (hsl_is_mem_of hsl_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsl_bdata_v) (fun memb ->
     let cf = hsl_blockfacts allth memc (lhand(concl memc)) in
     let bf = hsl_blockfacts allth memb (lhand(concl memb)) in
     MAP_EVERY STRIP_ASSUME_TAC [cf; bf]))) THEN
  SUBGOAL_THEN `~((conn:int64,4280) = (bdata:int64,val(bsize:int32)))`
   ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN
    FIRST_ASSUM(fun th -> if concl th = `~(bdata:int64 = conn)` then
                  MP_TAC th else NO_TAC) THEN MESON_TAC[];
    ALL_TAC] THEN
  hsl_with_asm hsl_is_pairwise_nov (fun pw ->
   hsl_with_asm (hsl_is_mem_of hsl_conn_v) (fun memc ->
   hsl_with_asm (hsl_is_mem_of hsl_bdata_v) (fun memb ->
   hsl_with_asm (fun th -> is_neg (concl th) && is_eq(rand(concl th)) &&
                            is_pair(lhand(rand(concl th)))) (fun neq ->
     ASSUME_TAC (MATCH_MP S2N_HSL_PAIRWISE_NONOV
       (CONJ pw (CONJ memc (CONJ memb neq)))))))) THEN
  W(fun (asl,_) ->
    let alls = filter hsl_is_all_nov_regions (map snd asl) in
    let exc = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_conn_v th) asl)
    and exb = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_bdata_v th)
                       asl) in
    MAP_EVERY (fun a -> MAP_EVERY (fun ex ->
      ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex a)))
      [exc; exb]) alls);;

let hsl_finr_ghost_tms =
  [`read (memory :> bytes64 (word_add conn (word 176))) s = sec`;
   `read (memory :> bytes64 (word_add sec (word 0))) s = cs`;
   `read (memory :> bytes32 (word_add cs (word 96))) s = prf`;
   `read (memory :> bytes64 (word_add conn (word 1912))) s = hs`;
   `read (memory :> bytes64 (word_add hs (word (440 + 32)))) s = tctx`;
   `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`;
   `read (memory :> bytes32 (word_add conn (word 1896))) s = rc`;
   `read (memory :> bytes (ka,kl)) s = m`];;

let HSL_FINR_PRE_FACTS2_TAC =
  (* the hash function of the primitives, the trace up to the ServerHello *)
  SUBGOAL_THEN `tls_p_H (P:tls_prims) = (H:tls_hashf)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_prims_of; tls_p_H]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "tls_srv_next_event" th then
      STRIP_ASSUME_TAC(MATCH_MP TLS_NEXT_RECVFIN_FACTS th) else NO_TAC) THEN
  SUBGOAL_THEN `~(tr:tls_ev list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `~(tls_ev_msgs tr = [])` then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_ev_msgs];
    ALL_TAC] THEN
  (* the foot: the suite, the library state, the body, the blob *)
  hsl_with_asms hsl_finr_ghost_tms (fun gs ->
   hsl_with_asm (hsl_is_app "s2n_hsl_finr_foot") (fun th ->
     STRIP_ASSUME_TAC(REWRITE_RULE (gs @ [ALL])
       (REWRITE_RULE[s2n_hsl_finr_foot; s2n_hsl_suite_ok; LET_DEF;
                     LET_END_DEF] th)))) THEN
  (* the core of the internal part *)
  hsl_with_asm (hsl_is_app "s2n_hsl_int_core_nohio") (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_ri;
       tls_g_rest; tls_g_inp; tls_g_S; tls_g_fl; tls_g_ss; tls_g_ro; tls_g_R;
       APPEND_NIL] th)) THEN
  (* the library: the digest contracts, the slots of the data *)
  hsl_with_asm (hsl_is_app "s2n_lib_prims") (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_lib_digest]
      (CONJUNCT1(REWRITE_RULE[s2n_lib_prims] th)))) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (MATCH_MP S2N_HSL_ENV_GOT_FIN th)));;

let HSL_FINR_PRE_FACTS5_TAC =
  (* the stuffer at s: the cursors in order *)
  hsl_with_asm (hsl_is_app "s2n_int_stuffer") (fun th ->
    hsl_with_asms
     [`read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s = rc`;
      `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s = wc`;
      `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s = bsize`;
      `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s = bdata`;
      `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s = fl8`]
     (fun ghs ->
       STRIP_ASSUME_TAC(REWRITE_RULE ghs (hsl_norm_stuffer_rule th))));;

let HSL_FINR_PRE_FACTS6_TAC =
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [hsl_with_asms
     [`val(read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s) <=
       val(bsize:int32)`;
      `val(wc:int32) <=
       val(read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s)`]
     (fun [a;b] -> MP_TAC a THEN MP_TAC b THEN ARITH_TAC);
    ALL_TAC] THEN
  (* FIPS mode is off *)
  hsl_with_asms
   [`read (memory :> bytes8 (word (pc + 1147217))) s = word 0`;
    `read (memory :> bytes8 (word (pc + 1147217))) s = fips`]
   (fun [a;b] -> ASSUME_TAC(TRANS (SYM b) a)) THEN
  (* the digest lengths of the tables agree *)
  hsl_with_asms
   [`HL (val(prf:int32)) = tls_suite_hl (s2n_conn_suite conn s)`;
    `EL (val(prf:int32)) s2n_hash_digest_sizes_gcc13_O2 =
     tls_suite_hl (s2n_conn_suite conn s)`]
   (fun [a;b] -> ASSUME_TAC(TRANS a (SYM b)));;

let HSL_FINR_SEC_TAC =
  SUBGOAL_THEN `~((conn:int64,4280) = (sec:int64,952))` ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  hsl_with_asm hsl_is_pairwise_nov (fun pw ->
   hsl_with_asms [`MEM (conn:int64,4280) (live (h:H))`;
                  `MEM (sec:int64,952) (live (h:H))`;
                  `~((conn:int64,4280) = (sec:int64,952))`]
    (fun [memc; mems; nn] ->
      ASSUME_TAC(MATCH_MP S2N_HSL_PAIRWISE_NONOV
                  (CONJ pw (CONJ memc (CONJ mems nn))))));;

let HSL_FINR_ANT_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN
  HSL_FINR_PRE_FACTS_TAC THEN HSL_FINR_PRE_FACTS2_TAC THEN
  HSL_FIN_PRE_FACTS3_TAC THEN HSL_FIN_PRE_FACTS4_TAC THEN HSL_FINR_SEC_TAC THEN
  HSL_FINR_PRE_FACTS5_TAC THEN HSL_FINR_PRE_FACTS6_TAC THEN
  HSL_FIN_NORM_TAC THEN
  CONJ_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [HSL_FIN_ATOM_TAC; HSL_FIN_FIPS_TAC THEN NO_TAC;
         HSL_FIN_NORMEQ_TAC];;

(* the state s' after the handler *)

let HSL_FINR_AFTER_FACTS_TAC =
  (* the stack window of the theorem is inside that of the contract *)
  SUBGOAL_THEN
   `contained (word_sub (sp:int64) (word (sk + 1280)),sk + 1280)
              (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [UNDISCH_TAC `1280 <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(sp:int64)` THEN ARITH_TAC];
    ALL_TAC] THEN
  (* the workspace and the fields of handshake.io are inside blocks *)
  SUBGOAL_THEN `contained (word_add (hs:int64) (word 440),24) (hs,496)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_add (conn:int64) (word 1896),4) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_add (conn:int64) (word 1908),1) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC];;

let HSL_FINR_AFTER_FACTS2_TAC =
  MAP_EVERY (fun (x,blk) ->
    SUBGOAL_THEN (hsl_ex_contained_tm x `(live:H->(int64#num)list) h`)
      ASSUME_TAC THENL
     [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC blk THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (hsl_ex_contained_tm x `regions:(int64#num)list`)
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [x; blk; `regions:(int64#num)list`]
                    S2N_HSL_EX_CONTAINED_SUB) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC])
   [`(word_add (hs:int64) (word 440),24)`, `(hs:int64,496)`;
    `(word_add (conn:int64) (word 1896),4)`, `(conn:int64,4280)`;
    `(word_add (conn:int64) (word 1908),1)`, `(conn:int64,4280)`] THEN
  W(fun (asl,_) ->
    let w = hsl_blind2_w_of asl in
    let tm = subst [w,`Wv:(int64#num)list`] hsl_win_template in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      FIRST [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
             DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

let HSL_FINR_AFTER_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  HSL_FINR_PRE_FACTS_TAC THEN HSL_FINR_PRE_FACTS2_TAC THEN
  HSL_FIN_PRE_FACTS3_TAC THEN HSL_FIN_PRE_FACTS4_TAC THEN HSL_FINR_SEC_TAC THEN
  HSL_FINR_PRE_FACTS5_TAC THEN HSL_FINR_PRE_FACTS6_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "COND" (concl th) || hsl_is_app "MAYCHANGE" th then
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th else th) THEN
  HSL_FINR_AFTER_FACTS_TAC THEN HSL_FINR_AFTER_FACTS2_TAC THEN
  ASM_CASES_TAC `actual = word 34:byte`;;

let hsl_wlistRA =
  `[word_sub (sp:int64) (word (sk + 1280)),sk + 1280; tlsb:int64,36]`;;

let hsl_wlistRB =
  `[word_sub (sp:int64) (word (sk + 1280)),sk + 1280;
    word_add (conn:int64) (word 1896),4;
    word_add (conn:int64) (word 1908),1;
    word_add (hs:int64) (word 440),24;
    ka:int64,kl; tlsb:int64,36]`;;

(* not the version of TLS 1.3 *)

let HSL_FINR_CASENOT34_TAC =
  HSL_FIN_CASENOT34_TAC THEN HSL_FIN_FAIL_K_TAC 1280 hsl_wlistRA;;

(* the version of TLS 1.3 and a length that is a multiple of 256: the error *)

let HSL_FINR_CASELEN0_TAC =
  FIRST_X_ASSUM(fun case -> if concl case = `actual = word 34:byte` then
    RULE_ASSUM_TAC(fun th ->
      if has_const_named "COND" (concl th) &&
         vfree_in `actual:byte` (concl th) then REWRITE_RULE[case] th
      else th) THEN ASSUME_TAC case else NO_TAC) THEN
  FIRST_X_ASSUM(fun case ->
    if concl case = `word_and (word_sub wc rc) (word 255) = word 0:int32`
    then RULE_ASSUM_TAC(fun th ->
      if has_const_named "COND" (concl th) &&
         vfree_in `rc:int32` (concl th) then REWRITE_RULE[case] th
      else th) THEN ASSUME_TAC case else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && hsl_is_app "X0" th &&
       not(has_const_named "tls_hmac" (concl th))
    then STRIP_ASSUME_TAC th else NO_TAC) THEN
  HSL_FIN_FAIL_K_TAC 1280 hsl_wlistRA;;

(* the version of TLS 1.3 and a length that is not: the digest state m' *)

let HSL_FINR_CASELEN_TAC =
  FIRST_X_ASSUM(fun case -> if concl case = `actual = word 34:byte` then
    RULE_ASSUM_TAC(fun th ->
      if has_const_named "COND" (concl th) &&
         vfree_in `actual:byte` (concl th) then REWRITE_RULE[case] th
      else th) THEN ASSUME_TAC case else NO_TAC) THEN
  FIRST_X_ASSUM(fun case ->
    if concl case = `~(word_and (word_sub wc rc) (word 255) = word 0:int32)`
    then RULE_ASSUM_TAC(fun th ->
      if has_const_named "COND" (concl th) &&
         vfree_in `rc:int32` (concl th) then REWRITE_RULE[case] th
      else th) THEN ASSUME_TAC case else NO_TAC) THEN
  HSL_FIN_HL_REWRITE_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && has_const_named "tls_hmac" (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC);;

(* the length of the body from the cursors *)

let HSL_FINR_LEN_TAC =
  (* the cursors as words *)
  hsl_with_asms
   [`read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s =
     word (val(rc:int32) + LENGTH(body:byte list))`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s = wc`]
   (fun [a; b] ->
     SUBGOAL_THEN `word_sub (wc:int32) rc = word(LENGTH(body:byte list))`
       ASSUME_TAC THENL
      [SUBGOAL_THEN `(wc:int32) = word(val(rc:int32) + LENGTH(body:byte list))`
         SUBST1_TAC THENL [ACCEPT_TAC(TRANS (SYM b) a); ALL_TAC] THEN
       REWRITE_TAC[WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE;
       ALL_TAC]);;

let HSL_FINR_SUCC1_TAC =
  (* the value of the length *)
  SUBGOAL_THEN `val(word(LENGTH(body:byte list)):int32) = LENGTH body`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `LENGTH(body:byte list) < 2 EXP 24` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  hsl_with_asms
   [`word_sub (wc:int32) rc = word(LENGTH(body:byte list))`;
    `val(word(LENGTH(body:byte list)):int32) = LENGTH body`;
    `val(word_and (word_sub (wc:int32) rc) (word 255)) =
     tls_suite_hl (s2n_conn_suite conn s)`]
   (fun [fs; fv; s4] ->
     ASSUME_TAC(REWRITE_RULE[fs; S2N_HSL_LEN8; fv] s4)) THEN
  (* the digest length is at most the length of the body *)
  SUBGOAL_THEN `tls_suite_hl (s2n_conn_suite conn s) <= LENGTH(body:byte list)`
    ASSUME_TAC THENL
   [hsl_with_asm (fun th -> concl th =
      `LENGTH(body:byte list) MOD 256 = tls_suite_hl (s2n_conn_suite conn s)`)
      (fun th -> ONCE_REWRITE_TAC[GSYM th] THEN
                 MATCH_ACCEPT_TAC(ARITH_RULE `m MOD 256 <= m`));
    ALL_TAC] THEN
  (* the difference of the cursors *)
  SUBGOAL_THEN `val(wc:int32) - val(rc:int32) = LENGTH(body:byte list)`
    ASSUME_TAC THENL
   [hsl_with_asms
     [`word_sub (wc:int32) rc = word(LENGTH(body:byte list))`;
      `val(word(LENGTH(body:byte list)):int32) = LENGTH body`;
      `val(rc:int32) <= val(wc:int32)`]
     (fun [fs; fv; le] ->
       MP_TAC(ISPECL [`wc:int32`; `rc:int32`] VAL_WORD_SUB_CASES) THEN
       ASM_REWRITE_TAC[fs; fv; le] THEN DISCH_THEN(ACCEPT_TAC o SYM));
    ALL_TAC];;

let HSL_FINR_KEEP_PROOF kth a =
  MP_TAC(SPECL [hsl_wlistRB; a; `s:armstate`; `s':armstate`] kth) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if concl th = hsl_regs_frame_tm hsl_wlistRB
                            then ACCEPT_TAC th else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let HSL_FINR_KEEP_BYTELIST_PROOF a k =
  MP_TAC(SPECL [hsl_wlistRB; a; k; `s:armstate`; `s':armstate`]
               S2N_HSL_FRAME_BYTELIST) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if concl th = hsl_regs_frame_tm hsl_wlistRB
                            then ACCEPT_TAC th else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let HSL_FINR_KEEPS_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
    read (memory :> bytes64 (word_add conn (word 1872))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k64 `word_add (conn:int64) (word 1872)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s' =
    read (memory :> bytes32 (word_add conn (word 1880))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1880)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1884))) s' =
    read (memory :> bytes32 (word_add conn (word 1884))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1884)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1888))) s' =
    read (memory :> bytes8 (word_add conn (word 1888))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1888)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s' =
    read (memory :> bytes32 (word_add conn (word 1900))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1900)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s' =
    read (memory :> bytes32 (word_add conn (word 1904))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1904)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist
           (word_add (bdata:int64) (word (val(rc:int32))),
            tls_suite_hl (s2n_conn_suite conn s))) s' =
    read (memory :> bytelist
           (word_add bdata (word (val rc)),
            tls_suite_hl (s2n_conn_suite conn s))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_BYTELIST_PROOF
      `word_add (bdata:int64) (word (val(rc:int32)))`
      `tls_suite_hl (s2n_conn_suite conn s)`;
    ALL_TAC];;

(* What the receiver keeps (s2n_hsl_keepv): the lists at s' and s are equal  *)
(* when the fields (the cursors of header_in, buffer_in and `in`, the data   *)
(* pointer and the flags byte of `in`, the data pointer and the write cursor *)
(* of handshake.io) are the same reads and the bytes of handshake.io from 0  *)
(* to its write cursor (hdata and hwc are the values at s) are the same.     *)

let S2N_HSL_LIFT_KEEPV = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (hdata:int64) (hwc:int32).
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s = hdata /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__write_cursor))) s = hwc /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__header_in__write_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__header_in__write_cursor))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__buffer_in__read_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__buffer_in__read_cursor))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__buffer_in__write_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__buffer_in__write_cursor))) s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__in__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__in__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in__read_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in__read_cursor))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in__write_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__in__write_cursor))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__in__alloced))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__in__alloced))) s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__write_cursor))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__write_cursor))) s /\
     read (memory :> bytelist(hdata,val hwc)) s' =
     read (memory :> bytelist(hdata,val hwc)) s
     ==> s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_keepv; LET_DEF; LET_END_DEF; PAIR_EQ; CONS_11;
              VAL_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HSL_FINR_KEEPV_TAC =
  SUBGOAL_THEN `s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `bdata:int64`;
                  `wc:int32`] S2N_HSL_LIFT_KEEPV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             HSL_KEEP_FIELD_TAC HSL_FINR_KEEP_PROOF;
             HSL_FINR_KEEP_BYTELIST_PROOF `bdata:int64` `val(wc:int32)`];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the conjunct s2n_hsl_keepv conn s' = kept of the postcondition            *)

let HSL_KEEPV_CLOSE_TAC =
  hsl_with_asm (hsl_asm_is `s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s`)
   (fun a ->
     hsl_with_asm (hsl_asm_is `s2n_hsl_keepv conn s = kept`)
       (fun b -> ACCEPT_TAC(TRANS a b)));;

let HSL_FINR_CFIN_TAC =
  (* the suite that the connection stores is that of the ServerHello *)
  hsl_with_asms [`s2n_int_choice cfg conn (tls_ev_msgs tr) s`;
                 `tls_sent_sh (tls_ev_msgs tr)`]
   (fun [ch; sent] ->
     ASSUME_TAC(MATCH_MP S2N_HSL_CONN_SUITE_MS (CONJ sent ch))) THEN
  (* the finished key of the client *)
  SUBGOAL_THEN
   `(fb:byte list) =
    tls_finished_key (H:tls_hashf) (tls_ms_suite (tls_ev_msgs tr))
      (tls_c_hs_secret H (tls_ms_suite (tls_ev_msgs tr)) ss
         (tls_sh_prefix (tls_ev_msgs tr)))` ASSUME_TAC THENL
   [hsl_with_asms
     [`s2n_int_secrets P conn ss (tls_ev_msgs tr) s`;
      `tls_sent_sh (tls_ev_msgs tr)`;
      `s2n_conn_suite conn s = tls_ms_suite (tls_ev_msgs tr)`;
      `tls_p_H (P:tls_prims) = (H:tls_hashf)`;
      `read (memory :> bytelist (word_add conn (word 1977),
         tls_suite_hl (s2n_conn_suite conn s))) s = fb`]
     (fun [sec; sent; cse; tp; gfb] ->
       let sfin = REWRITE_RULE[tp] (MATCH_MP S2N_HSL_SECRETS_CFIN
                                      (CONJ sec sent)) in
       let gfb' = REWRITE_RULE[cse] gfb in
       ACCEPT_TAC(TRANS (SYM gfb') sfin));
    ALL_TAC] THEN
  (* the first bytes of the body *)
  SUBGOAL_THEN
   `read (memory :> bytelist
            (word_add (bdata:int64) (word (val(rc:int32))),
             tls_suite_hl (s2n_conn_suite conn s))) s =
    SUB_LIST(0,tls_suite_hl (s2n_conn_suite conn s)) (body:byte list)`
    ASSUME_TAC THENL
   [hsl_with_asms
     [`read (memory :> bytelist
         (word_add (bdata:int64) (word (val(rc:int32))),
          LENGTH(body:byte list))) s = body`;
      `tls_suite_hl (s2n_conn_suite conn s) <= LENGTH(body:byte list)`]
     (fun [bd; hle] ->
       ACCEPT_TAC(MATCH_MP S2N_HSL_BYTELIST_PREFIX (CONJ bd hle)));
    ALL_TAC] THEN
  (* the verify_data of the client *)
  SUBGOAL_THEN
   `SUB_LIST(0,tls_suite_hl (tls_ms_suite (tls_ev_msgs tr))) (body:byte list) =
    tls_verify_data (tls_p_H (P:tls_prims)) (tls_ms_suite (tls_ev_msgs tr))
      (tls_c_hs_secret (tls_p_H P) (tls_ms_suite (tls_ev_msgs tr)) ss
         (tls_sh_prefix (tls_ev_msgs tr))) (tls_ev_msgs tr)` ASSUME_TAC THENL
   [hsl_with_asms
     [`val(prf:int32) = tls_suite_prf (s2n_conn_suite conn s)`;
      `s2n_conn_suite conn s = tls_ms_suite (tls_ev_msgs tr)`;
      `(fb:byte list) =
       tls_finished_key (H:tls_hashf) (tls_ms_suite (tls_ev_msgs tr))
         (tls_c_hs_secret H (tls_ms_suite (tls_ev_msgs tr)) ss
            (tls_sh_prefix (tls_ev_msgs tr)))`;
      `read (memory :> bytelist
         (word_add (bdata:int64) (word (val(rc:int32))),
          tls_suite_hl (s2n_conn_suite conn s))) s' =
       read (memory :> bytelist
         (word_add bdata (word (val rc)),
          tls_suite_hl (s2n_conn_suite conn s))) s`;
      `read (memory :> bytelist
         (word_add (bdata:int64) (word (val(rc:int32))),
          tls_suite_hl (s2n_conn_suite conn s))) s =
       SUB_LIST(0,tls_suite_hl (s2n_conn_suite conn s)) (body:byte list)`;
      `read (memory :> bytelist
         (word_add (bdata:int64) (word (val(rc:int32))),
          tls_suite_hl (s2n_conn_suite conn s))) s' =
       tls_finished
        (tls_hmac (s2n_hmac_hash_gcc13_O2 (H:tls_hashf) (val(prf:int32)))
           (s2n_hmac_block_gcc13_O2 (val prf)) (fb:byte list)
           (H (val prf) (tls_transcript (H (val prf)) (tls_ev_msgs tr))))`;
      `tls_p_H (P:tls_prims) = (H:tls_hashf)`]
     (fun [pe; cse; fbe; kv; pre; s5; tp] ->
       let th = SPEC `tls_ev_msgs tr` (MATCH_MP S2N_HSL_FIN_BODY
         (CONJ (REWRITE_RULE[cse] pe) fbe)) in
       (* SUB_LIST(0,hl) body = bytes at s = bytes at s' = vd *)
       let e1 = TRANS (SYM pre) (TRANS (SYM kv) s5) in
       let e2 = TRANS e1 th in
       REWRITE_TAC[tp] THEN ACCEPT_TAC(REWRITE_RULE[cse] e2));
    ALL_TAC];;

let HSL_FINR_REST_TAC =
  hsl_with_asms
   [`val(prf:int32) = tls_suite_prf (s2n_conn_suite conn s)`;
    `read (memory :> bytes (ka,kl)) s' = m'`]
   (fun [a10; qa] ->
     SUBGOAL_THEN hsl_fin_rel_tm ASSUME_TAC THENL
      [REWRITE_TAC[s2n_hsl_digest_rel; GSYM a10; qa] THEN ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_blind2") (fun bth ->
   hsl_with_asm hsl_is_agree (fun ag ->
    hsl_with_asm (fun th -> concl th = hsl_fin_rel_tm) (fun rel ->
     hsl_with_asms [`tls_prefix_len (tls_ev_msgs tr)`;
                    `tls_sent_sh (tls_ev_msgs tr)`] (fun [pl; sent] ->
      let old = CONV_RULE(DEPTH_CONV BETA_CONV)
        (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind2] bth))
            (CONJ ag rel)) in
      let nh = REWRITE_RULE[tls_msg_finished]
                 (SPEC `body:byte list` TLS_NONHELLO_FINISHED)
      and nc = REWRITE_RULE[tls_msg_finished]
                 (SPEC `body:byte list` TLS_NONCERT_FINISHED) in
      REWRITE_TAC[MATCH_MP S2N_HSL_REST_RECV
                    (CONJ nh (CONJ pl (CONJ sent nc)))] THEN
      ACCEPT_TAC old))));;

let HSL_FINR_STUFFER_TAC =
  (* the values of the new read cursor *)
  SUBGOAL_THEN
   `val(word_add (rc:int32) (word_and (word_sub (wc:int32) rc) (word 255))) =
    val rc + tls_suite_hl (s2n_conn_suite conn s)` ASSUME_TAC THENL
   [hsl_with_asms
     [`val(word_and (word_sub (wc:int32) (rc:int32)) (word 255)) =
       tls_suite_hl (s2n_conn_suite conn s)`;
      `val(wc:int32) - val(rc:int32) = LENGTH(body:byte list)`;
      `tls_suite_hl (s2n_conn_suite conn s) <= LENGTH(body:byte list)`;
      `val(rc:int32) <= val(wc:int32)`]
     (fun [s4; df; hle; rcle] ->
       REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32; s4] THEN
       MATCH_MP_TAC MOD_LT THEN
       MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
       REWRITE_TAC[DIMINDEX_32] THEN
       MP_TAC df THEN MP_TAC hle THEN MP_TAC rcle THEN ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `bit 0 (word_or (fl8:byte) (word 4)) <=> bit 0 fl8`
    ASSUME_TAC THENL [MATCH_ACCEPT_TAC S2N_HSL_BIT0_OR4; ALL_TAC] THEN
  (* the stuffer at s *)
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
    hsl_with_asms
     [`read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s = rc`;
      `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s = wc`;
      `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s = bsize`;
      `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s = bdata`;
      `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s = fl8`]
     (fun ghs -> STRIP_ASSUME_TAC(REWRITE_RULE ghs
                   (hsl_norm_stuffer_rule th)))
    else NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  hsl_with_asms
   [`read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s' =
     word_add rc (word_and (word_sub wc rc) (word 255))`;
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`;
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s = bdata`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s' =
     read (memory :> bytes32 (word_add conn (word 1880))) s`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s = bsize`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s' =
     read (memory :> bytes32 (word_add conn (word 1900))) s`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s = wc`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s' =
     read (memory :> bytes32 (word_add conn (word 1904))) s`;
    `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
     word_or fl8 (word 4)`;
    `val(word_add (rc:int32) (word_and (word_sub (wc:int32) rc) (word 255))) =
     val rc + tls_suite_hl (s2n_conn_suite conn s)`;
    `bit 0 (word_or (fl8:byte) (word 4)) <=> bit 0 fl8`;
    `val(wc:int32) - val(rc:int32) = LENGTH(body:byte list)`;
    `tls_suite_hl (s2n_conn_suite conn s) <= LENGTH(body:byte list)`;
    `val(rc:int32) <= val(wc:int32)`;
    `val(read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s) <=
     val(bsize:int32)`;
    `val(wc:int32) <=
     val(read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s)`;
    `bit 0 (fl8:byte) ==> bdata:int64 = word 0 \/
       MEM (bdata,val(bsize:int32)) ((live:H->(int64#num)list) h)`]
   (fun [rcn; kd; gd; ks; gs; kw; gw; kh; fl'; v; b0; df; hle; rcle; h1; h2;
         old] ->
     REWRITE_TAC[rcn; kd; gd; ks; gs; kw; gw; kh; fl'; v; b0] THEN
     REPEAT CONJ_TAC THENL
      [MP_TAC df THEN MP_TAC hle THEN MP_TAC rcle THEN ARITH_TAC;
       ACCEPT_TAC h2;
       ACCEPT_TAC h1;
       ACCEPT_TAC old]);;

let HSL_FINR_ABS_TAC =
  MATCH_MP_TAC S2N_HSL_FINR_ABS THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `st:tls_server_state` THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HSL_CFIN_OK THEN
    hsl_with_asms
     [`s2n_conn_suite conn s = tls_ms_suite (tls_ev_msgs tr)`;
      `tls_suite_hl (s2n_conn_suite conn s) <= LENGTH(body:byte list)`;
      `LENGTH(body:byte list) MOD 256 =
       tls_suite_hl (s2n_conn_suite conn s)`;
      `SUB_LIST(0,tls_suite_hl (tls_ms_suite (tls_ev_msgs tr)))
         (body:byte list) =
       tls_verify_data (tls_p_H (P:tls_prims))
         (tls_ms_suite (tls_ev_msgs tr))
         (tls_c_hs_secret (tls_p_H P) (tls_ms_suite (tls_ev_msgs tr)) ss
            (tls_sh_prefix (tls_ev_msgs tr))) (tls_ev_msgs tr)`]
     (fun [cse; hle; hl; vd] ->
       REPEAT CONJ_TAC THENL
        [ACCEPT_TAC(REWRITE_RULE[cse] hle);
         ACCEPT_TAC(REWRITE_RULE[cse] hl);
         ACCEPT_TAC vd])];;

(* the state machine, the handshake type and the message number are the     *)
(* same reads at s' as at s (outside the footprint of the theorem)           *)

let HSL_FINR_POSKEEP_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s' =
    read (memory :> bytes32 (word_add conn (word 2028))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2028)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s' =
    read (memory :> bytes32 (word_add conn (word 2032))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2032)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s' =
    read (memory :> bytes32 (word_add conn (word 2060))) s` ASSUME_TAC THENL
   [HSL_FINR_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2060)`;
    ALL_TAC];;

(* the conjunct s2n_srv_fl_pos of the postcondition: the position at s' is   *)
(* that at s, where the fields of the invariant (s2n_srv_fields_in) and the  *)
(* premise of the contract on the entry of the tables give the relation      *)

let HSL_FINR_POS_TAC =
  REWRITE_TAC[s2n_srv_fl_pos; s2n_srv_fl_nc; LET_DEF; LET_END_DEF;
              NOT_CONS_NIL] THEN
  hsl_with_asms
   [`read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s' =
     read (memory :> bytes32 (word_add conn (word 2028))) s`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s' =
     read (memory :> bytes32 (word_add conn (word 2032))) s`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s' =
     read (memory :> bytes32 (word_add conn (word 2060))) s`;
    `~(tr:tls_ev list = [])`;
    `LENGTH(body:byte list) < 2 EXP 24`]
   (fun [k28; k32; k60; ntr; lenb] ->
    REWRITE_TAC[k28; k32; k60] THEN
    hsl_with_asm (hsl_is_app "s2n_srv_fields_in") (fun fi ->
    hsl_with_asm (fun th -> has_const_named "LET" (concl th) &&
        has_const_named "tls13_sm_writer_gcc13_O2" (concl th)) (fun pr ->
      let fis = CONJUNCTS(REWRITE_RULE[s2n_srv_fields_in; LET_DEF;
                  LET_END_DEF; tls_g_tr] fi) in
      let prs = CONJUNCTS(REWRITE_RULE[LET_DEF; LET_END_DEF] pr) in
      let prog = find (fun th -> has_const_named "s2n_rel_progress"
                         (concl th) && not(is_imp(concl th))) fis in
      let smimp = find (fun th -> is_imp(concl th) &&
                          has_const_named "LENGTH" (concl th)) fis in
      let [sm; t; mn; _] = snd(strip_comb(concl prog)) in
      let [wr; rt; mtt] = prs in
      ACCEPT_TAC(MP (ISPECL [sm; t; mn; `tr:tls_ev list`;
                             `body:byte list`] S2N_HSL_FINR_POS)
        (end_itlist CONJ [ntr; prog; smimp; wr; rt; mtt; lenb])))));;

let HSL_FINR_SUCC_TAC =
  HSL_FIN_KEEP_TAC hsl_wlistRB THEN HSL_FIN_HEAP_TAC THEN
  HSL_FINR_LEN_TAC THEN HSL_FINR_SUCC1_TAC THEN HSL_FINR_KEEPS_TAC THEN
  HSL_FINR_KEEPV_TAC THEN HSL_FINR_CFIN_TAC THEN HSL_FINR_POSKEEP_TAC THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `h:H` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISJ2_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [HSL_KEEPV_CLOSE_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN
      CONJ_TAC THENL
       [HSL_FINR_ABS_TAC;
        CONJ_TAC THENL
         [HSL_FINR_REST_TAC;
          CONJ_TAC THENL [HSL_FINR_STUFFER_TAC; HSL_HIO_KEEP_TAC]]];
      HSL_FINR_POS_TAC];
    HSL_FIN_FRAME_K_TAC 1280];;

let HSL_FINR_AFTER_TAC =
  HSL_FINR_AFTER_INTRO_TAC THENL
   [ASM_CASES_TAC `word_and (word_sub wc rc) (word 255) = word 0:int32` THENL
     [HSL_FINR_CASELEN0_TAC;
      HSL_FINR_CASELEN_TAC THENL
       [HSL_FINR_SUCC_TAC; HSL_FIN_FAIL_K_TAC 1280 hsl_wlistRB]];
    HSL_FINR_CASENOT34_TAC];;
