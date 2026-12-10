(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE LIBRARY OF THE LIFTS OF THE TAIL OF s2n_negotiate_impl (the S2N_IMT_  *)
(* prefix): the lifts of s2n_tls13_secrets_clean, s2n_post_handshake_send    *)
(* and s2n_stuffer_resize (S2N_IMR_CLEAN, S2N_IMR_PSEND, S2N_IMR_RESIZE of   *)
(* s2n_negotiate_impl_tail_spec.ml) to the invariant s2n_imt_done of the end *)
(* of the call.                                                              *)
(*                                                                           *)
(* The invariant of the end of the call differs from the head invariant (the *)
(* one at the head of the loop, with nothing in flight and the trace         *)
(* complete) in the secrets (wiped) and in the application keys: s2n_imt_kc  *)
(* is the memory part that they have in common (the head invariant without   *)
(* the abstract parts, the secrets of the window form and the sum of the     *)
(* sends), and the two splits give each invariant as that part and the rest. *)
(* The lifts transfer the parts to the state after the call by the           *)
(* generator of s2n_ikh_gen.ml (the zone of the window of the callee with    *)
(* the holes, the transfer lemma of each part); this file has the table      *)
(* builder (the session id is bounded by 32 bytes: the zone of the lift of   *)
(* the wipe has a hole from the offset 184 on), the facts of the end of the  *)
(* handshake (the trace is complete, a ServerHello has been sent, the suite  *)
(* of the connection, its PRF and the length of its digests), the GOT slots  *)
(* and the application keys from the AEAD contexts and the record layer.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_tail_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ccs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_fin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_iwf.ml";;
needs "common/tls13_server_nfin.ml";;

(* ---- definitions and splits of the CLEAN lift ---- *)
let s2n_imt_kc = new_definition
 `s2n_imt_kc (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s /\
    (tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs conn s) /\
    s2n_srv_fl_pos conn (tls_g_tr g) (tls_g_fl g) s /\
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_int_bufs conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_misc conn g s /\
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_fl g) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s /\
    s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s /\
    s2n_srv_io_ro conn g s /\
    s2n_srv_heap conn live h s`;;

(* the invariant of the end of the call: the kept parts, the secrets and the *)
(* application keys                                                          *)
let S2N_IMT_DONE_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_imt_done pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
     s2n_imt_kc pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_int_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
     s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs (tls_g_tr g))
       (tls_g_ss g) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_imt_done; s2n_imt_kc; s2n_srv_int2; s2n_srv_int_core] THEN
  CONV_TAC TAUT);;

(* the head invariant: the same parts, with the secrets of the window form   *)
let S2N_IMT_HEAD_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     tls_g_fl g = [] /\ tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     s2n_imt_kc pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_drv_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_head; s2n_drv_inv; s2n_drv_core; s2n_drv_int_core;
              s2n_imt_kc] THEN
  CONV_TAC TAUT);;

(* ---- pure facts: the end of the handshake has sent the ServerHello ---- *)
let S2N_IMT_ALL_REPLICATE = prove
 (`!P (x:A) n. ALL P (REPLICATE n x) <=> n = 0 \/ P x`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[REPLICATE; ALL; NOT_SUC] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC TAUT);;

let S2N_IMT_IN_DONE_SENT_SH = prove
 (`!P cfg (g:tls_ghost).
     tls_in_done P cfg g ==> tls_sent_sh (tls_ev_msgs (tls_g_tr g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_in_done; tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(rator(rator(rator(concl th))))) = "tls_server_run"
    with _ -> false)) THEN
  REWRITE_TAC[GSYM tls_server_handshake; TLS_SERVER_HANDSHAKE] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:bool`
   (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `a:bool`
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:bool` ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`tls_g_tr g`; `rs:tls_server_record_event list`; `n:num`;
   `CONS (SendEncryptedExtensions e)
      (APPEND (if r then [SendCertificateRequest] else [])
        (APPEND (if a then [SendCertificate; SendCertificateVerify] else [])
          (CONS SendFinished (tls_server_flight2_events e m r c))))`]
   TLS_NEXT_AFTER_SH_B) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(rator(lhand(concl th)))) =
            "tls_server_handshake_events" with _ -> false)) THEN
      ASM_REWRITE_TAC[tls_server_flight1; ITLIST; APPEND; APPEND_NIL] THEN
      REWRITE_TAC[APPEND_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM APPEND_ASSOC; APPEND];
      REWRITE_TAC[tls_nonhello_events] THEN
      MAP_EVERY BOOL_CASES_TAC [`r:bool`; `a:bool`; `e:bool`; `c:bool`] THEN
      REWRITE_TAC[ALL; ALL_APPEND; tls_server_flight2_events; ITLIST;
                  APPEND_NIL; S2N_IMT_ALL_REPLICATE;
                  TLS_SERVER_EVENT_DISTINCT; APPEND] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IMT_ENV_GOT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes64(word(pc + got_memset))) s = imp "memset" /\
         read (memory :> bytes64(word(pc + got_memmove))) s = imp "memmove" /\
         read (memory :> bytes64(word(pc + got_malloc))) s = imp "malloc" /\
         read (memory :> bytes64(word(pc + got_free))) s = imp "free" /\
         read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
              s = word 0 /\
         read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
         word(pc + s2n_mem_malloc_no_mlock_impl) /\
         read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
         word(pc + s2n_mem_free_no_mlock_impl) /\
         read (memory :> bytes8(word(pc + data_initialized))) s = word 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_lib_init pc (s:armstate)` THEN
  REWRITE_TAC[s2n_lib_init] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xffd30; 0xffdd0; 0xffd28; 0xffb08;
                                  0xffcb8]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* ---- facts of the parts of the invariant at the end of the handshake ---- *)

(* the secure parameters are not NULL *)
let S2N_IMT_SEC_NONNULL = prove
 (`!P ka kl aeadv blkv (cipv:num->int64->C option) (conn:int64) ms ss
    (s:armstate).
     s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s
     ==> ~(read (memory :> bytes64
            (word_add conn (word s2n_connection__secure))) s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_aead; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* a region inside a region that is apart from the first page is not NULL *)
let S2N_IMT_NONNULL_OF_CONTAINED = prove
 (`!(p:int64) n (a:int64) m.
     contained (p,n) (a,m) /\ nonoverlapping (word 0:int64,4096) (a,m) /\
     0 < n /\ n < 2 EXP 64
     ==> ~(p = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`(word 0:int64,1)`; `(a:int64,m:num)`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`word 0:int64`; `n:num`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[SND] THEN ARITH_TAC];
    MP_TAC(ISPECL [`(word 0:int64,1)`; `(a:int64,m:num)`;
                  `(word 0:int64,4096)`] CONTAINED_NONOVERLAPPING) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]]]);;

(* the stored suite (a struct of the data of the image) and its PRF field *)
let S2N_IMT_SUITE_FACTS = prove
 (`!pc (conn:int64) (s:armstate) (sec:int64) (cs:int64).
     s2n_int_suite pc conn s /\
     read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) s = sec /\
     read (memory :> bytes64
       (word_add sec (word s2n_crypto_parameters__cipher_suite))) s = cs /\
     nonoverlapping (word 0:int64,4096)
                    (word(pc + libs2n_data),libs2n_data_size)
     ==> contained (cs,s2n_cipher_suite_size)
                   (word(pc + libs2n_data),libs2n_data_size) /\
         ~(cs = word 0) /\
         contained (word_add cs (word s2n_cipher_suite__prf_alg),4)
                   (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_suite; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `contained (cs:int64,s2n_cipher_suite_size)
                  (word(pc + libs2n_data),libs2n_data_size)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMT_NONNULL_OF_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`s2n_cipher_suite_size:num`;
                          `word(pc + libs2n_data):int64`;
                          `libs2n_data_size:num`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`cs:int64`; `s2n_cipher_suite_size:num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* the PRF algorithm of the stored suite and the length of its digests *)
let S2N_IMT_PRF_FACTS = prove
 (`!cfg (conn:int64) ms (s:armstate) (sec:int64) (cs:int64) (alg:int32) HL.
     tls_sent_sh ms /\ s2n_int_choice cfg conn ms s /\ s2n_hash_sizes_law HL /\
     read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) s = sec /\
     read (memory :> bytes64
       (word_add sec (word s2n_crypto_parameters__cipher_suite))) s = cs /\
     read (memory :> bytes32
       (word_add cs (word s2n_cipher_suite__prf_alg))) s = alg
     ==> (val alg = 4 \/ val alg = 5) /\
         EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 =
         tls_suite_hl (tls_ms_suite ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TLS_MS_NONNIL_OF_SENT_SH) THEN
  SUBGOAL_THEN `s2n_conn_suite (conn:int64) (s:armstate) = tls_ms_suite ms`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONN_SUITE_MS THEN EXISTS_TAC `cfg:tls_cfg` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `alg:int32 = word(tls_suite_prf (tls_ms_suite ms))`
    ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_int_choice cfg (conn:int64) ms (s:armstate)` THEN
    ASM_REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`alg:int32`; `tls_ms_suite ms`] S2N_HSL_PRF_VAL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`alg:int32`; `tls_ms_suite ms`; `HL:num->num`]
               S2N_HSL_HL_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[]);;

(* ---- the session id of a ClientHello of the trace: at most 32 bytes ---- *)
let S2N_IMT_VEC32 =
  let th = SPECL [`1`; `0`; `32`] TLS_DECODES_GET_VECTOR in
  let th = MP th (ARITH_RULE `32 < 256 EXP 1`) in
  REWRITE_RULE[tls_decodes; tls_bounded] th;;

let S2N_IMT_SID_LEN = prove
 (`!l (ch:tls_client_hello) r.
     tls_get_client_hello_lenient l = SOME(ch,r)
     ==> LENGTH (tls_ch_sid ch) <= 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_get_client_hello_lenient;
                                  TLS_BIND_EQ_SOME] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r0':byte list`; `x'':byte list`; `r0'':byte list`]
               S2N_IMT_VEC32) THEN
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

let S2N_IMT_MS_CH_SID_LEN = prove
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
                 S2N_IMT_SID_LEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRUCT_CASES_TAC(ISPEC `ch0:tls_client_hello`
                           (cases "tls_client_hello")) THEN
    REWRITE_TAC[tls_ch_repair; tls_ch_sid]]);;

(* ---- the table of transfer lemmas, with the session id bounded ---- *)

(* the template of the session id with the bound of 32 bytes: the region     *)
(* of its bytes is inside the first piece of a zone that has a hole from the *)
(* offset 184 on                                                             *)
let imt_sid_template : string * term * tactic =
 "SID_B",
  `s2n_int_sid (conn:int64) (ms:(byte list)list) (s:armstate) /\
   (!ch. tls_ms_ch ms = SOME ch ==> LENGTH (tls_ch_sid ch) <= 32)
   ==> s2n_ikh_zc conn (CP:(num#num)list) (K:(int64#num)list)
         (L:(int64#num)list) (s2n_fpl_sid conn ms)`,
  STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ch:tls_client_hello` ASSUME_TAC)
    (ISPEC `tls_ms_ch ms` (cases "option")) THENL
   [ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKH_ZC_CONS;
                    S2N_IKH_ZC_NIL] THEN
    S2N_IKH_ATOM_TAC;
    ASM_CASES_TAC `ms:(byte list)list = []` THENL
     [UNDISCH_TAC `tls_ms_ch ms = SOME (ch:tls_client_hello)` THEN
      ASM_REWRITE_TAC[tls_ms_ch; tls_last_dec; distinctness "option"];
      SUBGOAL_THEN `LENGTH (tls_ch_sid (ch:tls_client_hello)) <= 32`
        ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `ch:tls_client_hello` o
          check (fun th -> try is_forall(concl th) with _ -> false)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKH_ZC_CONS;
                      S2N_IKH_ZC_NIL] THEN
      CONJ_TAC THENL
       [S2N_IKH_ATOM_TAC;
        DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
        REWRITE_TAC[EX; FST; SND] THEN ASM_ARITH_TAC]]];;

(* the parts of the invariant with their agreement lemma and template: those *)
(* of the generator and of the flush window, the session id with the bound   *)
let imt_parts : (string * thm * string) list =
  map (fun (n,a,t) -> if n = "s2n_int_sid" then (n,a,"SID_B") else (n,a,t))
      (ikh_parts @ ikh_parts_iwf);;

(* the transfer lemmas of a zone (CP,K,SEL) for states that agree outside a  *)
(* window apart from it; rio: for states that agree outside it except on the *)
(* free bytes of the allocator                                               *)
let imt_build_table (rio:bool) (cp:term) (k:term) (sel:term)
    : (string * thm) list * (string * thm) list * thm option * string list =
  let (ok,bad) = ikh_prove_all cp k sel
                   (ikh_templates_all @ ikh_templates_iwf @
                    [imt_sid_template]) in
  let xb = if rio then s2n_ikh_xf_build_rio else s2n_ikh_xf_build in
  let build l = List.concat (map (fun (n,a,t) ->
      try [n, xb a (assoc t ok)] with Failure _ -> []) l) in
  let tbl = build imt_parts in
  let extra = build ikh_extra_iwf in
  let tie = (try Some(xb S2N_AGREE_TIE (assoc "IO" ok))
             with Failure _ -> None) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) (tbl @ extra) then [] else [n ^ " (" ^ t ^ ")"])
      (imt_parts @ ikh_extra_iwf)) in
  (tbl, extra, tie, uncovered);;

(* the stuffers: the five without handshake.io and handshake.io *)
let imt_bufs_tac (tbl:(string * thm) list) : tactic =
  REWRITE_TAC[S2N_IWF_BUFS_SPLIT] THEN CONJ_TAC THENL
   [S2N_XFER_TAC (assoc "s2n_iwf_bufs" tbl);
    SUBGOAL_THEN `s2n_hsl_int_bufs_nohio (conn:int64)
                    (live:H->(int64#num)list) (h:H) (s':armstate)`
      ASSUME_TAC THENL
     [S2N_XFER_TAC (assoc "s2n_hsl_int_bufs_nohio" tbl); ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if hsl_is_app "s2n_hsl_int_bufs_nohio" th &&
         rand(concl th) = `s':armstate`
      then MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
             (REWRITE_RULE[s2n_hsl_int_bufs_nohio; ALL; LET_DEF; LET_END_DEF]
                th)) THEN
           STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC
      else NO_TAC)];;

(* a part of the invariant at s' from the table *)
let imt_final_tac (tbl:(string * thm) list) (extra:(string * thm) list)
    (tie:thm) : tactic =
  fun (asl,w) ->
    (if is_eq w && has_const_named "s2n_srv_pending_in" (lhand w)
     then S2N_XFER_TAC (assoc "pending_in_eq" extra)
     else if is_eq w then S2N_XFER_TAC tie
     else if is_imp w then S2N_IKH_IO_CCS_TAC extra
     else if ikh_head_is "s2n_srv_io_state" w then S2N_IKH_IO_STATE_TAC tbl
     else if ikh_head_is "s2n_int_bufs" w then imt_bufs_tac tbl
     else S2N_IKH_XFER_TAC tbl) (asl,w);;

(* ---- the secrets at the end of the handshake ---- *)
let S2N_IMT_BYTELIST_READ = prove
 (`!(a:int64) n (m:int64->byte).
     read (bytelist(a,n)) m = bytelist_of_num n (read (bytes(a,n)) m)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; read; through; FST]);;

let S2N_IMT_BYTELIST_OF_NUM_0 = prove
 (`!k. bytelist_of_num k 0 = REPLICATE k (word 0:byte)`,
  INDUCT_TAC THEN REWRITE_TAC[bytelist_of_num; REPLICATE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* bytes that are 0 are a list of zeros *)
let S2N_IMT_ZERO_BYTES = prove
 (`!(a:int64) n (s:armstate).
     read (memory :> bytes(a,n)) s = 0
     ==> read (memory :> bytelist(a,n)) s = tls_zeros n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_IMT_BYTELIST_READ; tls_zeros] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[S2N_IMT_BYTELIST_OF_NUM_0]);;

let S2N_IMT_HL_LE = prove
 (`!c. tls_suite_hl c <= 48`,
  GEN_TAC THEN REWRITE_TAC[tls_suite_hl] THEN COND_CASES_TAC THEN ARITH_TAC);;

(* ---- geometry of the antecedent of the callee ---- *)

(* symmetry of nonoverlapping as an implication (rewriting with the law is *)
(* permutative and may not flip a term)                                     *)
let S2N_IMT_NOV_SYM = fst(EQ_IMP_RULE(SPEC_ALL S2N_HSL_NONOV_SYM));;

(* a region inside a block that is apart from a region is apart from it *)
let S2N_IMT_SUB_NOV = prove
 (`!(x:int64#num) (z:int64#num) (y:int64#num).
     contained x z /\ nonoverlapping z y ==> nonoverlapping x y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `z:int64#num` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IMT_NOV_SYM THEN ASM_REWRITE_TAC[]]);;

(* the facts nonoverlapping small X from those with the block that contains  *)
(* small (cont: contained small big): in both orientations                   *)
let imt_sub_tac (cont:thm) : tactic =
  W(fun (asl,_) ->
    let (small,big) = (try (rand(rator(concl cont)),rand(concl cont))
                       with _ -> failwith "imt_sub_tac") in
    let is_nov c = (try fst(dest_const(rator(rator c))) = "nonoverlapping"
                    with _ -> false) in
    let facts = List.concat (map (fun (_,th) ->
      let c = concl th in
      if not (is_nov c) then [] else
      let (a,b) = (rand(rator c),rand c) in
      if a = big && b <> small then
        [MATCH_MP S2N_IMT_SUB_NOV (CONJ cont th)]
      else if b = big && a <> small then
        [MATCH_MP S2N_IMT_SUB_NOV
           (CONJ cont (MATCH_MP S2N_IMT_NOV_SYM th))]
      else []) asl) in
    MAP_EVERY ASSUME_TAC facts);;

(* a block contained in a region is apart from the regions apart from it *)
let imt_block_nov_tac (exc_tm:term) : tactic =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let alls = filter hsl_is_all_nov_regions ths in
    let exc = find (fun th -> concl th = exc_tm) ths in
    MAP_EVERY (fun a ->
      ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ exc a))) alls);;

(* ---- the application keys at the end of the handshake ---- *)
let S2N_IMT_REPL_SNOC = prove
 (`!n (x:A). APPEND (REPLICATE n x) [x] = CONS x (REPLICATE n x)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; APPEND]);;

let S2N_IMT_REV_REPL = prove
 (`!n (x:A). REVERSE (REPLICATE n x) = REPLICATE n x`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; REVERSE; S2N_IMT_REPL_SNOC]);;

(* an 8-byte big-endian zero is the zero word *)
let S2N_IMT_SEQ_ZERO = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytelist(a,8)) s = tls_uint 8 0
     ==> read (memory :> bytes64 a) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES64; tls_uint; S2N_IMT_BYTELIST_OF_NUM_0;
              S2N_IMT_REV_REPL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_IMT_BYTELIST_READ] THEN
  SUBGOAL_THEN `REPLICATE 8 (word 0:byte) = bytelist_of_num 8 0`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[S2N_IMT_BYTELIST_OF_NUM_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
  REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM] THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `read memory (s:armstate)`]
               READ_BYTES_BOUND) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES64; READ_COMPONENT_COMPOSE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ABBREV_TAC `N = read (bytes(a,8)) (read memory (s:armstate))` THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[MOD_LT; MOD_0] THEN
  SIMP_TAC[ARITH_RULE `0 < 256 EXP 8`; MOD_LT_EQ;
           ARITH_RULE `0 MOD 256 EXP 8 = 0`] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let imt_unlet defs th =
  CONV_RULE(DEPTH_CONV BETA_CONV)
    (REWRITE_RULE (defs @ [LET_DEF; LET_END_DEF]) th);;

(* the application keys of the invariant of the end of the call from the     *)
(* AEAD contexts and the record layer of the parts of the invariant          *)
let S2N_IMT_KEYS_OF = prove
 (`!P aeadv ka kl blkv (cipv:num->int64->C option) (conn:int64) tr ri ro ss
    (s:armstate).
     tls_nfin (tls_ev_msgs tr) = 2 /\ tls_sent_sh (tls_ev_msgs tr) /\
     s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs tr) ss s /\
     s2n_rel_rec P conn tr ri ro ss s
     ==> s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs tr) ss s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_aead" th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (imt_unlet [s2n_int_aead] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_rel_rec" th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (imt_unlet [s2n_rel_rec] th))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `tls_nfin (tls_ev_msgs tr) = 2`;
                              ASSUME `tls_sent_sh (tls_ev_msgs tr)`;
                              ARITH]) THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_conj(concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC)) THEN
  REWRITE_TAC[s2n_rel_keys; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_IMT_SEQ_ZERO THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_IMT_KC_ENV = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg (conn:int64) recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_imt_kc pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> s2n_srv_env pc imp hs12 sm12 s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imt_kc; s2n_drv_mem] THEN
  CONV_TAC TAUT);;

(* the GOT slots and the flag of the stack traces at the state s *)
let S2N_IMT_GOT_TAC =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_imt_kc" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS(MATCH_MP S2N_IMT_ENV_GOT (MATCH_MP S2N_IMT_KC_ENV th)))
    else NO_TAC);;

let S2N_IMT_NOV_ATOM_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC);
         NONOVERLAPPING_TAC];;

let S2N_IMT_ANT_END_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
         REPEAT CONJ_TAC THEN S2N_IMT_NOV_ATOM_TAC];;

let S2N_IMT_KC_KEYS_PARTS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg (conn:int64) recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_imt_kc pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
           (tls_g_ss g) s /\
         s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g)
           (tls_g_ss g) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imt_kc; s2n_drv_mem] THEN
  CONV_TAC TAUT);;

(* ---- the blindness of the kept parts to the window of the wipe ---- *)
let imt_vs_hyps =
  let (vs,body) = strip_forall S2N_IWF_BLIND_STMT in
  (vs, conjuncts (fst(dest_imp body)));;

let imt_kc_txt = `s2n_imt_kc pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
    cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g`;;
