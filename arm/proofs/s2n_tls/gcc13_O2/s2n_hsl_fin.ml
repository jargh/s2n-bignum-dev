(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The Finished messages, for the lifts of s2n_tls13_server_finished_send    *)
(* and s2n_tls13_client_finished_recv to the contracts of s2n_hsl_defs.ml:   *)
(*                                                                           *)
(*  - the Finished message of the server and its legality (TLS_SRV_OK_       *)
(*    FINISHED: the body is the verify_data of RFC 8446, 4.4.4 of the hash   *)
(*    of the transcript and the finished key of the server's handshake       *)
(*    traffic secret, with the length of the digests of the suite);          *)
(*  - the footprint of the handlers (the parameter foot of the contracts):   *)
(*    s2n_hsl_suite_ok, the library facts that the invariant does not have   *)
(*    (the suite structure and its field prf_alg, the state that s2n_init    *)
(*    leaves: FIPS mode off, the table of the EVP algorithms), and the       *)
(*    blindness of the rest of the invariant to what a handler of the        *)
(*    digest group changes (s2n_hsl_blind2, s2n_hsl_digest_rel).             *)
(* ========================================================================= *)

needs "common/elf_image.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/relocs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_server_finished_send_ws_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["data_s2n_evp_hash"; "s2n_hash__init"; "s2n_hash__update";
   "s2n_hash__digest"; "s2n_hash__copy"; "s2n_hash__free";
   "s2n_evp_hash_init"; "s2n_evp_hash_update"; "s2n_evp_hash_digest";
   "s2n_evp_hash_copy"; "s2n_evp_hash_free"; "got_tls_get_addr";
   "got_memset"; "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free";
   "got_EVP_DigestInit_ex"; "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate";
   "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF";
   "got_EVP_MD_CTX_copy_ex"; "got_memmove"; "data_s_s2n_stack_traces_enabled";
   "s2n_connection__handshake__server_finished";
   "s2n_handshake_hashes__hash_workspace";
   "s2n_hash_state__digest__high_level__evp__ctx"];;

(* the Finished message of the server: its event, that it is not a hello,   *)
(* and its legality                                                         *)

let TLS_DECODE_FINISHED_MSG = prove
 (`!body. LENGTH body < 2 EXP 24
          ==> tls_decode tls_get_handshake
                (tls_handshake (tls_msg_finished,body)) =
              SOME (tls_msg_finished,body)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TLS_FIN_TYPE_NE = prove
 (`~(tls_msg_finished = tls_msg_server_hello) /\
   ~(tls_msg_finished = tls_msg_encrypted_extensions) /\
   ~(tls_msg_finished = tls_msg_certificate_request) /\
   ~(tls_msg_finished = tls_msg_certificate) /\
   ~(tls_msg_finished = tls_msg_certificate_verify) /\
   ~(tls_msg_finished = tls_msg_client_hello)`,
  REWRITE_TAC[tls_msg_finished; tls_msg_server_hello;
              tls_msg_encrypted_extensions; tls_msg_certificate_request;
              tls_msg_certificate; tls_msg_certificate_verify;
              tls_msg_client_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

let TLS_EV_EVENT_FINISHED = prove
 (`!body. LENGTH body < 2 EXP 24
          ==> tls_ev_event (EvMsg F (tls_handshake (tls_msg_finished,body))) =
              SOME (HandshakeEvent SendFinished)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_DECODE_FINISHED_MSG) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[tls_ev_event; tls_server_event_of; th;
                tls_server_handshake_event; TLS_FIN_TYPE_NE; COND_CLAUSES;
                tls_opt_map]));;

let TLS_NONHELLO_FINISHED = prove
 (`!body. tls_nonhello_msg (tls_handshake (tls_msg_finished,body))`,
  GEN_TAC THEN
  REWRITE_TAC[tls_nonhello_msg; tls_handshake; NOT_CONS_NIL; HD] THEN
  REWRITE_TAC[TLS_FIN_TYPE_NE]);;

let TLS_NONCERT_FINISHED = prove
 (`!body. ~(HD (tls_handshake (tls_msg_finished,body)) = tls_msg_certificate)`,
  GEN_TAC THEN REWRITE_TAC[tls_handshake; HD; TLS_FIN_TYPE_NE]);;

let TLS_OPT_ALL_FINISHED = prove
 (`!hl (f:byte list->bool) body.
     tls_opt_all f (tls_decode (tls_get_finished hl) body) <=>
     LENGTH body = hl /\ f body`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`body:byte list`; `body:byte list`]
    (MATCH_MP TLS_DECODE_DECODES
       (SPEC `hl:num` TLS_DECODES_GET_FINISHED))) THEN
  REWRITE_TAC[tls_finished_wf; tls_finished] THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte list` ASSUME_TAC)
    (ISPEC `tls_decode (tls_get_finished hl) body` (cases "option")) THENL
   [UNDISCH_TAC
      `tls_decode (tls_get_finished hl) body = SOME body <=> LENGTH body = hl`
    THEN ASM_REWRITE_TAC[option_DISTINCT; tls_opt_all] THEN MESON_TAC[];
    MP_TAC(SPECL [`body:byte list`; `x:byte list`]
      (MATCH_MP TLS_DECODE_DECODES
         (SPEC `hl:num` TLS_DECODES_GET_FINISHED))) THEN
    REWRITE_TAC[tls_finished_wf; tls_finished] THEN
    ASM_REWRITE_TAC[tls_opt_all] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let TLS_SRV_OK_FINISHED = prove
 (`!P cfg ss ms body.
     LENGTH body < 2 EXP 24
     ==> (tls_srv_ok P cfg ss ms F (tls_handshake (tls_msg_finished,body)) <=>
          LENGTH body = tls_suite_hl (tls_ms_suite ms) /\
          body = tls_verify_data (tls_p_H P) (tls_ms_suite ms)
                   (tls_s_hs_secret (tls_p_H P) (tls_ms_suite ms) ss
                      (tls_sh_prefix ms)) ms)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_DECODE_FINISHED_MSG) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[tls_srv_ok; th; tls_opt_all]) THEN
  REWRITE_TAC[TLS_FIN_TYPE_NE; TLS_OPT_ALL_FINISHED; tls_srv_fin_ok;
              LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[COND_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The footprint of the handlers of the Finished messages (the parameter     *)
(* foot of the contracts of s2n_hsl_defs.ml): library facts that the         *)
(* invariant does not have, and the blindness of the rest of the invariant   *)
(* to what the handler changes.                                              *)
(* ------------------------------------------------------------------------- *)

(* The cipher suite structure of the secure crypto parameters (a structure   *)
(* of the image, outside the stack, the thread-local block and the region of *)
(* AWS-LC) has the PRF of its IANA value in its field prf_alg, and the       *)
(* library state that s2n_init leaves: the flag of FIPS mode (the byte at    *)
(* data_s2n_fips_mode_enabled) is 0 and the table of the EVP algorithms (the *)
(* 72 bytes at data_s2n_evp_mds) holds the objects mds 1 to 8 of the         *)
(* contracts of AWS-LC.                                                      *)

let s2n_hsl_suite_ok = new_definition
 `s2n_hsl_suite_ok (pc:num) (mds:num->int64) (conn:int64) (sp:int64) (sk:num)
                   (n:num) (tlsb:int64) (ka:int64) (kl:num) (s:armstate) <=>
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    let cs = read (memory :> bytes64
                (word_add sec (word s2n_crypto_parameters__cipher_suite))) s in
    read (memory :> bytes32
           (word_add cs (word s2n_cipher_suite__prf_alg))) s =
    word(tls_suite_prf (s2n_conn_suite conn s)) /\
    ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
        [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size; ka,kl] /\
    read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled))) s =
    word 0 /\
    read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
    s2n_evp_mds_gcc13_O2 mds`;;

(* J holds at every state s' whose memory agrees with that of s outside the *)
(* regions W and that satisfies the relation R.                              *)

let s2n_hsl_blind2 = new_definition
 `s2n_hsl_blind2 (J:armstate->bool) (W:(int64#num)list)
                 (R:armstate->bool) (s:armstate) <=>
    !s'. (!a:int64. ALL (nonoverlapping (a,1)) W
                    ==> read (memory :> bytes8 a) s' =
                        read (memory :> bytes8 a) s) /\ R s'
         ==> J s'`;;

(* What a call of the digest group does to the region (ka,kl): the contexts *)
(* other than the one at q keep their relations, and the observation mo of  *)
(* the group does not change (ko of the contracts).                          *)

let s2n_hsl_digest_rel = new_definition
 `s2n_hsl_digest_rel (mdr:num->int64->num->byte list->bool) (mo:num->K)
                     (q:int64) (m:num) (m':num) <=>
    (!c a bs. ~(c = word 0) /\ ~(c = q) /\ mdr m c a bs ==> mdr m' c a bs) /\
    mo m' = mo m`;;

(* The footprint of s2n_tls13_server_finished_send (lifted to the contract  *)
(* s2n_hs_send_contract_rep with the message type 20): the suite, the        *)
(* library state, and the blindness of the rest of the invariant to the      *)
(* regions that the handler writes (the stack window, the thread-local block,*)
(* AWS-LC's region, the 24 bytes of the state of the hash workspace, the     *)
(* cursors of handshake.io and the bytes written there) given the digest     *)
(* group's change of AWS-LC's region and the new state of the workspace.     *)
(* The blob of handshake.io is not the block of the handshake hashes (a      *)
(* fact of the heap part, which gives only that both are live blocks).       *)

let s2n_hsl_fin_foot = new_definition
 `s2n_hsl_fin_foot (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (mo:num->K)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (sk:num) (n:num) (tlsb:int64)
    (sp:int64) (h:H) (g:tls_ghost) (s:armstate) <=>
    s2n_hsl_suite_ok pc mds conn sp sk n tlsb ka kl s /\
    (let m = read (memory :> bytes(ka,kl)) s in
     let hs = read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s in
     let tctx = read (memory :> bytes64
                (word_add hs (word(s2n_handshake_hashes__hash_workspace +
                   s2n_hash_state__digest__high_level__evp__ctx)))) s in
     let bdata = read (memory :> bytes64
          (word_add conn
            (word s2n_connection__handshake__io__blob__data))) s in
     let wc = read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__io__write_cursor)))
          s in
     ~(bdata = hs) /\
     s2n_hsl_blind2
      (\s'. s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
              kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g
              s')
      [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size; ka,kl;
       word_add hs (word s2n_handshake_hashes__hash_workspace),24;
       word_add conn (word s2n_connection__handshake__io__write_cursor),8;
       word_add bdata (word(val wc)),tls_suite_hl (s2n_conn_suite conn s)]
      (\s'. s2n_hsl_digest_rel mdr mo tctx m
              (read (memory :> bytes(ka,kl)) s') /\
            s2n_hash_state_gcc13_O2 pc mds mdr
              (read (memory :> bytes(ka,kl)) s')
              (word_add hs (word s2n_handshake_hashes__hash_workspace))
              tctx (tls_suite_prf (s2n_conn_suite conn s)) F [] s')
      s)`;;

(* ------------------------------------------------------------------------- *)
(* Facts of the invariant for the lift of the sender of the Finished         *)
(* message (s2n_tls13_server_finished_send): the hash states of the          *)
(* handshake hashes for the algorithm of the PRF and the workspace, the      *)
(* slots of the image's data that the digest functions read, the suite of    *)
(* the connection and its digest lengths, the finished key of the server     *)
(* and the verify_data of the abstract machine.                              *)
(* ------------------------------------------------------------------------- *)

let hslf_is_app name th = has_const_named name (concl th);;

let hslf_is_pairwise th =
  try fst(dest_const(rator(rator(concl th)))) = "PAIRWISE" with _ -> false;;

(* the state of the algorithm a (1 to 7) of the handshake hashes, and the   *)
(* context of the workspace is not its context                               *)

let S2N_HSL_HH_STATE = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx:num->int64) (bss:num->byte list) (wa:num) (wr:bool)
    (s:armstate) (a:num).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
     1 <= a /\ a <= 7
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m
           (word_add hs (word(56 * (a - 1)))) (ctx a) a T (bss a) s /\
         ~(ctx 0 = ctx a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7`
   MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check hslf_is_pairwise) THEN
  REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL] THEN
  MESON_TAC[]);;

(* the state of the workspace *)

let S2N_HSL_HH_WS = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx:num->int64) (bss:num->byte list) (wa:num) (wr:bool)
    (s:armstate).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m
           (word_add hs (word s2n_handshake_hashes__hash_workspace))
           (ctx 0) wa wr (bss 0) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* a hash state has a context that is not NULL and is in the state of no    *)
(* bytes whatever its flag                                                   *)

let S2N_HSL_HASH_STATE_FACTS = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (st:int64) (ctx:int64) (alg:num) (ready:bool) (bs:byte list)
    (s:armstate).
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s
     ==> ~(ctx = word 0) /\ mdr m ctx 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* the facts of the invariant (the hashes) that the theorem of the sender   *)
(* of the Finished message needs, for the algorithm pn of the PRF (4 or 5)  *)

let S2N_HSL_FIN_HASHES = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (ka:int64) (kl:num) (P:tls_prims) (conn:int64) (ms:(byte list)list)
    (fl:tls_ev list) (s:armstate) (hs:int64) (tctx:int64) (fctx:int64)
    (pn:num).
     s2n_int_hashes pc mds mdr ka kl P conn ms fl s /\ ~(ms = []) /\
     read (memory :> bytes64
           (word_add conn (word s2n_connection__handshake__hashes))) s = hs /\
     (pn = 4 \/ pn = 5) /\ tls_suite_prf (s2n_conn_suite conn s) = pn /\
     read (memory :> bytes64
           (word_add hs (word(s2n_handshake_hashes__hash_workspace +
                              s2n_hash_state__digest__high_level__evp__ctx))))
          s = tctx /\
     read (memory :> bytes64
           (word_add hs (word(56 * (pn - 1) + 32)))) s = fctx
     ==> ~(hs = word 0) /\ ~(tctx = word 0) /\ ~(tctx = fctx) /\
         mdr (read (memory :> bytes(ka,kl)) s) tctx 0 [] /\
         s2n_hash_state_gcc13_O2 pc mds mdr (read (memory :> bytes(ka,kl)) s)
           (word_add hs (word(56 * (pn - 1)))) fctx pn T
           (s2n_absorbed (tls_p_H P pn) ms fl) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `1 <= pn /\ pn <= 7` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
      check (fun th -> concl th = `pn = 4 \/ pn = 5`)) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(pn = 0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `1 <= pn /\ pn <= 7`)) THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if hslf_is_app "s2n_int_hashes" th then
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
       (REWRITE_RULE[s2n_int_hashes; LET_DEF; LET_END_DEF;
          ASSUME `read (memory :> bytes64 (word_add conn
                    (word s2n_connection__handshake__hashes))) s = hs`] th))
   else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if hslf_is_app "s2n_handshake_hashes_gcc13_O2" th then
      MP_TAC(MATCH_MP S2N_HSL_HH_STATE (CONJ th (ASSUME `1 <= pn /\ pn <= 7`)))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if hslf_is_app "s2n_handshake_hashes_gcc13_O2" th then
      MP_TAC(MATCH_MP S2N_HSL_HH_WS th) else NO_TAC) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[COND_CLAUSES; EQT_INTRO(SPEC_ALL EQ_REFL)] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if hslf_is_app "s2n_hash_state_gcc13_O2" th &&
       has_const_named "word_add" (concl th) &&
       not(has_const_named "s2n_absorbed" (concl th))
    then STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_HASH_STATE_FACTS th)
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the slots of the image that the code of the sender reads: the pointers   *)
(* of the table of the EVP hashes and the GOT slots of the library          *)
(* functions that it calls, as the loader leaves them                       *)

let S2N_HSL_ENV_GOT_FIN = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64
                (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
         word(pc + s2n_evp_hash_init) /\
         read (memory :> bytes64
                (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
         word(pc + s2n_evp_hash_update) /\
         read (memory :> bytes64
                (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
         word(pc + s2n_evp_hash_digest) /\
         read (memory :> bytes64
                (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
         word(pc + s2n_evp_hash_copy) /\
         read (memory :> bytes64
                (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
         word(pc + s2n_evp_hash_free) /\
         read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes64(word(pc + got_memset))) s = imp "memset" /\
         read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
         imp "EVP_MD_CTX_new" /\
         read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
         imp "EVP_MD_CTX_free" /\
         read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
         imp "EVP_DigestInit_ex" /\
         read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
         imp "EVP_MD_CTX_md" /\
         read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
         imp "EVP_DigestUpdate" /\
         read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
         imp "EVP_MD_CTX_size" /\
         read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
         imp "EVP_DigestFinal_ex" /\
         read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
         imp "EVP_DigestFinalXOF" /\
         read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
         imp "EVP_MD_CTX_copy_ex" /\
         read (memory :> bytes64(word(pc + got_memmove))) s = imp "memmove" /\
         read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
              s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at
             [0xffd30; 0xffdd0; 0xffca0; 0xffaf8; 0xffc98; 0xff9a8; 0xffdb0;
              0xffde0; 0xffcc0; 0xffa78; 0xff910; 0xffd28;
              0xf8758; 0xf8760; 0xf8768; 0xf8770; 0xf8780]) th))
    else NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the PRF of the suite of the connection: 4 or 5, and the digest lengths    *)
(* of the tables of the image for it                                         *)

(* the event of the message type 20 that the sender produces *)

let S2N_HSL_SEND_EV_FIN = prove
 (`s2n_hsl_send_ev (word 20) F = HandshakeEvent SendFinished`,
  REWRITE_TAC[s2n_hsl_send_ev; tls_msg_server_hello;
              tls_msg_encrypted_extensions; tls_msg_certificate_request;
              tls_msg_certificate; tls_msg_certificate_verify;
              tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;


(* the next event after the ServerHello: the trace has messages up to a     *)
(* ServerHello that is not a HelloRetryRequest and long enough for the      *)
(* prefix of the secrets                                                     *)

let TLS_NEXT_FIN_FACTS = prove
 (`!tr. tls_srv_next_event tr (s2n_hsl_send_ev (word 20) F)
        ==> ~(tls_ev_msgs tr = []) /\ tls_sent_sh (tls_ev_msgs tr) /\
            tls_prefix_len (tls_ev_msgs tr)`,
  GEN_TAC THEN REWRITE_TAC[S2N_HSL_SEND_EV_FIN] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`tr:tls_ev list`;
                       `HandshakeEvent SendFinished`;
                       `EvMsg F (tls_handshake (tls_msg_finished,[]))`]
                      TLS_NEXT_AFTER_SH) THEN
  ASM_REWRITE_TAC[tls_srv_after_sh; TLS_SERVER_RECORD_EVENT_INJECTIVE;
                  TLS_SERVER_EVENT_DISTINCT] THEN
  MATCH_MP_TAC TLS_EV_EVENT_FINISHED THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_PRF_VAL = prove
 (`!(x:int32) (c:int16).
     x = word(tls_suite_prf c)
     ==> val x = tls_suite_prf c /\ (val x = 4 \/ val x = 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_suite_prf] THEN
  COND_CASES_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_HL_EQ = prove
 (`!(prf:int32) (c:int16) (HL:num->num).
     val prf = tls_suite_prf c /\ s2n_hash_sizes_law HL
     ==> EL (val prf) s2n_hmac_digest_sizes_gcc13_O2 = tls_suite_hl c /\
         EL (val prf) s2n_hash_digest_sizes_gcc13_O2 = tls_suite_hl c /\
         HL (val prf) = tls_suite_hl c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_sizes_law] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tls_suite_prf; tls_suite_hl] THEN
  ASM_CASES_TAC `c = word 0x1302:int16` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2;
              s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[]);;

(* the suite that the connection stores is that of the ServerHello of the   *)
(* trace (s2n_int_choice)                                                    *)

let S2N_HSL_CONN_SUITE_MS = prove
 (`!cfg (conn:int64) ms (s:armstate).
     tls_sent_sh ms /\ s2n_int_choice cfg conn ms s
     ==> s2n_conn_suite conn s = tls_ms_suite ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TLS_MS_NONNIL_OF_SENT_SH) THEN
  UNDISCH_TAC `s2n_int_choice cfg (conn:int64) ms (s:armstate)` THEN
  ASM_REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `cert:tls_cert` (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))
    (K ALL_TAC)) THEN
  REWRITE_TAC[s2n_rel_choice] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  UNDISCH_TAC `tls_sent_sh ms` THEN REWRITE_TAC[tls_sent_sh] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[tls_ms_suite; tls_opt_suite]);;

(* the finished key of the server at its slot of the connection              *)

let S2N_HSL_SECRETS_SFIN = prove
 (`!P (conn:int64) ss ms (s:armstate).
     s2n_int_secrets P conn ss ms s /\ tls_sent_sh ms
     ==> read (memory :> bytelist
            (word_add conn (word s2n_connection__handshake__server_finished),
             tls_suite_hl (tls_ms_suite ms))) s =
         tls_finished_key (tls_p_H P) (tls_ms_suite ms)
           (tls_s_hs_secret (tls_p_H P) (tls_ms_suite ms) ss
              (tls_sh_prefix ms))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_secrets; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN ASM_MESON_TAC[]);;


(* the verify_data that the code computes (HMAC of the hash of the           *)
(* transcript) is that of the abstract machine                               *)

let S2N_HSL_FIN_BODY = prove
 (`!(H:num->byte list->byte list) (c:int16) (p:num)
    (ms:(byte list)list) (base:byte list) (fb:byte list).
     p = tls_suite_prf c /\ fb = tls_finished_key H c base
     ==> tls_finished
          (tls_hmac (s2n_hmac_hash_gcc13_O2 H p) (s2n_hmac_block_gcc13_O2 p)
                    fb (H p (tls_transcript (H p) ms))) =
         tls_verify_data H c base ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_verify_data; tls_transcript_hash; tls_finished;
                  s2n_hmac_hash_gcc13_O2; s2n_hmac_block_gcc13_O2;
                  tls_suite_block] THEN
  ASM_CASES_TAC `c = word 0x1302:int16` THEN
  ASM_REWRITE_TAC[tls_suite_prf] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* the secure parameters of the connection exist once the ServerHello is    *)
(* sent (s2n_rel_rec)                                                        *)

let S2N_HSL_REL_REC_SEC = prove
 (`!P (conn:int64) tr ri ro ss (s:armstate).
     s2n_rel_rec P conn tr ri ro ss s /\ tls_sent_sh (tls_ev_msgs tr)
     ==> ~(read (memory :> bytes64
                  (word_add conn (word s2n_connection__secure))) s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rel_rec; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN MESON_TAC[]);;

(* the digest length of a suite is at most 48 *)

let S2N_HSL_HL_LE = prove
 (`!c:int16. tls_suite_hl c <= 48`,
  GEN_TAC THEN REWRITE_TAC[tls_suite_hl] THEN COND_CASES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the abstract machine allows the message of the Finished handler: the     *)
(* body that the code writes is the verify_data of RFC 8446, 4.4.4          *)

let S2N_HSL_FIN_ABS = prove
 (`!P cfg ss tr ri ro R rest S inp (body:byte list).
     tls_inv_abs P cfg (TlsGhost ss tr [] ri ro R rest S inp) /\
     tls_srv_next_event tr (s2n_hsl_send_ev (word 20) F) /\
     LENGTH body = tls_suite_hl (tls_ms_suite (tls_ev_msgs tr)) /\
     body = tls_verify_data (tls_p_H P) (tls_ms_suite (tls_ev_msgs tr))
              (tls_s_hs_secret (tls_p_H P) (tls_ms_suite (tls_ev_msgs tr)) ss
                 (tls_sh_prefix (tls_ev_msgs tr))) (tls_ev_msgs tr)
     ==> tls_inv_abs P cfg
           (TlsGhost ss tr [EvMsg F (tls_handshake (word 20,body))]
                     ri ro R rest S inp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TLS_NEXT_FIN_FACTS) THEN
  SUBGOAL_THEN `LENGTH(body:byte list) < 2 EXP 24` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `tls_ms_suite (tls_ev_msgs tr)` S2N_HSL_HL_LE) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                 `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                 `R:byte list`; `rest:byte list`; `S:byte list`;
                 `inp:byte list`;
                 `tls_handshake (tls_msg_finished,body)`;
                 `HandshakeEvent SendFinished`]
                TLS_INV_ABS_MSG_FLIGHT) THEN
  REWRITE_TAC[tls_msg_finished] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> if hslf_is_app "tls_srv_next_event" th then
        MP_TAC th else NO_TAC) THEN REWRITE_TAC[S2N_HSL_SEND_EV_FIN];
      FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EV_EVENT_FINISHED) THEN
      REWRITE_TAC[tls_msg_finished];
      MP_TAC(SPEC `body:byte list` TLS_NONHELLO_FINISHED) THEN
      REWRITE_TAC[tls_msg_finished];
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                    `tls_ev_msgs tr`; `body:byte list`]
                   TLS_SRV_OK_FINISHED) THEN
      ASM_REWRITE_TAC[tls_msg_finished]];
    DISCH_THEN ACCEPT_TAC]);;
