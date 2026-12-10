(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The tactics of the lift of s2n_server_cert_send to the repaired contract  *)
(* of the top-level statement (S2N_HSEE_CERT_SEND_CONTRACT of                *)
(* s2n_contracts_discharged_hsee.ml): the instance of the committed theorem  *)
(* of the handler (the chain and key of the connection, the chain of its     *)
(* default certificate and the bytes of its certificates as witnesses), the  *)
(* facts of the entry state (the gap of the foot, the environment, the       *)
(* connection as the slices of its bytes), the closing of the precondition   *)
(* of the theorem, and the postcondition: the written message is the         *)
(* Certificate message of the chain and is legal for the last ClientHello.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_cert.ml";;

(* ------------------------------------------------------------------------- *)
(* The existence of the chain: the entry state has a certificate that the    *)
(* configuration holds, the chain of its structs in memory and the data      *)
(* pointers of its certificates (the relation of the witnesses).             *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_rel =
 `\(cert:tls_cert) (chain:(int64#byte list)list) (cdata:int64->int64)
   (s:armstate).
   ~((chk:int64) = word 0) /\ ~((cch:int64) = word 0) /\
   s2n_scc_chain_gcc13_O2 cdata (word_add cch (word s2n_cert_chain__head))
     chain s /\
   ALL (\(p,c). ~(cdata p = word 0)) chain /\
   ~(chain = []) /\ MAP SND chain = tls_cert_chain cert /\
   (?ch sg. tls_ms_ch (tls_ev_msgs (tr:tls_ev list)) = SOME ch /\
            tls_cert_legal (cfg:tls_cfg) ch cert sg) /\
   MEM cert (s2n_certs_at
     (s2n_default_certs (read (memory :> bytes64
       (word_add (conn:int64) (word 8))) s) s) (tls_cfg_certs cfg) chk)`;;

let HSEE_CERT_FOOT_TAC =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_hsee_cert_foot" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsee_cert_foot] th)
    else NO_TAC);;

let hsee_cert_next_tac =
  SUBGOAL_THEN `~(tls_ev_msgs tr = []) /\ tls_sent_sh (tls_ev_msgs tr) /\
                tls_prefix_len (tls_ev_msgs tr)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`tr:tls_ev list`;
       `HandshakeEvent SendCertificate`;
       `EvMsg F (tls_handshake (tls_msg_certificate,
          tls_certificate ([],[[word 0:byte],([]:tls_exts)])))`]
       TLS_NEXT_AFTER_SH) THEN
    REPEAT CONJ_TAC THENL
     [hsl_with_asm (hsl_is_app "tls_srv_next_event")
       (fun th -> ACCEPT_TAC (REWRITE_RULE[S2N_HSEE_SEND_EV_CERT] th));
      ACCEPT_TAC S2N_HSEE_CERT_E0;
      REWRITE_TAC[tls_srv_after_sh] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tr:tls_ev list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(tls_ev_msgs tr = [])`)) THEN
    ASM_REWRITE_TAC[tls_ev_msgs];
    ALL_TAC];;

let HSEE_CERT_INTRO_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN HSEE_CERT_FOOT_TAC THEN HSEE_PRE_FACTS_TAC THEN
  HSEE_FIELDS_TAC;;

let HSEE_CERT_EXISTS_TAC =
  HSEE_CERT_INTRO_TAC THEN hsee_cert_next_tac THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_int_core_nohio") (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_fl;
      tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
      APPEND_NIL] th)) THEN
  hsl_with_asm (hsl_is_app "s2n_int_choice") (fun chth ->
  hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1432))) s = chk`)
   (fun gchk ->
    let ch1 = REWRITE_RULE[gchk]
       (MP (REWRITE_RULE[s2n_int_choice; LET_DEF; LET_END_DEF] chth) ne) in
    let ch2 = REWRITE_RULE[GSYM EX_MEM] ch1 in
    ASSUME_TAC(CONJUNCT2 ch2) THEN
    X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC (CONJUNCT1 ch2)))) THEN
  hsl_with_asm (hsl_is_app "s2n_cfg_rel") (fun relth ->
  hsl_with_asm (fun th -> hsl_is_app "s2n_certs_at" th &&
                          has_const_named "MEM" (concl th)) (fun memth ->
    let rel' = REWRITE_RULE[s2n_cfg_rel; LET_DEF; LET_END_DEF] relth in
    let certs_rel = find (fun th -> has_const_named "s2n_certs_rel" (concl th))
                         (CONJUNCTS rel') in
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSEE_CERTS_AT (CONJ certs_rel memth)))) THEN
  hsl_with_asm (hsl_is_app "s2n_cert_rel") (fun th ->
  hsl_with_asm (hsl_asm_is `read (memory :> bytes64 chk) s = cch`)
   (fun gcch ->
    let th' = REWRITE_RULE[s2n_cert_rel; LET_DEF; LET_END_DEF; WORD_ADD_0;
                           gcch] th in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th'))) THEN
  hsl_with_asm (hsl_asm_is
    `s2n_chain_rel (word_add cch (word 8)) (tls_cert_chain cert) s`)
   (fun th ->
    X_CHOOSE_THEN `chain:(int64#byte list)list` STRIP_ASSUME_TAC
      (MATCH_MP S2N_HSEE_CHAIN_EX th)) THEN
  hsl_with_asm (hsl_is_app "s2n_rel_choice") (fun th ->
  hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
    X_CHOOSE_THEN `ch:tls_client_hello` STRIP_ASSUME_TAC
      (MP (REWRITE_RULE[s2n_rel_choice] th) ne))) THEN
  EXISTS_TAC `cert:tls_cert` THEN
  EXISTS_TAC `chain:(int64#byte list)list` THEN
  EXISTS_TAC `\p:int64. read (memory :> bytes64
                          (word_add p (word s2n_cert__raw__data))) s` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      hsl_is_app "s2n_scc_chain_gcc13_O2" th)) THEN
    ASM_REWRITE_TAC[s2n_scc_chain_gcc13_O2];
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `ch:tls_client_hello` THEN
    EXISTS_TAC `read (memory :> bytes16
       (read (memory :> bytes64 (word_add conn (word 1416))) s)) s` THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* The instance of the theorem of the handler: the chain and key of the      *)
(* connection (88 bytes), the extension lists of the Certificate message     *)
(* (two types, the callbacks of their should-send and send functions), the   *)
(* contents of the connection as the bytes cc.                               *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_inst =
  CONV_RULE(DEPTH_CONV BETA_CONV)
  (SPECL
   [`conn:int64`; `chk:int64`; `cch:int64`;
    `chain:(int64#byte list)list`; `cdata:int64->int64`; `2`;
    `word(pc + data_certificate_extensions):int64`;
    `\j:num. word(pc + EL j [data_s2n_cert_status_extension;
                             data_s2n_server_sct_list_extension]):int64`;
    `\j:num. EL j [word 5; word 18]:int16`;
    `\j:num. EL j [word 1; word 1]:byte`;
    `\j:num. EL j [word 0; word 0]:int16`;
    `\j:num. EL j [word(pc + s2n_cert_status_send);
                   word(pc + s2n_server_sct_list_send)]:int64`;
    `\j:num. EL j [word(pc + s2n_cert_status_should_send);
                   word(pc + s2n_server_sct_list_should_send)]:int64`;
    `\j:num. F`;
    `\j:num. EL j [s2n_cert_status_data_gcc13_O2 []; []:byte list]`;
    `\j:num. S2N_ERR_STUFFER_IS_FULL`;
    `cc:num`;
    `word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)):byte`;
    `s2n_extension_send_bytes_gcc13_O2 cc
        s2n_connection__extension_requests_received 3`;
    `s2n_extension_send_bytes_gcc13_O2 cc
        s2n_connection__extension_requests_sent 3`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `pc:num`; `ra:int64`; `sp:int64`;
    `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
    `imp "memset":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `chk:int64`; `88`; `cxv:num`]
   S2N_SERVER_CERT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* The facts of the entry state: the stack frame of the handler inside the   *)
(* stack window, the connection and the blob apart from the image, the      *)
(* objects of the image the handler reads, the next event of the machine,    *)
(* the protocol version, the stuffer; the gap of the foot as facts about     *)
(* the chain; the environment; the pointer of the chain and key.             *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_obj_facts =
  map (fun (c,k) ->
         subst [mk_small_numeral c,`c:num`; mk_small_numeral k,`k:num`]
         `contained (word(pc + c):int64,k) (word(pc + 1016080),205832)`)
   [1027464,40; 1028976,40; 1028160,16];;
let hsee_cert_facts1 =
  SUBGOAL_THEN `contained (word_sub (sp:int64) (word 528),528)
                  (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [HSEE_USE [`528 <= sk + n`] THEN ARITH_TAC;
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      HSEE_USE [`sk + n <= val(sp:int64)`] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(conn:int64) + 4280 <= 2 EXP 64` ASSUME_TAC THENL
   [HSL_NOWRAP_TAC hsee_conn_v; ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64`
   ASSUME_TAC THENL [HSL_NOWRAP_TAC hsee_bdata_v; ALL_TAC] THEN
  MAP_EVERY (fun tm ->
     SUBGOAL_THEN tm ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC; ALL_TAC])
   hsee_cert_obj_facts THEN
  hsee_cert_next_tac THEN
  hsl_with_asm (hsl_is_app "s2n_srv_fields_in") (fun th ->
    let th' = REWRITE_RULE[s2n_srv_fields_in; tls_g_tr] th in
    let imp = find (fun t -> is_imp(concl t) &&
                             has_const_named "tls_sent_sh" (lhand(concl t)))
                   (CONJUNCTS th') in
    hsl_with_asm (hsl_asm_is `tls_sent_sh (tls_ev_msgs tr)`) (fun ssh ->
      ASSUME_TAC (MP imp ssh))) THEN
  SUBGOAL_THEN `word(cc DIV 2 EXP (8 * 163)):byte = word 34` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes8 (word_add conn (word 163))) s =
       word(cc DIV 2 EXP (8 * 163))`) (fun h1 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes8 (word_add conn (word 163))) s = word 34`)
     (fun h2 -> ACCEPT_TAC(TRANS (SYM h1) h2)));
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
    W(fun (asl,_) ->
      let ghs = map snd (filter (fun (_,t) -> hsee_is_ghost_eq t) asl) in
      STRIP_ASSUME_TAC(REWRITE_RULE ghs (hsee_norm_stuffer_rule th)))
    else NO_TAC);;

let rec hsee_all_conjs th =
  if is_conj(concl th) then
    hsee_all_conjs(CONJUNCT1 th) @ hsee_all_conjs(CONJUNCT2 th)
  else [th];;

let hsee_field_th lem base n d k m s cth =
  let leq = mk_comb(mk_comb(`(<=):num->num->bool`,
              mk_binop `(+):num->num->num` (mk_small_numeral k)
                                           (mk_small_numeral m)),
              mk_small_numeral n) in
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (MP (SPECL [base; mk_small_numeral n; d; mk_small_numeral k; s] lem)
        (CONJ cth (EQT_ELIM(NUM_REDUCE_CONV leq))));;

let hsee_cert_memat_tm =
 `MEM (cert:tls_cert) (s2n_certs_at
    (s2n_default_certs (read (memory :> bytes64
      (word_add (conn:int64) (word 8))) (s:armstate)) s)
    (tls_cfg_certs (cfg:tls_cfg)) (chk:int64))`;;

(* the block x of the allocator does not wrap around the address space *)

let hsee_cert_nowrap_tac x =
  hsl_with_asm (hsl_asm_is
    `ALL (\(a:int64,n:num). val a + n < 2 EXP 64) (regions:(int64#num)list)`)
   (fun allr ->
  W(fun (asl,_) ->
    let ex = snd(find (fun (_,th) -> hsl_is_ex_contained x th) asl) in
    MATCH_ACCEPT_TAC (MATCH_MP S2N_HSL_EX_NOWRAP (CONJ ex allr))));;

let HSEE_CERT_GAP_TAC =
  hsl_with_asm (hsl_is_app "s2n_hsl_int_core_nohio") (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_fl;
      tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
      APPEND_NIL] th)) THEN
  hsl_with_asm (hsl_is_app "s2n_hsee_cert_gap") (fun gth ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1432))) s = chk`)
   (fun gchk ->
  hsl_with_asm (hsl_asm_is `read (memory :> bytes64 chk) s = cch`)
   (fun gcch ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
   (fun gbd ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun gbs ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`)
   (fun gwc ->
  hsl_with_asm (hsl_asm_is `read (memory :> bytes (chk,88)) s = cxv`)
   (fun gcxv ->
  hsl_with_asm (hsl_asm_is
    `s2n_scc_chain_gcc13_O2 cdata (word_add cch (word 8)) chain s`)
   (fun scc ->
  hsl_with_asm (fun th ->
    hsl_is_app "tls_cert_legal" th && not(is_forall(concl th)))
   (fun legal ->
  hsl_with_asm (hsl_asm_is hsee_cert_memat_tm) (fun memat ->
  hsl_with_asm (hsl_is_app "s2n_cfg_ok") (fun cok ->
  hsl_with_asm (hsl_is_app "s2n_cfg_rel") (fun crel ->
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun env ->
  hsl_with_asm (hsl_is_app "s2n_int_hio") (fun hio ->
  hsl_with_asm (hsl_asm_is `~(tls_nfin (tls_ev_msgs tr) = 2)`) (fun nf ->
  hsl_with_asm (hsl_asm_is `wc = word 4:int32`) (fun w4 ->
  hsl_with_asm (hsl_is_app "s2n_int_heap") (fun hp ->
  hsl_with_asm hsl_is_all_live_blocks (fun allb ->
  hsl_with_asm (hsl_asm_is
    `MAP SND (chain:(int64#byte list)list) = tls_cert_chain cert`)
   (fun mp ->
    let gs = CONJUNCTS(REWRITE_RULE[s2n_hsee_cert_gap; s2n_hsee_cert_head;
               s2n_hsee_chk; gchk; gcch; gbd; gbs; gwc] gth) in
    let r = MP (SPECL [`chain:(int64#byte list)list`;
                       `cdata:int64->int64`] (el 0 gs)) scc in
    let nov = hsee_all_conjs(REWRITE_RULE[ALL] (el 1 gs)) in
    let fld k = hsee_field_th S2N_HSEE_READ_BYTES32 `chk:int64` 88
                  `cxv:num` k 4 `s:armstate` gcxv in
    let mem_cert = CONJUNCT1(REWRITE_RULE[tls_cert_legal] legal) in
    let cr = MATCH_MP S2N_HSEE_CFG_REL_CERT (CONJ crel mem_cert) in
    let st = MATCH_MP S2N_HSEE_CERT_ENV_STATIC env in
    let cap = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                         `tls_ev_msgs tr`; `s:armstate`] S2N_HSEE_HIO_CAP)
                 (CONJ (REWRITE_RULE[tls_g_tr] hio) nf) in
    X_CHOOSE_THEN `t:num` (fun memt ->
      let oz = MATCH_MP S2N_HSEE_CFG_OK_CHK (CONJ cok memt) in
      let sz24 = TRANS (SYM (fld 24)) (CONJUNCT1 oz)
      and sz48 = TRANS (SYM (fld 48)) (CONJUNCT2 oz) in
      let cfgt = `read (memory :> bytes64
                    (word_add (conn:int64) (word 8))) (s:armstate)`
      and pkt = `read (memory :> bytes64
                   (word_add (chk:int64) (word 8))) (s:armstate)` in
      let hb = MP (MP (MP (MP (ISPECL [`pc:num`; `cfg:tls_cfg`;
                  `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `tls_ev_msgs tr`; `s:armstate`; cfgt; `chk:int64`; pkt;
                  `t:num`] S2N_HSEE_HEAP_BLOCKS) (REFL cfgt)) (REFL pkt))
                  memt) hp in
      let memchk = CONJUNCT1(CONJUNCT2 hb) in
      MAP_EVERY ASSUME_TAC
        (r :: nov @ [sz24; sz48; CONJUNCT1 cr; CONJUNCT2 cr] @
         CONJUNCTS st) THEN
      STRIP_ASSUME_TAC(hsl_blockfacts allb memchk (lhand(concl memchk))) THEN
      SUBGOAL_THEN `val(chk:int64) + 88 <= 2 EXP 64` ASSUME_TAC THENL
       [hsee_cert_nowrap_tac `chk:int64`; ALL_TAC])
      (MATCH_MP S2N_HSEE_CERTS_AT_MEM memat) THEN
    SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
     [REWRITE_TAC[w4] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `17413 <= val(bsize:int32)` ASSUME_TAC THENL
     [ACCEPT_TAC(REWRITE_RULE[gbs] cap); ALL_TAC] THEN
    SUBGOAL_THEN `s2n_scc_room_gcc13_O2 T (chain:(int64#byte list)list) =
                  s2n_chain_room (tls_cert_chain cert)` ASSUME_TAC THENL
     [REWRITE_TAC[S2N_HSEE_SCC_ROOM_CHAIN; mp]; ALL_TAC] THEN
    SUBGOAL_THEN `val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T
                    (chain:(int64#byte list)list) <= val(bsize:int32)`
     ASSUME_TAC THENL
     [HSEE_USE [`val(wc:int32) = 4`; `17413 <= val(bsize:int32)`;
                `s2n_scc_room_gcc13_O2 T (chain:(int64#byte list)list) =
                 s2n_chain_room (tls_cert_chain cert)`;
                `s2n_chain_room (tls_cert_chain cert) + 20 <= 17413`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `4 + s2n_scc_room_gcc13_O2 T
                    (chain:(int64#byte list)list) < 2 EXP 24` ASSUME_TAC THENL
     [HSEE_USE [`s2n_scc_room_gcc13_O2 T (chain:(int64#byte list)list) =
                 s2n_chain_room (tls_cert_chain cert)`;
                `s2n_chain_room (tls_cert_chain cert) + 20 <= 17413`] THEN
      ARITH_TAC;
      ALL_TAC])))))))))))))))))));;

let HSEE_CERT_ENV_TAC =
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    ASSUME_TAC (MATCH_MP S2N_HSEE_ENV_IDS th) THEN
    STRIP_ASSUME_TAC (MATCH_MP S2N_HSEE_CERT_ENV_SLOTS th)) THEN
  SUBGOAL_THEN `rc = word 0:int32` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1896))) s = rc`)
     (fun h1 ->
      hsl_with_asm (hsl_asm_is
        `read (memory :> bytes32 (word_add conn (word 1896))) s = word 0`)
       (fun h2 -> ACCEPT_TAC(TRANS (SYM h1) h2)));
    ALL_TAC];;

(* the lengths of the certificates of the chain are in range *)

let HSEE_CERT_WFCHAIN_TAC =
  hsl_with_asm (hsl_asm_is
    `MAP SND (chain:(int64#byte list)list) = tls_cert_chain cert`) (fun mp ->
  hsl_with_asm (fun th ->
    hsl_is_app "ALL" th && has_const_named "tls_cert_chain" (concl th) &&
    not(has_const_named "cdata" (concl th)) && not(is_forall (concl th)))
   (fun wf ->
    ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
      (MATCH_MP S2N_HSEE_ALL_MAP_SND (REWRITE_RULE[GSYM mp] wf)))));;

let hsee_cert_chain_fact_tm =
 `ALL (\((p:int64),(c:byte list)). LENGTH c < 2 EXP 32 /\
      ((cdata:int64->int64) p = word 0 ==> c = []) /\
      ALL (nonoverlapping (p,112))
       [word_sub (sp:int64) (word 528),528; (tlsb:int64),36; (conn:int64),4280;
        (bdata:int64),val (bsize:int32)] /\
      ALL (nonoverlapping (cdata p,LENGTH c))
       [word_sub (sp:int64) (word 528),528; (tlsb:int64),36; (conn:int64),4280;
        (bdata:int64),val (bsize:int32)])
     chain`;;
let HSEE_CERT_CHAIN_FACT_TAC =
  SUBGOAL_THEN hsee_cert_chain_fact_tm ASSUME_TAC THENL
   [MATCH_MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
      (ISPECL [`chain:(int64#byte list)list`;
       `\(p:int64) (c:byte list). 1 <= LENGTH c /\ LENGTH c < 2 EXP 24`;
       `\(p:int64) (c:byte list). ~((cdata:int64->int64) p = word 0)`;
       `\(p:int64) (c:byte list).
          ALL (nonoverlapping (p,112))
           [word_sub (sp:int64) (word(sk + n)),sk + n; (tlsb:int64),36;
            (conn:int64),4280; (bdata:int64),val (bsize:int32)] /\
          ALL (nonoverlapping (cdata p,LENGTH c))
           [word_sub (sp:int64) (word(sk + n)),sk + n; (tlsb:int64),36;
            (conn:int64),4280; (bdata:int64),val (bsize:int32)]`;
       `\(p:int64) (c:byte list). LENGTH c < 2 EXP 32 /\
          (cdata p = word 0 ==> c = []) /\
          ALL (nonoverlapping (p,112))
           [word_sub (sp:int64) (word 528),528; (tlsb:int64),36;
            (conn:int64),4280; (bdata:int64),val (bsize:int32)] /\
          ALL (nonoverlapping (cdata p,LENGTH c))
           [word_sub (sp:int64) (word 528),528; (tlsb:int64),36;
            (conn:int64),4280; (bdata:int64),val (bsize:int32)]`]
       S2N_HSEE_ALL_PAIR_STEP3)) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`p:int64`; `c:byte list`; `cdata:int64->int64`;
        `(word_sub (sp:int64) (word 528),528)`;
        `(word_sub (sp:int64) (word(sk + n)),sk + n)`;
        `(tlsb:int64,36)`; `(conn:int64,4280)`;
        `(bdata:int64,val(bsize:int32))`] S2N_HSEE_CERT_PAIR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

let hsee_cert_facts2 =
  hsee_slice64 1432 THEN
  SUBGOAL_THEN `word(cc DIV 2 EXP (8 * 1432)):int64 = chk` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1432))) s =
       word(cc DIV 2 EXP (8 * 1432))`) (fun h1 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1432))) s = chk`)
     (fun h2 -> ACCEPT_TAC(TRANS (SYM h1) h2)));
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (chk:int64,8) (chk,88)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`chk:int64`; `0`; `8`; `88`] S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(cc DIV 2 EXP (8 * 163)):byte) = 34` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is `word(cc DIV 2 EXP (8 * 163)):byte = word 34`)
      (fun th -> REWRITE_TAC[th] THEN CONV_TAC WORD_REDUCE_CONV);
    ALL_TAC];;

let hsee_cert_facts3 =
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC (MATCH_MP S2N_HSEE_CERT_ENV_SLOTS th));;


let HSEE_CERT_FACTS_TAC =
  hsee_cert_facts1 THEN HSEE_CERT_GAP_TAC THEN HSEE_CERT_ENV_TAC THEN
  HSEE_CERT_WFCHAIN_TAC THEN HSEE_CERT_CHAIN_FACT_TAC THEN
  hsee_cert_facts2 THEN hsee_cert_facts3;;

(* ------------------------------------------------------------------------- *)
(* The precondition of the theorem at the entry state: the conjuncts of the  *)
(* antecedent and the facts of the memory that the theorem asks.             *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_io_tac =
  SUBGOAL_THEN `wc = word(cc DIV 2 EXP (8 * 1900)):int32` ASSUME_TAC THENL
   [HSEE_EQ_FROM `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`
      `read (memory :> bytes32 (word_add conn (word 1900))) s =
       word(cc DIV 2 EXP (8 * 1900))`; ALL_TAC] THEN
  SUBGOAL_THEN `hwm = word(cc DIV 2 EXP (8 * 1904)):int32` ASSUME_TAC THENL
   [HSEE_EQ_FROM `read (memory :> bytes32 (word_add conn (word 1904))) s = hwm`
      `read (memory :> bytes32 (word_add conn (word 1904))) s =
       word(cc DIV 2 EXP (8 * 1904))`; ALL_TAC] THEN
  SUBGOAL_THEN `fl = word(cc DIV 2 EXP (8 * 1908)):byte` ASSUME_TAC THENL
   [HSEE_EQ_FROM `read (memory :> bytes8 (word_add conn (word 1908))) s = fl`
      `read (memory :> bytes8 (word_add conn (word 1908))) s =
       word(cc DIV 2 EXP (8 * 1908))`; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `wc = word(cc DIV 2 EXP (8 * 1900)):int32` then
      MP_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `hwm = word(cc DIV 2 EXP (8 * 1904)):int32` then
      MP_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `fl = word(cc DIV 2 EXP (8 * 1908)):byte` then
      MP_TAC th else NO_TAC) THEN
  DISCH_THEN(fun t3 -> DISCH_THEN(fun t2 -> DISCH_THEN(fun t1 ->
    REWRITE_TAC[t1;t2;t3;S2N_HSEE_IO_ID] THEN FIRST_ASSUM ACCEPT_TAC)));;

let hsee_cert_tables_tac =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
       has_const_named "EL" (concl th) &&
       has_const_named "bytes64" (concl th) &&
       has_const_named "bytes16" (concl th) = false &&
       has_const_named "word_add" (concl th) &&
       not(has_const_named "bytes8" (concl th))
     then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < 2`)) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
       has_const_named "EL" (concl th) &&
       has_const_named "bytes16" (concl th)
     then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < 2`)) else NO_TAC) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;


let hsee_cert_cb_tac =
  DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`; `imp "__tls_get_addr":int64`;
                `imp "memmove":int64`; `imp "memset":int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `cxv:num`;
                `conn:int64`; `cc:num`; `fl:byte`;
                `word(cc DIV 2 EXP
                      (8 * s2n_connection__actual_protocol_version)):byte`;
                `s2n_extension_send_bytes_gcc13_O2 cc
                   s2n_connection__extension_requests_received 3`;
                `s2n_extension_send_bytes_gcc13_O2 cc
                   s2n_connection__extension_requests_sent 3`]
         S2N_HSEE_CERT_CALLBACKS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      HSEE_USE [`pc + 1016080 + 205832 <= 2 EXP 64`] THEN ARITH_TAC];
    DISCH_THEN ACCEPT_TAC];;

let hsee_cert_room_tac =
  DISCH_THEN(LABEL_TAC "G") THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  hsl_with_asm (hsl_asm_is `val(word(cc DIV 2 EXP (8 * 163)):byte) = 34`)
   (fun av ->
    USE_THEN "G" MP_TAC THEN
    REWRITE_TAC[av; S2N_HSEE_CERT_ELS_ROOM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    HSEE_USE [`val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <=
               val(bsize:int32)`] THEN ARITH_TAC);;

let hsee_cert_bdata_tac =
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `~(bdata:int64 = word 0)`)) THEN ASM_REWRITE_TAC[];;

let rec hsee_cert_ant_close : tactic = fun g ->
  FIRST (map (fun t -> t THEN NO_TAC)
   [FIRST_ASSUM ACCEPT_TAC;
    hsee_when (fun w -> w = `528 <= val(sp:int64)`)
      (HSEE_USE [`sk + n <= val(sp:int64)`; `528 <= sk + n`] THEN ARITH_TAC);
    hsee_when (fun w -> w = `2 < 256`) ARITH_TAC;
    hsee_when (fun w -> is_imp w &&
                        lhand w = `33 < val(word(cc DIV 2 EXP
                                                 (8 * 163)):byte)`)
      hsee_cert_cb_tac;
    hsee_when (fun w -> hsee_fst_const w = "ALL" &&
                        not(has_const_named "cdata" w))
      (REWRITE_TAC[ARITH_RULE `8 * 2 = 16`; ALL] THEN REPEAT CONJ_TAC THEN
       HSEE_NOV_TAC 3);
    hsee_when (fun w -> is_forall w && has_const_named "nonoverlapping" w)
      (CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
       REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3);
    hsee_when (fun w -> is_imp w && lhand w = `~(chk:int64 = word 0)`)
      (DISCH_TAC THEN REPEAT CONJ_TAC THEN hsee_cert_ant_close);
    hsee_when (fun w -> is_imp w && lhand w = `~(cch:int64 = word 0)`)
      (DISCH_TAC THEN REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
       HSEE_NOV_TAC 3);
    hsee_when (fun w -> is_imp w && is_binary "<" (lhand w) &&
                        has_const_named "s2n_scc_room_gcc13_O2" (lhand w))
      hsee_cert_room_tac;
    hsee_when (fun w -> is_imp w && lhand w = `bdata:int64 = word 0`)
      hsee_cert_bdata_tac;
    hsee_when (fun w -> is_eq w &&
                        lhand w = `read (memory :> bytes (conn,4280)) s`)
      hsee_cert_io_tac;
    hsee_when (fun w -> w = `read (memory :> bytes
                                    (word_add conn (word 83),3)) s =
                             s2n_extension_send_bytes_gcc13_O2 cc 83 3`)
      (hsee_slice_tac 83 3);
    hsee_when (fun w -> w = `read (memory :> bytes
                                    (word_add conn (word 80),3)) s =
                             s2n_extension_send_bytes_gcc13_O2 cc 80 3`)
      (hsee_slice_tac 80 3);
    hsee_when (fun w -> is_forall w && has_const_named "EL" w &&
                        has_const_named "bytes16" w)
      hsee_cert_tables_tac;
    hsee_when (fun w -> is_imp w &&
                        lhand w = `~(chk:int64 = word 0) /\
                                   ~(cch:int64 = word 0)`)
      (DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC)])
  g;;

let HSEE_CERT_PRE_TAC =
  HSEE_CERT_INTRO_TAC THEN HSEE_CERT_FACTS_TAC THEN REPEAT CONJ_TAC THEN
  hsee_cert_ant_close;;


(* ------------------------------------------------------------------------- *)
(* The postcondition of the theorem at the final state: the successful       *)
(* outcome is the only one that the facts of the scope leave. The facts that *)
(* resolve the conditions of the theorem: the room for the message, the      *)
(* chain is not empty and the pointer to it is not NULL, the certificates    *)
(* are shorter than 2 EXP 24 and so is the list of the extensions.           *)
(* ------------------------------------------------------------------------- *)

let HSEE_CERT_POST_FACTS_TAC =
  SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 1)` ASSUME_TAC THENL
   [HSEE_USE [`val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <=
               val(bsize:int32)`] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~((cch:int64) = word 0 \/
                  chain:(int64#byte list)list = [])` ASSUME_TAC THENL
   [REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\(p,c). LENGTH c < 2 EXP 24)
                    (chain:(int64#byte list)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
      [`chain:(int64#byte list)list`;
       `\(p:int64) (c:byte list). 1 <= LENGTH c /\ LENGTH c < 2 EXP 24`;
       `\(p:int64) (c:byte list). LENGTH c < 2 EXP 24`]
      S2N_HSEE_ALL_PAIR_MONO)) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP 24 <= s2n_scc_room_gcc13_O2 T
                  (chain:(int64#byte list)list))` ASSUME_TAC THENL
   [HSEE_USE [`4 + s2n_scc_room_gcc13_O2 T (chain:(int64#byte list)list) <
               2 EXP 24`] THEN ARITH_TAC;
    ALL_TAC];;

let hsee_cert_is_frame th =
  hsl_is_app "MAYCHANGE" th && hsl_is_app "X18" th &&
  (try rand(concl th) = `s':armstate` with _ -> false);;

let hsee_cert_rcv83 =
 `s2n_extension_send_bytes_gcc13_O2 cc
    s2n_connection__extension_requests_received 3`;;

(* the postcondition and the frame of the theorem, resolved for the scope:  *)
(* the chain and key exists, the version is TLS 1.3, the room is there and  *)
(* the extension lists do not fail                                          *)

let HSEE_CERT_POST_SIMP_TAC =
  hsl_with_asm (hsl_asm_is `~(chk:int64 = word 0)`) (fun cne ->
  hsl_with_asm (hsl_asm_is `val(word(cc DIV 2 EXP (8 * 163)):byte) = 34`)
   (fun av34 ->
  hsl_with_asm (hsl_asm_is `~(val(bsize:int32) < val(wc:int32) + 1)`)
   (fun nr1 ->
  hsl_with_asm (hsl_asm_is
    `~((cch:int64) = word 0 \/ chain:(int64#byte list)list = [])`)
   (fun nch ->
  hsl_with_asm (hsl_asm_is
    `ALL (\(p,c). LENGTH c < 2 EXP 24) (chain:(int64#byte list)list)`)
   (fun lens ->
  hsl_with_asm (hsl_asm_is
    `val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <= val(bsize:int32)`)
   (fun room ->
  hsl_with_asm (hsl_asm_is
    `~(2 EXP 24 <= s2n_scc_room_gcc13_O2 T (chain:(int64#byte list)list))`)
   (fun lr ->
    let noerr =
      MP (SPECL [`word(cc DIV 2 EXP (8 * 163)):byte`; hsee_cert_rcv83;
                 `chain:(int64#byte list)list`; `val(wc:int32)`;
                 `val(bsize:int32)`] S2N_HSEE_CERT_NOERR)
         (CONJ av34 (CONJ lens room)) in
    let n33 = EQT_INTRO(ARITH_RULE `33 < 34`) in
    FIRST_X_ASSUM(fun th ->
      if has_const_named "COND" (concl th) &&
         can (find_term (fun t -> t = `s':armstate`)) (concl th) &&
         hsl_is_app "X0" th && not(hsl_is_app "MAYCHANGE" th)
      then
        let p1 = REWRITE_RULE[noerr] th in
        let p2 = REWRITE_RULE[EQF_INTRO cne; EQF_INTRO nr1; EQF_INTRO nch;
                              av34; n33] p1 in
        ASSUME_TAC(REWRITE_RULE[S2N_HSEE_CERT_NOSEND;
                                S2N_HSEE_CERT_LIST_LENGTH; EQF_INTRO lr] p2)
      else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if hsee_cert_is_frame th then
        ASSUME_TAC(REWRITE_RULE[EQF_INTRO cne; av34; EQF_INTRO nr1;
                                COND_CLAUSES] th)
      else NO_TAC))))))));;

(* ------------------------------------------------------------------------- *)
(* The frame of the theorem as regions: the bytes outside it are kept; the   *)
(* regions are inside the connection, the blob of handshake.io, or apart     *)
(* from the allocator's regions; the allocator's state keeps representing    *)
(* the memory.                                                               *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_k8 = CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP);;
let hsee_cert_k64 = CONJUNCT1 S2N_HSL_FRAME_KEEP
and hsee_cert_k32 = CONJUNCT1(CONJUNCT2 S2N_HSL_FRAME_KEEP);;

let hsee_cert_wfull =
 `[word_sub (sp:int64) (word 528),528;
   word_add bdata (word(val(wc:int32))),val(bsize:int32) - val wc;
   word_add conn (word 1900),9; word_add conn (word 80),3; tlsb:int64,36]`;;

let HSEE_CERT_POST_FRAME_TAC =
  SUBGOAL_THEN
  (subst [hsee_cert_wfull,`W:(int64#num)list`]
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'`) ASSUME_TAC THENL
  [FIRST_ASSUM(fun th -> if hsee_cert_is_frame th then MP_TAC th
                         else NO_TAC) THEN
   REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
   ALL_TAC] THEN
  SUBGOAL_THEN
  (subst [hsee_cert_wfull,`W:(int64#num)list`]
   `!a:int64. ALL (nonoverlapping (a,1)) W
              ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`)
  ASSUME_TAC THENL
  [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
   MP_TAC(SPECL [hsee_cert_wfull; `a:int64`; `s:armstate`; `s':armstate`]
            hsee_cert_k8) THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM(fun th -> if try rand(rator(concl th)) = `s:armstate` &&
              hsl_is_app "MAP" th with _ -> false then ACCEPT_TAC th
              else NO_TAC)];
     DISCH_THEN ACCEPT_TAC];
   ALL_TAC];;

let HSEE_CERT_POST_CONTAINED_TAC =
  SUBGOAL_THEN `contained (word_add (bdata:int64) (word(val(wc:int32))),
                           val(bsize:int32) - val wc) (bdata,val bsize)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THENL
     [HSEE_USE [`val(wc:int32) <= val(hwm:int32)`;
                `val(hwm:int32) <= val(bsize:int32)`] THEN ARITH_TAC;
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun (k,m) ->
     SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`;
                          mk_small_numeral m,`m:num`]
        `contained (word_add (conn:int64) (word k),m) (conn,4280)`)
       ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC])
   [1900,9; 80,3] THEN
  SUBGOAL_THEN
  (subst [hsee_cert_wfull,`W:(int64#num)list`]
   `ALL (\w. ALL (nonoverlapping w) (regions:(int64#num)list) \/
             EX (contained w) ((live:H->(int64#num)list) h)) W`)
  ASSUME_TAC THENL
  [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
    [DISJ1_TAC THEN MATCH_MP_TAC S2N_HSEE_ALL_NOV_CONT THEN
     EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ2_TAC THEN MATCH_MP_TAC S2N_HSEE_EX_CONT_LIVE THEN
     EXISTS_TAC `(bdata:int64,val(bsize:int32))` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ2_TAC THEN MATCH_MP_TAC S2N_HSEE_EX_CONT_LIVE THEN
     EXISTS_TAC `(conn:int64,4280)` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ2_TAC THEN MATCH_MP_TAC S2N_HSEE_EX_CONT_LIVE THEN
     EXISTS_TAC `(conn:int64,4280)` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
   ALL_TAC];;

let hsee_cert_is_agree th =
  try is_forall(concl th) && has_const_named "bytes8" (concl th) &&
      has_const_named "ALL" (concl th) &&
      not(has_const_named "MAYCHANGE" (concl th))
  with _ -> false;;

let HSEE_CERT_POST_HEAP_TAC =
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) h s'` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
     hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      hsl_with_asm hsee_cert_is_agree (fun ag ->
       hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
                               has_const_named "EX" (concl th) &&
                               has_const_named "contained" (concl th))
        (fun win ->
          ACCEPT_TAC(MATCH_MP S2N_HSL_HEAP_KEEP
            (CONJ am (CONJ hr (CONJ win ag))))))));
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The fields of handshake.io that the handler keeps (the blob, its size,    *)
(* the read cursor), the 4 header bytes at the start of the blob.            *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_map_asm =
  hsl_with_asm (fun th -> try rand(rator(concl th)) = `s:armstate` &&
                              hsl_is_app "MAP" th with _ -> false)
    (fun th -> ACCEPT_TAC th);;

let hsee_cert_contained_field k m =
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`; mk_small_numeral m,`m:num`]
    `contained (word_add (conn:int64) (word k),(m:num)) (conn,4280)`)
   ASSUME_TAC THENL [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC;
                     ALL_TAC];;

let hsee_cert_kept64 k =
  hsee_cert_contained_field k 8 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes64 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes64 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_cert_wfull;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_cert_k64) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;
        hsee_cert_map_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_cert_kept32 k =
  hsee_cert_contained_field k 4 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes32 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes32 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_cert_wfull;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_cert_k32) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;
        hsee_cert_map_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_cert_kept8 k =
  hsee_cert_contained_field k 1 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes8 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes8 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_cert_wfull;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_cert_k8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;
        hsee_cert_map_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_cert_hdr_tac =
  SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is `wc = word 4:int32`) (fun th ->
      REWRITE_TAC[th] THEN CONV_TAC WORD_REDUCE_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (bdata:int64,4) (bdata,val(bsize:int32))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`bdata:int64`; `0`; `4`; `val(bsize:int32)`]
             S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    HSEE_USE [`val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <=
               val(bsize:int32)`; `val(wc:int32) = 4`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(bdata:int64,4)) s' =
                read (memory :> bytes(bdata,4)) s` ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_cert_wfull; `bdata:int64`; `4`; `s:armstate`;
                  `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN
        FIRST_ASSUM(fun th -> if concl th = `val(wc:int32) = 4` then
                       REWRITE_TAC[th] else NO_TAC) THEN
        REPEAT CONJ_TAC THENL
         [HSEE_NOV_TAC 3;
          MATCH_MP_TAC S2N_HSEE_NOV_HEAD THEN
          EXISTS_TAC `val(bsize:int32)` THEN
          REPEAT CONJ_TAC THENL
           [ARITH_TAC;
            HSEE_USE [`val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <=
                       val(bsize:int32)`; `val(wc:int32) = 4`] THEN
            ARITH_TAC;
            HSEE_USE [`val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <=
                       val(bsize:int32)`; `val(wc:int32) = 4`] THEN
            ARITH_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          HSEE_NOV_TAC 3; HSEE_NOV_TAC 3; HSEE_NOV_TAC 3];
        hsee_cert_map_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The successful outcome: the message that the handler wrote is the         *)
(* Certificate message of the chain, which is legal for the last ClientHello *)
(* (and the flight is the event that the machine allows).                    *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_body =
 `tls_certificate ([],s2n_scc_entries_gcc13_O2 []
                         (chain:(int64#byte list)list))`;;

let hsee_cert_m =
 `tls_handshake (tls_msg_certificate,
    tls_certificate ([],s2n_scc_entries_gcc13_O2 []
                          (chain:(int64#byte list)list)))`;;

(* the facts that the theorem gives about the written bytes, with the        *)
(* message of the theorem as the body of the RFC side                        *)

let HSEE_CERT_STRIP_TAC =
  hsl_with_asm (hsl_asm_is `val(word(cc DIV 2 EXP (8 * 163)):byte) = 34`)
   (fun av34 ->
    let msg = MP (SPECL [`word(cc DIV 2 EXP (8 * 163)):byte`;
                         `chain:(int64#byte list)list`] S2N_HSEE_CERT_MSG)
                 av34 in
    FIRST_X_ASSUM(fun th ->
      if has_const_named "s2n_scs_message_gcc13_O2" (concl th) &&
         is_conj(concl th) && hsl_is_app "X0" th
      then STRIP_ASSUME_TAC(REWRITE_RULE[msg] th) else NO_TAC) THEN
    ASSUME_TAC (SPEC `chain:(int64#byte list)list` S2N_HSEE_CERT_MSG_LENGTH));;

(* the legality of the chain for the ClientHello: the wf facts and the       *)
(* certificate the server has chosen                                         *)

let HSEE_CERT_LEGAL_TAC =
  hsl_with_asm (hsl_asm_is `tls_ms_ch (tls_ev_msgs tr) = SOME ch`) (fun hch ->
  hsl_with_asm (hsl_asm_is `tls_cert_legal cfg ch cert sg`) (fun legal ->
  hsl_with_asm (hsl_asm_is
    `MAP SND (chain:(int64#byte list)list) = tls_cert_chain cert`) (fun mp ->
  hsl_with_asm (hsl_asm_is `~(chain:(int64#byte list)list = [])`) (fun nn ->
  hsl_with_asm (hsl_asm_is
    `ALL (\c. 1 <= LENGTH c /\ LENGTH c < 2 EXP 24) (tls_cert_chain cert)`)
   (fun wf ->
  hsl_with_asm (hsl_asm_is
    `4 + s2n_scc_room_gcc13_O2 T (chain:(int64#byte list)list) < 2 EXP 24`)
   (fun rm ->
    let lg = MP (SPECL [`cfg:tls_cfg`; `tls_ev_msgs tr`;
                        `ch:tls_client_hello`; `cert:tls_cert`; `sg:int16`;
                        `chain:(int64#byte list)list`] S2N_HSEE_CERT_LEGAL)
               (end_itlist CONJ [hch; legal; mp; nn; wf; rm]) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS lg)))))));;

(* the trace extended with the message is still an invariant state of the    *)
(* abstract machine                                                          *)

let hsee_cert_r = `HandshakeEvent SendCertificate`;;

let HSEE_CERT_INV_FACT_TAC =
  hsl_with_asm (hsl_asm_is
    `tls_certificate_wf ([],s2n_scc_entries_gcc13_O2 []
                              (chain:(int64#byte list)list))`) (fun wf ->
  hsl_with_asm (hsl_asm_is
    `tls_handshake_wf (tls_msg_certificate,
       tls_certificate ([],s2n_scc_entries_gcc13_O2 []
                             (chain:(int64#byte list)list)))`) (fun hswf ->
  hsl_with_asm (hsl_asm_is
    `tls_srv_cert_ok cfg (tls_ev_msgs tr)
       ([],s2n_scc_entries_gcc13_O2 [] (chain:(int64#byte list)list))`)
   (fun cok ->
  hsl_with_asm (hsl_asm_is
    `tls_inv_abs P cfg (TlsGhost ss tr [] ri ro R rest S inp)`) (fun inv0 ->
  hsl_with_asm (hsl_asm_is `tls_prefix_len (tls_ev_msgs tr)`) (fun plen ->
  hsl_with_asm (hsl_asm_is
    `tls_srv_next_event tr (s2n_hsl_send_ev tls_msg_certificate F)`)
   (fun nx ->
    let ev = MP (SPEC hsee_cert_body S2N_HSEE_CERT_EVENT) hswf in
    let ok = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                        `tls_ev_msgs tr`; `[]:byte list`;
                        `s2n_scc_entries_gcc13_O2 []
                           (chain:(int64#byte list)list)`] S2N_HSEE_CERT_OK)
                (end_itlist CONJ [wf; hswf; cok]) in
    let nonh = SPEC hsee_cert_body S2N_HSEE_CERT_NONHELLO in
    let inv = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                         `tr:tls_ev list`; `ri:tls_rec list`;
                         `ro:tls_rec list`; `R:byte list`;
                         `rest:byte list`; `S:byte list`; `inp:byte list`;
                         hsee_cert_m; hsee_cert_r] TLS_INV_ABS_MSG_FLIGHT)
                (end_itlist CONJ [inv0;
                   REWRITE_RULE[S2N_HSEE_SEND_EV_CERT] nx; ev; nonh; plen;
                   ok]) in
    MAP_EVERY ASSUME_TAC [inv; ev]))))));;

(* ------------------------------------------------------------------------- *)
(* The frame of the contract from that of the theorem: the stack window is   *)
(* widened, and the regions of the frame are inside the regions of the       *)
(* contract.                                                                 *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_c2 =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
  MAYCHANGE [memory :> bytes(word_sub (sp:int64) (word 528),528);
             memory :> bytes(word_add (bdata:int64) (word(val(wc:int32))),
                             val(bsize:int32) - val wc);
             memory :> bytes(word_add (conn:int64) (word 1900),9);
             memory :> bytes(word_add conn (word 80),3);
             memory :> bytes(tlsb:int64,36)]`;;

let HSEE_CERT_FRAME_TAC =
  SUBGOAL_THEN `EX (contained (word_add (bdata:int64) (word(val(wc:int32))),
                               val(bsize:int32) - val(wc:int32)))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(word_add (bdata:int64) (word(val(wc:int32))),
                     val(bsize:int32) - val(wc:int32))`;
                   `(bdata:int64,val(bsize:int32))`;
                   `regions:(int64#num)list`] S2N_HSL_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (k,m) ->
     SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`;
                          mk_small_numeral m,`m:num`]
        `EX (contained (word_add (conn:int64) (word (k:num)),(m:num)))
            (regions:(int64#num)list)`) ASSUME_TAC THENL
      [MP_TAC(ISPECL [subst [mk_small_numeral k,`k:num`;
                             mk_small_numeral m,`m:num`]
                        `(word_add (conn:int64) (word (k:num)),(m:num))`;
                      `(conn:int64,4280)`; `regions:(int64#num)list`]
                S2N_HSL_EX_CONTAINED_SUB) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC])
   [1900,9; 80,3] THEN
  W(fun (asl,w) ->
    let cwin = subst [`(word_sub (sp:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (sp:int64) (word 528),528)`] hsee_cert_c2 in
    let fc = rator(rator w) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN (mk_comb(mk_comb(hsee_cert_c2,`s:armstate`),`s':armstate`))
     (fun c2th ->
      SUBGOAL_THEN (mk_comb(mk_comb(hsl_subsumed_tm,hsee_cert_c2),cwin))
       (fun sub1 ->
        SUBGOAL_THEN (mk_comb(mk_comb(hsl_subsumed_tm,cwin),fc))
         (fun sub2 ->
           ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
             (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ c2th sub1))
                   sub2))))) THENL
     [FIRST_ASSUM(fun th ->
        if hsee_cert_is_frame th && has_const_named "MAP" (concl th)
        then MP_TAC th else NO_TAC) THEN
      REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC S2N_HSEE_STACK_SUBSUME THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ALLOC_SUBSUMED_TAC idem);;

(* ------------------------------------------------------------------------- *)
(* The state after the handler: the io predicate (the header and the body    *)
(* in handshake.io), the stuffer (cursors and high water mark), the rest of  *)
(* the invariant from the blindness hypothesis.                              *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_post_io_tac =
  REWRITE_TAC[s2n_srv_io_hmsg; s2n_srv_io_msg] THEN
  CONJ_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1896))) s' =
       read (memory :> bytes32 (word_add conn (word 1896))) s`)
     (fun kept ->
      hsl_with_asm (hsl_asm_is
        `read (memory :> bytes32 (word_add conn (word 1896))) s = rc`)
       (fun gh ->
        hsl_with_asm (hsl_asm_is `rc = word 0:int32`) (fun rc0 ->
          REWRITE_TAC[kept; gh; rc0])));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [hsl_with_asm (fun th ->
       try is_eq(concl th) &&
           lhand(concl th) =
           `read (memory :> bytes32 (word_add conn (word 1900))) s'`
       with _ -> false) (fun wc' ->
      hsl_with_asm (hsl_asm_is `wc = word 4:int32`) (fun wc4 ->
        REWRITE_TAC[wc'; wc4; LENGTH_APPEND] THEN
        CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN
        REWRITE_TAC[WORD_ADD]));
    ALL_TAC] THEN
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`)
   (fun kept ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
     (fun gh ->
      REWRITE_TAC[kept; gh; LENGTH_APPEND; S2N_HSEE_BYTELIST_APPEND] THEN
      CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN
      CONJ_TAC THENL
       [hsl_with_asm (hsl_asm_is
          `read (memory :> bytes(bdata:int64,4)) s' =
           read (memory :> bytes(bdata,4)) s`) (fun hk ->
        hsl_with_asm (fun th ->
          try is_eq(concl th) && has_const_named "bytelist" (concl th) &&
              lhand(concl th) =
              `read (memory :> bytelist
                (read (memory :> bytes64 (word_add conn (word 1872))) s,
                 4)) s`
          with _ -> false) (fun pre ->
          ACCEPT_TAC(TRANS (MATCH_MP S2N_HSEE_BYTELIST_KEPT hk)
                           (REWRITE_RULE[gh] pre))));
        hsl_with_asm (fun th ->
          try is_eq(concl th) && has_const_named "bytelist" (concl th) &&
              has_const_named "s2n_scc_entries_gcc13_O2" (concl th) &&
              rand(lhand(concl th)) = `s':armstate`
          with _ -> false) (fun tl ->
          hsl_with_asm (hsl_asm_is `val(wc:int32) = 4`) (fun v4 ->
            ACCEPT_TAC(REWRITE_RULE[v4] tl)))]));;

(* the cursors after the write: the write cursor wc + len, the high water    *)
(* mark the larger of the old and the end; the fields of the blob are kept   *)

let hsee_cert_len =
 `LENGTH (tls_certificate ([],s2n_scc_entries_gcc13_O2 []
                                (chain:(int64#byte list)list)))`;;

let hsee_cert_stuffer_tac =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`) (fun k1 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
   (fun g1 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s' =
     read (memory :> bytes32 (word_add conn (word 1880))) s`) (fun k2 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun g2 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1896))) s' =
     read (memory :> bytes32 (word_add conn (word 1896))) s`) (fun k3 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1896))) s = rc`)
   (fun g3 ->
  hsl_with_asm (hsl_asm_is `rc = word 0:int32`) (fun rc0 ->
  hsl_with_asm (fun th ->
    try is_eq(concl th) &&
        lhand(concl th) =
        `read (memory :> bytes32 (word_add conn (word 1900))) s'`
    with _ -> false) (fun wc' ->
  hsl_with_asm (fun th ->
    try is_eq(concl th) &&
        lhand(concl th) =
        `read (memory :> bytes32 (word_add conn (word 1904))) s'`
    with _ -> false) (fun hwm' ->
    REWRITE_TAC[k1; g1; k2; g2; k3; g3; rc0; wc'; hwm'] THEN
    MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (subst [hsee_cert_len,`blen:num`]
                  `val(word_add (wc:int32) (word blen)) = val wc + blen`)
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_VAL_ADD32 THEN
      HSEE_USE [`val(wc:int32) = 4`;
                `val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <=
                 val(bsize:int32)`;
                subst [hsee_cert_len,`blen:num`]
                  `blen = 4 + s2n_scc_room_gcc13_O2 T chain`;
                `val(bsize:int32) < 2 EXP 32`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (subst [hsee_cert_len,`blen:num`]
                  `val(word (MAX (val(hwm:int32)) (val(wc:int32) + blen)):
                            int32) =
                   MAX (val hwm) (val wc + blen)`)
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_VAL_WORD32 THEN REWRITE_TAC[MAX] THEN
      COND_CASES_TAC THEN
      HSEE_USE [`val(wc:int32) = 4`;
                `val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <=
                 val(bsize:int32)`;
                subst [hsee_cert_len,`blen:num`]
                  `blen = 4 + s2n_scc_room_gcc13_O2 T chain`;
                `val(bsize:int32) < 2 EXP 32`;
                `val(hwm:int32) < 2 EXP 32`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    hsl_with_asm (hsl_asm_is
      (subst [hsee_cert_len,`blen:num`]
        `val(word_add (wc:int32) (word blen)) = val wc + blen`)) (fun f1 ->
    hsl_with_asm (hsl_asm_is
      (subst [hsee_cert_len,`blen:num`]
        `val(word (MAX (val(hwm:int32)) (val(wc:int32) + blen)):int32) =
         MAX (val hwm) (val wc + blen)`)) (fun f2 ->
    REWRITE_TAC[VAL_WORD_0; LE_0; f1; f2])) THEN
    REPEAT CONJ_TAC THENL
     [HSEE_USE [`val(wc:int32) = 4`] THEN ARITH_TAC;
      HSEE_USE [`val(wc:int32) = 4`;
                `val(wc:int32) + 16 + s2n_scc_room_gcc13_O2 T chain <=
                 val(bsize:int32)`;
                subst [hsee_cert_len,`blen:num`]
                  `blen = 4 + s2n_scc_room_gcc13_O2 T chain`;
                `val(hwm:int32) <= val(bsize:int32)`] THEN ARITH_TAC;
      DISCH_TAC THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC])))))))));;

(* the part of the invariant that the handler does not write: the bytes of   *)
(* the entry state outside the footprint W of the foot are kept (the frame   *)
(* of the theorem lies in W), so the blindness hypothesis gives it at s'     *)

let hsee_cert_wblind =
 `[word_sub (sp:int64) (word(sk + n)),sk + n; tlsb:int64,36;
   word_add bdata (word(val(wc:int32))),val(bsize:int32) - val wc;
   word_add (conn:int64) (word 1900),9; word_add conn (word 80),3]`;;

let hsee_cert_ag_tac =
  SUBGOAL_THEN
   (subst [hsee_cert_wblind,`W:(int64#num)list`]
    `!a:int64. ALL (nonoverlapping (a,1)) W
               ==> read (memory :> bytes8 a) s' =
                   read (memory :> bytes8 a) s`)
   ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    hsl_with_asm hsee_cert_is_agree (fun ag ->
      MATCH_MP_TAC ag THEN REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      HSEE_NOV_TAC 3);
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The rest of the invariant at the state after the write: the blindness     *)
(* hypothesis gives it at s' for the entry ghost state. With the Certificate *)
(* message in flight (S2N_HSL_REST_MSG excludes it) the stored choice must   *)
(* also have the chain of the message just written. The chain that the       *)
(* handler read at s is that of memory at s' (its structs and bytes are      *)
(* apart from the frame), and the certificates of the configuration that     *)
(* the pointer to the chain and key selects have the chain of memory at s'   *)
(* (s2n_certs_rel of s2n_cfg_rel, which the rest has at s'), which is unique *)
(* (S2N_HSEE_CERT_TIE).                                                      *)
(* ------------------------------------------------------------------------- *)

let hsee_cert_w1 =
 `[word_sub (sp:int64) (word 528),528; (tlsb:int64),36; (conn:int64),4280;
   (bdata:int64),val (bsize:int32)]`;;

let hsee_cert_tie_tm =
  subst [hsee_cert_m,`MM:byte list`]
   `(?m'. MEM m' (APPEND (tls_ev_msgs tr) [MM]) /\ ~(m' = []) /\
          HD m' = tls_msg_certificate)
    ==> ~(tls_ms_cert (APPEND (tls_ev_msgs tr) [MM]) = NONE) /\
        ALL (\cert'. tls_opt_chain
                       (tls_ms_cert (APPEND (tls_ev_msgs tr) [MM])) =
                     tls_cert_chain cert')
            (s2n_certs_at
              (s2n_default_certs (read (memory :> bytes64
                (word_add (conn:int64) (word 8))) (s':armstate)) s')
              (tls_cfg_certs (cfg:tls_cfg))
              (read (memory :> bytes64 (word_add conn (word 1432))) s'))`;;

let hsee_cert_tie_proof crel lens5 =
  let args = snd(strip_comb(concl crel)) in
  let pkv,ka,kl,schemes,ds,cs = el 0 args,el 1 args,el 2 args,el 3 args,
                                el 4 args,el 5 args in
  (* the chain at s' *)
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1432))) s' = chk`
   ASSUME_TAC THENL
   [hsee_cert_kept64 1432 THEN
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1432))) s' =
       read (memory :> bytes64 (word_add conn (word 1432))) s`)
     (fun k ->
      hsl_with_asm (hsl_asm_is
        `read (memory :> bytes64 (word_add conn (word 1432))) s = chk`)
       (fun g -> REWRITE_TAC[k; g]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (chk:int64) (word 0))) s' = cch`
   ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD_0] THEN
    MP_TAC(SPECL [hsee_cert_wfull; `chk:int64`; `s:armstate`; `s':armstate`]
                 hsee_cert_k64) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;
        hsee_cert_map_asm];
      ALL_TAC] THEN
    hsl_with_asm (hsl_asm_is `read (memory :> bytes64 chk) s = cch`)
     (fun g -> DISCH_THEN(fun k -> REWRITE_TAC[k; g]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_scc_chain_gcc13_O2 (cdata:int64->int64)
      (word_add (cch:int64) (word 8)) (chain:(int64#byte list)list) s'`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`chain:(int64#byte list)list`; `cdata:int64->int64`;
                  `word_add (cch:int64) (word 8)`; hsee_cert_w1;
                  hsee_cert_wfull; `s:armstate`; `s':armstate`]
                 S2N_HSEE_CHAIN_AGREE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;
        MP_TAC(SPECL [`chain:(int64#byte list)list`;
          `\(p:int64) (c:byte list). LENGTH c < 2 EXP 32 /\
            ((cdata:int64->int64) p = word 0 ==> c = []) /\
            ALL (nonoverlapping (p,112)) [word_sub (sp:int64) (word 528),528;
              (tlsb:int64),36; (conn:int64),4280;
              (bdata:int64),val (bsize:int32)] /\
            ALL (nonoverlapping (cdata p,LENGTH c))
              [word_sub (sp:int64) (word 528),528; (tlsb:int64),36;
               (conn:int64),4280; (bdata:int64),val (bsize:int32)]`;
          `\(p:int64) (c:byte list).
            ALL (nonoverlapping (p,s2n_cert_size))
              [word_sub (sp:int64) (word 528),528; (tlsb:int64),36;
               (conn:int64),4280; (bdata:int64),val (bsize:int32)] /\
            ALL (nonoverlapping ((cdata:int64->int64) p,LENGTH c))
              [word_sub (sp:int64) (word 528),528; (tlsb:int64),36;
               (conn:int64),4280; (bdata:int64),val (bsize:int32)]`]
          S2N_HSEE_ALL_PAIR_MONO) THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
          DISCH_THEN ACCEPT_TAC];
        REWRITE_TAC[ALL; EX; CONTAINED_REFL] THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  hsl_with_asm (hsl_asm_is
    `tls_certificate_wf ([],s2n_scc_entries_gcc13_O2 []
                            (chain:(int64#byte list)list))`) (fun wf ->
  hsl_with_asm (hsl_asm_is
    `tls_handshake_wf (tls_msg_certificate,
       tls_certificate ([],s2n_scc_entries_gcc13_O2 []
                             (chain:(int64#byte list)list)))`) (fun hswf ->
    REWRITE_TAC[MP (SPECL [`tls_ev_msgs tr`; `[]:byte list`;
                  `s2n_scc_entries_gcc13_O2 [] (chain:(int64#byte list)list)`]
                  S2N_HSEE_MS_CERT_APPEND) (CONJ wf hswf);
                tls_opt_chain; S2N_HSEE_SCC_ENTRIES_FST;
                option_DISTINCT])) THEN
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add (conn:int64) (word 1432))) s' = chk`)
   (fun k -> REWRITE_TAC[k]) THEN
  MP_TAC(SPECL [pkv; ka; kl; schemes; ds; cs; `chk:int64`; `cch:int64`;
                `chain:(int64#byte list)list`; `cdata:int64->int64`;
                `s':armstate`] S2N_HSEE_CERT_TIE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ACCEPT_TAC crel;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> if hsl_is_app "s2n_scc_chain_gcc13_O2" th &&
                              rand(concl th) = `s':armstate`
                  then ACCEPT_TAC th else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_HSEE_ALL_SND THEN
      MP_TAC(SPECL [`chain:(int64#byte list)list`;
        `\(p:int64) (c:byte list). 1 <= LENGTH c /\ LENGTH c < 2 EXP 24`;
        `\(p:int64) (c:byte list). LENGTH c < 2 EXP 32`]
        S2N_HSEE_ALL_PAIR_MONO) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
        DISCH_THEN ACCEPT_TAC];
      ACCEPT_TAC lens5];
    DISCH_THEN ACCEPT_TAC];;

let hsee_cert_rest_tac =
  hsl_with_asm (hsl_is_app "s2n_hsl_blind") (fun bl ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
   (fun g1 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun g2 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`)
   (fun g3 ->
  hsl_with_asm (fun th ->
    try is_forall(concl th) && has_const_named "bytes8" (concl th) &&
        has_const_named "ALL" (concl th) &&
        can (find_term (fun t -> t = `sk:num`)) (concl th)
    with _ -> false) (fun ag ->
  hsl_with_asm (hsl_asm_is `tls_prefix_len (tls_ev_msgs tr)`) (fun plen ->
  hsl_with_asm (hsl_asm_is `tls_sent_sh (tls_ev_msgs tr)`) (fun ssh ->
  hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
    let bl' = REWRITE_RULE[s2n_hsl_blind; g1; g2; g3] bl in
    let rest_s' = CONV_RULE(DEPTH_CONV BETA_CONV)
                    (MP (SPEC `s':armstate` bl') ag) in
    let cj = CONJUNCTS(REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in;
                s2n_srv_heap; s2n_hsl_int_core_nohio; tls_g_tr; tls_g_fl;
                tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                tls_g_inp; APPEND_NIL] rest_s') in
    let crel0 = find (fun th -> hsl_is_app "s2n_cfg_rel" th) cj in
    let crel = find (fun th -> has_const_named "s2n_certs_rel" (concl th))
      (CONJUNCTS(REWRITE_RULE[s2n_cfg_rel; LET_DEF; LET_END_DEF] crel0)) in
    let ch' = find (fun th -> hsl_is_app "s2n_int_choice" th) cj in
    let lens5 = MATCH_MP S2N_HSEE_CFG_REL_LEN32 crel0 in
    let nonh = SPEC hsee_cert_body S2N_HSEE_CERT_NONHELLO in
    let args = [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`;
                `blkv:num->int64->num option`;
                `aeadv:num->int64->(num#byte list)option`;
                `cipv:num->int64->C option`;
                `kv:num->int64->kex_obj option`; `P:tls_prims`;
                `cfg:tls_cfg`; `conn:int64`; `recvf:int64`; `sendf:int64`;
                `rctx:int64`; `sctx:int64`; `io:int64`; `iol:num`;
                `inpf:num->byte list`; `outpf:num->byte list`;
                `live:H->(int64#num)list`; `h:H`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `inp:byte list`; hsee_cert_m; `s':armstate`] in
    SUBGOAL_THEN hsee_cert_tie_tm (fun tie ->
      let new_ch = MP (SPECL [`cfg:tls_cfg`; `conn:int64`;
                              `tls_ev_msgs tr`; hsee_cert_m; `s':armstate`]
                        S2N_HSEE_INT_CHOICE_CERT)
                      (end_itlist CONJ [nonh; ne; ch'; tie]) in
      ACCEPT_TAC(MP (SPECL args S2N_HSEE_REST_CERT)
        (end_itlist CONJ [nonh; plen; ssh; rest_s'; new_ch]))) THEN
    hsee_cert_tie_proof crel lens5))))))));;

(* ------------------------------------------------------------------------- *)
(* The goal of the contract after the successful write: the flight (the     *)
(* message in handshake.io, the trace extended), the frame                   *)
(* ------------------------------------------------------------------------- *)

let HSEE_CERT_STRUCT_TAC =
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `h:H` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
       CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
         CONJ_TAC THENL [hsee_keepo_tac; ALL_TAC] THEN
         EXISTS_TAC `ss:byte list` THEN EXISTS_TAC hsee_cert_body THEN
         REPEAT CONJ_TAC]]]];
    HSEE_CERT_FRAME_TAC];;

let hsee_cert_flags_tac =
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes8 (word_add conn (word 1908))) s = fl`) (fun g ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes8 (word_add conn (word 1908))) s' = fl`) (fun k ->
    REWRITE_TAC[g; k] THEN DISCH_THEN ACCEPT_TAC));;

let HSEE_CERT_INV_TAC =
  REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if hsl_is_app "tls_inv_abs" th && has_const_named "EvMsg" (concl th)
      then ACCEPT_TAC th else NO_TAC);
    hsee_cert_ag_tac THEN hsee_cert_rest_tac;
    hsee_cert_stuffer_tac;
    HSEE_HIO_KEEP_TAC hsee_cert_flags_tac];;

(* ------------------------------------------------------------------------- *)
(* The postcondition and the frame of the contract from those of the         *)
(* theorem.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HSEE_CERT_POST_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN HSEE_CERT_FOOT_TAC THEN
  HSEE_PRE_FACTS_TAC THEN HSEE_FIELDS_TAC THEN HSEE_CERT_FACTS_TAC THEN
  HSEE_CERT_POST_FACTS_TAC THEN HSEE_CERT_POST_SIMP_TAC THEN
  HSEE_CERT_POST_FRAME_TAC THEN HSEE_CERT_POST_CONTAINED_TAC THEN
  HSEE_CERT_POST_HEAP_TAC THEN
  hsee_cert_kept64 1872 THEN hsee_cert_kept32 1880 THEN
  hsee_cert_kept32 1896 THEN hsee_cert_kept32 1884 THEN
  hsee_cert_kept8 1888 THEN
  hsee_cert_kept64 1752 THEN hsee_cert_kept32 1760 THEN
  hsee_cert_kept32 1764 THEN hsee_cert_kept8 1768 THEN
  hsee_cert_kept32 1776 THEN hsee_cert_kept32 1780 THEN
  hsee_cert_kept32 1784 THEN hsee_cert_kept8 1788 THEN
  hsee_cert_kept32 2028 THEN hsee_cert_kept32 2032 THEN
  hsee_cert_kept32 2060 THEN hsee_cert_kept32 1660 THEN
  hsee_cert_kept64 1712 THEN hsee_cert_kept32 1736 THEN
  hsee_cert_kept32 1740 THEN hsee_cert_kept32 1696 THEN
  hsee_cert_kept32 1792 THEN hsee_cert_kept64 1672 THEN
  hsee_cert_kept32 1700 THEN
  hsee_cert_hdr_tac THEN
  HSEE_CERT_STRIP_TAC THEN HSEE_CERT_LEGAL_TAC THEN
  HSEE_CERT_INV_FACT_TAC THEN
  HSEE_CERT_STRUCT_TAC THENL
   [REFL_TAC; hsee_cert_post_io_tac; HSEE_CERT_INV_TAC;
    REWRITE_TAC[S2N_HSEE_SEND_EV_CERT] THEN FIRST_ASSUM ACCEPT_TAC;
    (* F5 (D1b-xv): the trace with the message has no HelloRetryRequest     *)
    (* with a cookie                                                        *)
    S2N_NC_NOTSH_TAC
      (REWRITE_TAC[S2N_HSEE_SEND_EV_CERT] THEN FIRST_ASSUM ACCEPT_TAC)];;
