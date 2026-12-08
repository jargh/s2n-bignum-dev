(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Helpers of the lift of s2n_server_cert_send to the repaired contract of   *)
(* the top-level statement (S2N_HSEE_CERT_SEND_CONTRACT of                   *)
(* s2n_contracts_discharged_hsee.ml).                                        *)
(*                                                                           *)
(* The handler writes the body of the Certificate message into              *)
(* handshake.io: in TLS 1.3 the empty certificate_request_context and the   *)
(* certificate_list of the chain of the certificate of the connection (the   *)
(* entries of the certificates in the order of the chain, the leaf with the  *)
(* extensions of the list certificate_extensions: status_request and        *)
(* signed_certificate_timestamp, which are not sent in the scope of the      *)
(* statement, as the chain and key has no OCSP response and no list of       *)
(* timestamps, so that the leaf has an empty block of extensions).           *)
(*                                                                           *)
(* The lemmas below: an ensures that has an existential precondition holds   *)
(* if it holds for each witness; the certificate of the stored choice and    *)
(* its chain in memory (the pointer chk of the connection is that of a       *)
(* default certificate of the configuration, whose chain is the linked list  *)
(* of structs s2n_cert that s2n_chain_rel describes); an extension list in   *)
(* which nothing is sent writes no extensions, sets no bits and fails with   *)
(* no error; the chain has no error when the room is there; and what the     *)
(* RFC side says of the body written (it decodes, it is a legal server       *)
(* Certificate for the last ClientHello and the certificate of the choice).  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_cert_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_certcb.ml";;

(* ------------------------------------------------------------------------- *)
(* A precondition with an existential: it is enough to prove the ensures for *)
(* each witness (the ghost values that are not functions of the state).      *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ENSURES_EXISTS = prove
 (`!(step:A->A->bool) (P:A->bool) (R:B->A->bool) Q C.
     (!s. P s ==> ?x. R x s) /\
     (!x. ensures step (\s. P s /\ R x s) Q C)
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:B`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
  DISCH_THEN(MP_TAC o SPEC `s:A`) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The certificate of the choice and its chain: the default certificates of  *)
(* the configuration at the pointer chk are certificates of cfg, whose chain *)
(* the struct at chk has; the linked list of structs s2n_cert as the chain   *)
(* of pointers and bytes that the theorem of the handler takes.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_CERTS_AT = prove
 (`!pkv ka kl schemes (ds:(num#int64)list) (cs:tls_cert list) chk cert s.
     s2n_certs_rel pkv ka kl schemes ds cs s /\
     MEM cert (s2n_certs_at ds cs chk)
     ==> MEM cert cs /\
         ?t. s2n_cert_rel pkv ka kl schemes t chk cert s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[s2n_certs_at; MEM]; ALL_TAC] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `cs:tls_cert list` list_CASES) THENL
   [REWRITE_TAC[s2n_certs_at; MEM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`chk:int64`; `cert:tls_cert`; `s:armstate`] THEN
  REWRITE_TAC[s2n_certs_rel; s2n_certs_at] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `SND(h:num#int64) = chk` THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `SND(h:num#int64) = chk` then
                    SUBST_ALL_TAC (SYM th) else NO_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      not(is_forall(concl th)) && has_const_named "MEM" (concl th))) THEN
    ASM_REWRITE_TAC[MEM] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `FST(h:num#int64)` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `SND(h:num#int64)`;
                                    `cert:tls_cert`; `s:armstate`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      not(is_forall(concl th)) && has_const_named "MEM" (concl th))) THEN
    ASM_REWRITE_TAC[MEM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `chk:int64`;
                                  `cert:tls_cert`; `s:armstate`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let S2N_HSEE_CHAIN_EX = prove
 (`!(cs:(byte list)list) (link:int64) (s:armstate).
     s2n_chain_rel link cs s
     ==> ?chain. s2n_scc_chain_gcc13_O2
                   (\p. read (memory :> bytes64
                          (word_add p (word s2n_cert__raw__data))) s)
                   link chain s /\
                 MAP SND chain = cs /\
                 ALL (\(p,c). ~(read (memory :> bytes64
                          (word_add p (word s2n_cert__raw__data))) s =
                        word 0)) chain`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[s2n_chain_rel] THEN DISCH_TAC THEN
    EXISTS_TAC `[]:(int64#byte list)list` THEN
    ASM_REWRITE_TAC[s2n_scc_chain_gcc13_O2; MAP; ALL];
    REWRITE_TAC[s2n_chain_rel; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`word_add (read (memory :> bytes64 (link:int64)) (s:armstate))
                 (word s2n_cert__next)`; `s:armstate`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `chain:(int64#byte list)list`
                STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `CONS (read (memory :> bytes64 (link:int64)) (s:armstate),
                      h:byte list) chain` THEN
    ASM_REWRITE_TAC[s2n_scc_chain_gcc13_O2; MAP; ALL] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An extension list in which nothing is sent (the should-send results are   *)
(* false): no extensions, the bitmap of the requests sent is as it was, and  *)
(* no error when the types are supported.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ELS_NOSEND = prove
 (`!(iana:num->int16) (resp:num->byte) (minv:num->int16) (d:num->byte list)
    (err:num->num) (av:byte) (rcv:num) (snt:num) (bsize:num) (w:num) (n:num).
     s2n_els_exts_gcc13_O2 iana resp minv (\j. F) d av rcv n = [] /\
     s2n_els_snt_gcc13_O2 iana resp minv (\j. F) av rcv snt n = snt /\
     ((!j. j < n ==> MEM (iana j) s2n_supported_extensions_gcc13_O2)
      ==> s2n_els_error_gcc13_O2 iana resp minv (\j. F) d err av rcv bsize
            w n = NONE)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_els_exts_gcc13_O2; s2n_els_snt_gcc13_O2;
                s2n_els_error_gcc13_O2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "E")
    (CONJUNCTS_THEN2 (LABEL_TAC "S") (LABEL_TAC "R"))) THEN
  SUBGOAL_THEN `~s2n_els_sent_gcc13_O2 ((iana:num->int16) (n:num))
                  ((resp:num->byte) n) ((minv:num->int16) n) F
                  (av:byte) (rcv:num)`
   ASSUME_TAC THENL [REWRITE_TAC[s2n_els_sent_gcc13_O2]; ALL_TAC] THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; s2n_els_snt_gcc13_O2;
              s2n_els_error_gcc13_O2] THEN
  CONJ_TAC THENL
   [USE_THEN "E" (fun th -> ASM_REWRITE_TAC[th; APPEND_NIL]); ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "S" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `s2n_els_error_gcc13_O2 iana resp minv (\j. F) d err av rcv
                  bsize w n = NONE` ASSUME_TAC THENL
   [USE_THEN "R" MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM ((iana:num->int16) (n:num))
                  s2n_supported_extensions_gcc13_O2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL
     [ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "E" (fun th -> ASM_REWRITE_TAC[s2n_els_call_error_gcc13_O2; th]));;

(* ------------------------------------------------------------------------- *)
(* The chain has no error when the room is there: the lengths of the         *)
(* certificates below 2 EXP 24, the bytes of the entries (and of the empty   *)
(* blocks of extensions) fit the buffer.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_SCC_REST_NONE = prove
 (`!(l:(int64#byte list)list) bsize w.
     ALL (\(p,c). LENGTH c < 2 EXP 24) l /\
     w + s2n_scc_room_gcc13_O2 T l <= bsize
     ==> s2n_scc_rest_error_gcc13_O2 T bsize w l = NONE`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[s2n_scc_rest_error_gcc13_O2]; ALL_TAC] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
  REWRITE_TAC[s2n_scc_rest_error_gcc13_O2; s2n_scc_room_gcc13_O2; ALL] THEN
  REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(2 EXP 24 <= LENGTH(c:byte list))` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(bsize < w + 3 + LENGTH(c:byte list) + 2)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;


let S2N_HSEE_SCC_ERROR_NONE = prove
 (`!(xe:num->num option) (es:tls_exts) (bsize:num) (w:num)
    (chain:(int64#byte list)list).
     ALL (\(p,c). LENGTH c < 2 EXP 24) chain /\
     (!w'. w' + 2 <= bsize ==> xe w' = NONE) /\
     LENGTH (tls_extensions es) = 2 /\
     w + 3 + s2n_scc_room_gcc13_O2 T chain <= bsize
     ==> s2n_scc_error_gcc13_O2 T xe es bsize w chain = NONE`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `chain:(int64#byte list)list` list_CASES) THENL
   [REWRITE_TAC[s2n_scc_error_gcc13_O2]; ALL_TAC] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
  REWRITE_TAC[s2n_scc_error_gcc13_O2; s2n_scc_room_gcc13_O2; ALL] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(bsize < w + 3)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP 24 <= LENGTH(c:byte list))` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bsize < w + 6 + LENGTH(c:byte list))` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(xe:num->num option) (w + 6 + LENGTH(c:byte list)) = NONE`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HSEE_SCC_REST_NONE THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;


let S2N_HSEE_LIST_ERROR_NONE = prove
 (`!(iana:num->int16) (resp:num->byte) (minv:num->int16) (d:num->byte list)
    (err:num->num) (av:byte) (rcv:num) (n:num) (bsize:num) (w:num).
     (!j. j < n ==> MEM (iana j) s2n_supported_extensions_gcc13_O2) /\
     w + 2 <= bsize
     ==> s2n_scc_list_error_gcc13_O2 iana resp minv (\j. F) d err av rcv n
           bsize w = NONE`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_scc_list_error_gcc13_O2] THEN
  SUBGOAL_THEN `~(bsize < w + 2)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `d:num->byte list`; `err:num->num`; `av:byte`; `rcv:num`;
                `0`; `bsize:num`; `w + 2`; `n:num`] S2N_HSEE_ELS_NOSEND) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E")
    (CONJUNCTS_THEN2 (LABEL_TAC "S") (LABEL_TAC "R"))) THEN
  SUBGOAL_THEN `s2n_els_error_gcc13_O2 iana resp minv (\j. F) d err av rcv
                  bsize (w + 2) n = NONE` ASSUME_TAC THENL
   [USE_THEN "R" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "E" (fun th ->
    ASM_REWRITE_TAC[th; tls_list; MAP; ITLIST; LENGTH]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The entries of the chain with no extensions, their lengths, and the RFC   *)
(* side: the Certificate message decodes, its event, it is a legal           *)
(* Certificate of the server.                                                *)
(* ------------------------------------------------------------------------- *)

(* the entries of a chain with no extensions *)
let S2N_HSEE_SCC_ENTRIES_NIL = prove
 (`!(chain:(int64#byte list)list).
     s2n_scc_entries_gcc13_O2 [] chain = MAP (\x. SND x,[]:tls_exts) chain`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[s2n_scc_entries_gcc13_O2; MAP];
    SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
    REWRITE_TAC[s2n_scc_entries_gcc13_O2; MAP; SND] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HSEE_SCC_ROOM_LENGTH = prove
 (`!(chain:(int64#byte list)list).
     LENGTH (tls_list tls_certificate_entry
              (s2n_scc_entries_gcc13_O2 [] chain)) =
     s2n_scc_room_gcc13_O2 T chain`,
  REWRITE_TAC[S2N_HSEE_SCC_ENTRIES_NIL] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_list; MAP; ITLIST; LENGTH; s2n_scc_room_gcc13_O2];
    SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
    REWRITE_TAC[s2n_scc_room_gcc13_O2; tls_list; MAP; ITLIST; LENGTH_APPEND;
                tls_certificate_entry; LENGTH_TLS_VECTOR; tls_extensions;
                LENGTH; SND] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tls_list]) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC]);;

let S2N_HSEE_ENTRIES_WF = prove
 (`!(chain:(int64#byte list)list).
     ALL (\c. 1 <= LENGTH c /\ LENGTH c < 2 EXP 24) (MAP SND chain)
     ==> ALL tls_certificate_entry_wf (s2n_scc_entries_gcc13_O2 [] chain)`,
  REWRITE_TAC[S2N_HSEE_SCC_ENTRIES_NIL] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP; ALL]; ALL_TAC] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
  REWRITE_TAC[MAP; ALL; tls_certificate_entry_wf; tls_bounded;
              tls_extensions_wf; tls_extension_wf; tls_list; ITLIST;
              LENGTH; LE_0] THEN
  REWRITE_TAC[SND] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSEE_CERT_DEC = prove
 (`!c cs. tls_certificate_wf (c,cs)
          ==> tls_decode tls_get_certificate (tls_certificate (c,cs)) =
              SOME (c,cs)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_CERTIFICATE) THEN
  DISCH_THEN(MP_TAC o
    SPECL [`tls_certificate (c:byte list,cs:(byte list#tls_exts)list)`;
           `(c:byte list,cs:(byte list#tls_exts)list)`]) THEN
  ASM_REWRITE_TAC[]);;

let hsee_cert_msg_tac =
  REWRITE_TAC[tls_ev_event; tls_server_event_of] THEN
  ASM_SIMP_TAC[S2N_HSEE_HS_DEC] THEN
  REWRITE_TAC[tls_server_handshake_event] THEN
  REWRITE_TAC[tls_msg_server_hello; tls_msg_encrypted_extensions;
              tls_msg_certificate_request; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_finished] THEN
  REWRITE_TAC hsee_msg_neq THEN REWRITE_TAC[tls_opt_map];;

let S2N_HSEE_CERT_EVENT = prove
 (`!body. tls_handshake_wf (tls_msg_certificate,body)
          ==> tls_ev_event (EvMsg F (tls_handshake (tls_msg_certificate,body)))
              = SOME (HandshakeEvent SendCertificate)`,
  REPEAT STRIP_TAC THEN hsee_cert_msg_tac);;

let S2N_HSEE_CERT_NONHELLO = prove
 (`!body. tls_nonhello_msg (tls_handshake (tls_msg_certificate,body))`,
  GEN_TAC THEN
  REWRITE_TAC[tls_nonhello_msg; tls_handshake; NOT_CONS_NIL; HD] THEN
  REWRITE_TAC[tls_msg_certificate; tls_msg_client_hello;
              tls_msg_server_hello] THEN
  REWRITE_TAC hsee_msg_neq);;

let S2N_HSEE_CERT_OK = prove
 (`!P cfg ss ms c cs.
     tls_certificate_wf (c,cs) /\
     tls_handshake_wf (tls_msg_certificate,tls_certificate (c,cs)) /\
     tls_srv_cert_ok cfg ms (c,cs)
     ==> tls_srv_ok P cfg ss ms F
           (tls_handshake (tls_msg_certificate,tls_certificate (c,cs)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_srv_ok] THEN
  ASM_SIMP_TAC[S2N_HSEE_HS_DEC] THEN
  REWRITE_TAC[tls_opt_all] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[] THEN
  REWRITE_TAC[tls_msg_server_hello; tls_msg_encrypted_extensions;
              tls_msg_certificate_request; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_finished] THEN
  REWRITE_TAC hsee_msg_neq THEN
  ASM_SIMP_TAC[S2N_HSEE_CERT_DEC; tls_opt_all]);;


let S2N_HSEE_CERT_E0 = prove
 (`tls_ev_event (EvMsg F (tls_handshake (tls_msg_certificate,
     tls_certificate ([],[[word 0:byte],([]:tls_exts)])))) =
   SOME (HandshakeEvent SendCertificate)`,
  MP_TAC(SPEC `tls_certificate ([],[[word 0:byte],([]:tls_exts)])`
              S2N_HSEE_CERT_EVENT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[tls_handshake_wf; tls_bounded; tls_certificate; tls_list;
              MAP; ITLIST; LENGTH_APPEND; LENGTH_TLS_VECTOR;
              tls_certificate_entry; tls_extensions; LENGTH; APPEND_NIL] THEN
  ARITH_TAC);;

let S2N_HSEE_SCC_ENTRIES_FST = prove
 (`!(chain:(int64#byte list)list).
     MAP FST (s2n_scc_entries_gcc13_O2 [] chain) = MAP SND chain`,
  REWRITE_TAC[S2N_HSEE_SCC_ENTRIES_NIL] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP]);;

let S2N_HSEE_CERT_LEGAL = prove
 (`!cfg ms ch cert sg (chain:(int64#byte list)list).
     tls_ms_ch ms = SOME ch /\ tls_cert_legal cfg ch cert sg /\
     MAP SND chain = tls_cert_chain cert /\ ~(chain = []) /\
     ALL (\c. 1 <= LENGTH c /\ LENGTH c < 2 EXP 24) (tls_cert_chain cert) /\
     4 + s2n_scc_room_gcc13_O2 T chain < 2 EXP 24
     ==> tls_certificate_wf ([],s2n_scc_entries_gcc13_O2 [] chain) /\
         tls_handshake_wf (tls_msg_certificate,
           tls_certificate ([],s2n_scc_entries_gcc13_O2 [] chain)) /\
         tls_srv_cert_ok cfg ms ([],s2n_scc_entries_gcc13_O2 [] chain)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL tls_certificate_entry_wf
                  (s2n_scc_entries_gcc13_O2 [] chain)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_ENTRIES_WF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_certificate_wf ([],s2n_scc_entries_gcc13_O2 [] chain)`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tls_certificate_wf; tls_bounded; LENGTH;
                    S2N_HSEE_SCC_ROOM_LENGTH; LE_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[tls_handshake_wf; tls_bounded; tls_certificate; LENGTH_APPEND;
                LENGTH_TLS_VECTOR; LENGTH; S2N_HSEE_SCC_ROOM_LENGTH; LE_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_srv_cert_ok] THEN ASM_REWRITE_TAC[tls_opt_all] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `~(chain:(int64#byte list)list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `chain:(int64#byte list)list` list_CASES) THEN
    REWRITE_TAC[s2n_scc_entries_gcc13_O2; NOT_CONS_NIL] THEN
    SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; s2n_scc_entries_gcc13_O2; NOT_CONS_NIL];
    REWRITE_TAC[GSYM EX_MEM; S2N_HSEE_SCC_ENTRIES_FST] THEN
    EXISTS_TAC `cert:tls_cert` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if has_const_named "tls_cert_legal" (concl th) then
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[tls_cert_legal] th))
      else NO_TAC) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `sg:int16` THEN ASM_REWRITE_TAC[tls_cert_legal];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[tls_distinct] THEN
    SPEC_TAC(`chain:(int64#byte list)list`,`chain:(int64#byte list)list`) THEN
    LIST_INDUCT_TAC THENL
     [REWRITE_TAC[s2n_scc_entries_gcc13_O2; ALL]; ALL_TAC] THEN
    SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    REWRITE_TAC[s2n_scc_entries_gcc13_O2; ALL; PAIRWISE; MAP] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection that an extension list writes (the bitmap of  *)
(* the requests sent and the fields of handshake.io) leave the pointer to    *)
(* the chain and key as it is.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_WORD_BYTES = prove
 (`(!y p. word(y DIV 2 EXP (8 * p)):byte =
          word(s2n_extension_send_bytes_gcc13_O2 y p 1)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int16 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 2)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int32 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 4)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int64 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 8))`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `8 * 1 = 8 /\ 8 * 2 = 16 /\ 8 * 4 = 32 /\
                          8 * 8 = 64`; MOD_MOD_REFL]);;

let S2N_HSEE_ELSC_BYTES = prove
 (`!ins cc w h fl es snt k p m.
     (p + m <= 80 \/ 83 <= p) /\ (p + m <= 1900 \/ 1909 <= p)
     ==> s2n_extension_send_bytes_gcc13_O2
          (s2n_els_conn_gcc13_O2 ins cc w h fl es snt k) p m =
         s2n_extension_send_bytes_gcc13_O2 cc p m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_els_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES;
               ARITH_RULE `1900 + 9 = 1909 /\ 80 + 3 = 83`]);;

let S2N_HSEE_ELSC_WORD64 = prove
 (`!ins cc w h fl es snt k p.
     83 <= p /\ p + 8 <= 1900
     ==> word((s2n_els_conn_gcc13_O2 ins cc w h fl es snt k)
              DIV 2 EXP (8 * p)):int64 = word(cc DIV 2 EXP (8 * p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_HSEE_WORD_BYTES] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_HSEE_ELSC_BYTES THEN ASM_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The callbacks of the extension list certificate_extensions               *)
(* (status_request and signed_certificate_timestamp) in the case of the      *)
(* chain and key that has no OCSP response and no list of timestamps: the    *)
(* contracts of their should-send functions, with the result false, and of   *)
(* their send functions, from the lemmas of s2n_contracts_discharged_        *)
(* certcb.ml, with the region of the chain and key (88 bytes) as the second  *)
(* region of the contracts.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; num_of_bytelist; LENGTH] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

let S2N_HSEE_CB_FIELDS = prove
 (`!(chk:int64) xv.
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__ocsp_status__size)):int32
     = word 0 /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__sct_list__size)):int32
     = word 0
     ==> !s':armstate. read (memory :> bytes(chk,88)) s' = xv
         ==> read (memory :> bytes32 (word_add chk (word 24))) s' = word 0 /\
             read (memory :> bytes32 (word_add chk (word 48))) s' = word 0 /\
             read (memory :> bytes64 (word_add chk (word 16))) s' =
             word(xv DIV 2 EXP (8 * 16)) /\
             read (memory :> bytes64 (word_add chk (word 40))) s' =
             word(xv DIV 2 EXP (8 * 40))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s':armstate` THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`chk:int64`; `88`; `xv:num`; `24`; `s':armstate`]
             S2N_HSEE_READ_BYTES32) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`chk:int64`; `88`; `xv:num`; `48`; `s':armstate`]
             S2N_HSEE_READ_BYTES32) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL [`chk:int64`; `88`; `xv:num`; `16`; `s':armstate`]
             S2N_HSEE_READ_BYTES64) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC(SPECL [`chk:int64`; `88`; `xv:num`; `40`; `s':armstate`]
             S2N_HSEE_READ_BYTES64) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let S2N_HSEE_CB_NOWRAP = prove
 (`!(chk:int64). val chk + 88 <= 2 EXP 64 /\ ~(chk = word 0)
     ==> ~(word_add chk (word 16) = word 0) /\
         ~(word_add chk (word 40) = word 0)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. k <= 40
                    ==> ~(word_add (chk:int64) (word(k + 16)) = word 0)`
   (LABEL_TAC "NW") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    SUBGOAL_THEN `val(word_add (chk:int64) (word(k + 16))) =
                  val chk + (k + 16)`
      SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_VAL_OFF THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "NW" (MP_TAC o SPEC `0`);
    USE_THEN "NW" (MP_TAC o SPEC `24`)] THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC);;

let S2N_HSEE_CB_CONTAINED = prove
 (`!(chk:int64).
     contained (word_add chk (word 16),12) (chk,88) /\
     contained (word_add chk (word 40),12) (chk,88)`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
  ARITH_TAC);;

let S2N_HSEE_CB_STATUS_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev (chk:int64) xv conn cc' ins.
     val chk + 88 <= 2 EXP 64 /\ ~(chk = word 0) /\
     word(cc' DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     chk /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__ocsp_status__size)):int32
     = word 0 /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__sct_list__size)):int32
     = word 0
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv ins conn cc'
          (s2n_cert_status_data_gcc13_O2 []) /\
         s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv ins conn cc'
          (s2n_cert_status_data_gcc13_O2 []) S2N_ERR_STUFFER_IS_FULL`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`chk:int64`; `xv:num`] S2N_HSEE_CB_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC `chk:int64` S2N_HSEE_CB_NOWRAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `chk:int64` S2N_HSEE_CB_CONTAINED) THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `88`;
        `xv:num`; `ins:bool`; `conn:int64`; `cc':num`; `chk:int64`;
        `word(xv DIV 2 EXP (8 * 16)):int64`; `word 0:int32`; `[]:byte list`]
        S2N_CERTCB_CERT_STATUS_SEND) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[VAL_WORD_0; CONTAINED] THEN ARITH_TAC;
    X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s':armstate` o check (fun th ->
      is_forall(concl th) && has_const_named "bytes32" (concl th) &&
      has_const_named "bytes64" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0; S2N_HSEE_BYTELIST_0]]);;

let S2N_HSEE_CB_SCT_SEND = prove
 (`!pc tga mmf msf tlsb ea el ev (chk:int64) xv conn cc' ins.
     val chk + 88 <= 2 EXP 64 /\ ~(chk = word 0) /\
     word(cc' DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     chk /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__ocsp_status__size)):int32
     = word 0 /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__sct_list__size)):int32
     = word 0
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv ins conn cc' [] /\
         s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv ins conn cc' []
          S2N_ERR_STUFFER_IS_FULL`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`chk:int64`; `xv:num`] S2N_HSEE_CB_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC `chk:int64` S2N_HSEE_CB_NOWRAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `chk:int64` S2N_HSEE_CB_CONTAINED) THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `88`;
        `xv:num`; `ins:bool`; `conn:int64`; `cc':num`; `chk:int64`;
        `word(xv DIV 2 EXP (8 * 40)):int64`; `word 0:int32`; `[]:byte list`]
        S2N_CERTCB_SERVER_SCT_LIST_SEND) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[VAL_WORD_0; CONTAINED] THEN ARITH_TAC;
    X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s':armstate` o check (fun th ->
      is_forall(concl th) && has_const_named "bytes32" (concl th) &&
      has_const_named "bytes64" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0; S2N_HSEE_BYTELIST_0]]);;

let S2N_HSEE_CB_SHOULD = prove
 (`!pc tga mmf msf tlsb ea el ev (chk:int64) xv conn cc'.
     val chk + 88 <= 2 EXP 64 /\ ~(chk = word 0) /\
     word(cc' DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     chk /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__ocsp_status__size)):int32
     = word 0 /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__sct_list__size)):int32
     = word 0
     ==> s2n_extension_send_should_send_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_should_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv conn cc' F /\
         s2n_extension_send_should_send_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_should_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv conn cc' F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`chk:int64`; `xv:num`] S2N_HSEE_CB_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `s2n_extension_send_should_send_xcontract_gcc13_O2
      (word(pc + s2n_cert_status_should_send)) 256 pc
      tga mmf msf tlsb ea el ev chk 88 xv conn cc'
      (~(chk = word 0) /\ ~(word 0:int32 = word 0))` MP_TAC THENL
     [MATCH_MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `88`;
        `xv:num`; `conn:int64`; `cc':num`; `chk:int64`; `word 0:int32`]
        S2N_CERTCB_CERT_STATUS_SHOULD_SEND) THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s':armstate` o check (fun th ->
        is_forall(concl th) && has_const_named "bytes32" (concl th) &&
        has_const_named "bytes64" (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    SUBGOAL_THEN `s2n_extension_send_should_send_xcontract_gcc13_O2
      (word(pc + s2n_server_sct_list_should_send)) 256 pc
      tga mmf msf tlsb ea el ev chk 88 xv conn cc'
      (word(cc' DIV 2 EXP (8 * s2n_connection__mode)):int32 =
         word S2N_SERVER /\
       word(cc' DIV 2 EXP (8 * s2n_connection__ct_level_requested)):int32 =
         word 1 /\ ~(chk = word 0) /\ ~(word 0:int32 = word 0))` MP_TAC THENL
     [MATCH_MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `88`;
        `xv:num`; `conn:int64`; `cc':num`;
        `word(cc' DIV 2 EXP (8 * s2n_connection__mode)):int32`;
        `word(cc' DIV 2 EXP (8 * s2n_connection__ct_level_requested)):int32`;
        `chk:int64`; `word 0:int32`]
        S2N_CERTCB_SERVER_SCT_LIST_SHOULD_SEND) THEN
      REPEAT CONJ_TAC THENL
       [REFL_TAC; REFL_TAC; ASM_REWRITE_TAC[];
        DISCH_TAC THEN X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s':armstate` o check (fun th ->
          is_forall(concl th) && has_const_named "bytes32" (concl th) &&
          has_const_named "bytes64" (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[]]]);;

let S2N_HSEE_CERT_CB = prove
 (`!pc tga mmf msf tlsb ea el ev (chk:int64) xv conn cc' ins.
     val chk + 88 <= 2 EXP 64 /\ ~(chk = word 0) /\
     word(cc' DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     chk /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__ocsp_status__size)):int32
     = word 0 /\
     word(xv DIV 2 EXP (8 * s2n_cert_chain_and_key__sct_list__size)):int32
     = word 0
     ==> s2n_extension_send_should_send_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_should_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv conn cc' F /\
         s2n_extension_send_should_send_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_should_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv conn cc' F /\
         s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv ins conn cc'
          (s2n_cert_status_data_gcc13_O2 []) /\
         s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_cert_status_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv ins conn cc'
          (s2n_cert_status_data_gcc13_O2 []) S2N_ERR_STUFFER_IS_FULL /\
         s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv ins conn cc' [] /\
         s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_server_sct_list_send)) 256 pc
          tga mmf msf tlsb ea el ev chk 88 xv ins conn cc' []
          S2N_ERR_STUFFER_IS_FULL`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `xv:num`;
                `conn:int64`; `cc':num`] S2N_HSEE_CB_SHOULD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `xv:num`;
                `conn:int64`; `cc':num`; `ins:bool`]
               S2N_HSEE_CB_STATUS_SEND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `xv:num`;
                `conn:int64`; `cc':num`; `ins:bool`] S2N_HSEE_CB_SCT_SEND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* An ensures with an existential precondition (three witnesses), facts      *)
(* about every pair of a chain, the slots of the environment that the        *)
(* theorem of the handler reads.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ENSURES_EXISTS3 = prove
 (`!(step:A->A->bool) (P:A->bool) (R:B->C->D->A->bool) Q Fr.
     (!s. P s ==> ?x y z. R x y z s) /\
     (!x y z. ensures step (\s. P s /\ R x y z s) Q Fr)
     ==> ensures step P Q Fr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C`
    (X_CHOOSE_THEN `z:D` ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `y:C`; `z:D`]) THEN
  DISCH_THEN(MP_TAC o SPEC `s:A`) THEN
  ASM_REWRITE_TAC[]);;

(* the rule: an ensures goal with an existential precondition *)
let HSEE_EXISTS3_TAC rel (asl,w) =
  let step,pre,post,frame =
    match snd(strip_comb w) with
      [a;b;c;d] -> a,b,c,d
    | _ -> failwith "HSEE_EXISTS3_TAC: not an ensures" in
  let lth = ISPECL [step; pre; rel; post; frame] S2N_HSEE_ENSURES_EXISTS3 in
  (MATCH_MP_TAC lth THEN CONV_TAC(DEPTH_CONV BETA_CONV)) (asl,w);;

(* facts about every pair of a chain *)
let S2N_HSEE_ALL_PAIR_MONO = prove
 (`!(chain:(int64#byte list)list) (Q:int64->byte list->bool)
    (Q':int64->byte list->bool).
     ALL (\(p,c). Q p c) chain /\ (!p c. Q p c ==> Q' p c)
     ==> ALL (\(p,c). Q' p c) chain`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`chain:(int64#byte list)list`,`chain:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let S2N_HSEE_ALL_PAIR_AND = prove
 (`!(chain:(int64#byte list)list) (Q:int64->byte list->bool)
    (Q':int64->byte list->bool).
     ALL (\(p,c). Q p c) chain /\ ALL (\(p,c). Q' p c) chain
     ==> ALL (\(p,c). Q p c /\ Q' p c) chain`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`chain:(int64#byte list)list`,`chain:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let S2N_HSEE_ALL_MAP_SND = prove
 (`!(chain:(int64#byte list)list) (P:byte list->bool).
     ALL P (MAP SND chain) ==> ALL (\(p,c). P c) chain`,
  GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`chain:(int64#byte list)list`,`chain:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let hsee_cert_slot_offsets =
  [0x100198; 0xfb040; 0xfb048; 0xfad90; 0xfada0; 0xfb378; 0xfb388; 0xffdd0];;

let S2N_HSEE_CERT_ENV_SLOTS = prove
 (`!pc imp hs12 sm12 s.
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1048888 + 16 * 6 + 0))) s =
         word(pc + 1028160) /\
         read (memory :> bytes64(word(pc + 1048016))) s = imp "memset" /\
         (!j. j < 2
              ==> read (memory :> bytes64
                    (word_add (word(pc + 1028160)) (word(8 * j)))) s =
                  word(pc + EL j [1027464; 1028976]) /\
                  read (memory :> bytes64
                    (word_add (word(pc + EL j [1027464; 1028976]))
                              (word 8))) s =
                  EL j [word(pc + 262096); word(pc + 299184)] /\
                  read (memory :> bytes64
                    (word_add (word(pc + EL j [1027464; 1028976]))
                              (word 24))) s =
                  EL j [word(pc + 262064); word(pc + 298832)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (map (REWRITE_RULE[GSYM WORD_ADD])
         (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at hsee_cert_slot_offsets) th)))
    else NO_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[S2N_HSEE_WORD_OFF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The extension lists of the Certificate message do not send anything in    *)
(* the scope (the chain and key has no OCSP response and no list of          *)
(* certificate timestamps): the extensions they send are none, the bits of   *)
(* the requests sent are kept; the callbacks of the two types as the         *)
(* contracts of the extension list; the bounds and the message of the        *)
(* handler as the RFC side sees them.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_CERT_NOSEND = prove
 (`(!(iana:num->int16) (resp:num->byte) (minv:num->int16) (d:num->byte list)
    (av:byte) (rcv:num) (n:num).
     s2n_els_exts_gcc13_O2 iana resp minv (\j. F) d av rcv n = []) /\
   (!(iana:num->int16) (resp:num->byte) (minv:num->int16) (av:byte)
    (rcv:num) (snt:num) (n:num).
     s2n_els_snt_gcc13_O2 iana resp minv (\j. F) av rcv snt n = snt)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `d:num->byte list`; `\j:num. 0`; `av:byte`; `rcv:num`;
                `snt:num`; `0`; `0`; `n:num`] S2N_HSEE_ELS_NOSEND) THEN
  SIMP_TAC[]);;

let S2N_HSEE_CERT_STATIC = prove
 (`!pc j. pc + 1221912 <= 2 EXP 64 /\ j < 2
          ==> MEM (EL j [word 5; word 18]) s2n_supported_extensions_gcc13_O2 /\
              ~(word(pc + EL j [1027464; 1028976]):int64 = word 0) /\
              ~(word(pc + EL j [262064; 298832]):int64 = word 0) /\
              ~(word(pc + EL j [262096; 299184]):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM] THEN
         CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
         MATCH_MP_TAC S2N_HSEE_WORD_NZ THEN CONJ_TAC THENL
          [ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_HSEE_CERT_CALLBACKS = prove
 (`!pc tga mmf msf tlsb ea el ev (chk:int64) cxv conn cc fl (av:byte) rcv snt.
     val chk + 88 <= 2 EXP 64 /\ ~(chk = word 0) /\
     word(cc DIV 2 EXP
          (8 * s2n_connection__handshake_params__our_chain_and_key)):int64 =
     chk /\
     word(cxv DIV 2 EXP (8 * s2n_cert_chain_and_key__ocsp_status__size)):int32
     = word 0 /\
     word(cxv DIV 2 EXP (8 * s2n_cert_chain_and_key__sct_list__size)):int32
     = word 0 /\
     pc + 1221912 <= 2 EXP 64
     ==> !w h j.
           j < 2
           ==> s2n_extension_send_should_send_xcontract_gcc13_O2
               (EL j [word (pc + 262064); word (pc + 298832)]) 256 pc
               tga mmf msf tlsb ea el ev chk 88 cxv conn
               (s2n_els_conn_gcc13_O2 T cc w h fl
                 (s2n_els_exts_gcc13_O2 (\j. EL j [word 5; word 18])
                   (\j. EL j [word 1; word 1]) (\j. EL j [word 0; word 0])
                   (\j. F) (\j. EL j [s2n_cert_status_data_gcc13_O2 []; []])
                   av rcv j)
                 (s2n_els_snt_gcc13_O2 (\j. EL j [word 5; word 18])
                   (\j. EL j [word 1; word 1]) (\j. EL j [word 0; word 0])
                   (\j. F) av rcv snt j) 2)
               F /\
               s2n_extension_send_send_xcontract_gcc13_O2
               (EL j [word (pc + 262096); word (pc + 299184)]) 256 pc
               tga mmf msf tlsb ea el ev chk 88 cxv T conn
               (s2n_els_conn_gcc13_O2 T cc w h fl
                 (s2n_els_exts_gcc13_O2 (\j. EL j [word 5; word 18])
                   (\j. EL j [word 1; word 1]) (\j. EL j [word 0; word 0])
                   (\j. F) (\j. EL j [s2n_cert_status_data_gcc13_O2 []; []])
                   av rcv j)
                 (s2n_els_snt_gcc13_O2 (\j. EL j [word 5; word 18])
                   (\j. EL j [word 1; word 1]) (\j. EL j [word 0; word 0])
                   (\j. F) av rcv snt j) 6)
               (EL j [s2n_cert_status_data_gcc13_O2 []; []]) /\
               s2n_extension_send_send_error_xcontract_gcc13_O2
               (EL j [word (pc + 262096); word (pc + 299184)]) 256 pc
               tga mmf msf tlsb ea el ev chk 88 cxv T conn
               (s2n_els_conn_gcc13_O2 T cc w h fl
                 (s2n_els_exts_gcc13_O2 (\j. EL j [word 5; word 18])
                   (\j. EL j [word 1; word 1]) (\j. EL j [word 0; word 0])
                   (\j. F) (\j. EL j [s2n_cert_status_data_gcc13_O2 []; []])
                   av rcv j)
                 (s2n_els_snt_gcc13_O2 (\j. EL j [word 5; word 18])
                   (\j. EL j [word 1; word 1]) (\j. EL j [word 0; word 0])
                   (\j. F) av rcv snt j) 6)
               (EL j [s2n_cert_status_data_gcc13_O2 []; []])
               402653202 /\
               ~(word (pc + EL j [1027464; 1028976]):int64 = word 0) /\
               ~(EL j [word (pc + 262064); word (pc + 298832)]:int64 =
                 word 0) /\
               ~(EL j [word (pc + 262096); word (pc + 299184)]:int64 =
                 word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`w:int32`; `h:int32`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[S2N_HSEE_CERT_NOSEND] THEN
  SUBGOAL_THEN `!k. word((s2n_els_conn_gcc13_O2 T cc w h fl ([]:tls_exts)
                           snt k) DIV
                         2 EXP (8 * 1432)):int64 = chk` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`T`; `cc:num`; `w:int32`; `h:int32`; `fl:byte`;
                  `[]:tls_exts`; `snt:num`; `k:num`; `1432`]
             S2N_HSEE_ELSC_WORD64) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `cxv:num`;
                `conn:int64`;
                `s2n_els_conn_gcc13_O2 T cc w h fl ([]:tls_exts) snt 2`; `T`]
               S2N_HSEE_CERT_CB) THEN
  MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `ev:num`; `chk:int64`; `cxv:num`;
                `conn:int64`;
                `s2n_els_conn_gcc13_O2 T cc w h fl ([]:tls_exts) snt 6`; `T`]
               S2N_HSEE_CERT_CB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `0`] S2N_HSEE_CERT_STATIC) THEN
  MP_TAC(SPECL [`pc:num`; `1`] S2N_HSEE_CERT_STATIC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSEE_CERT_ELS_ROOM = prove
 (`s2n_els_room_gcc13_O2 (\j. EL j [s2n_cert_status_data_gcc13_O2 []; []]) 2 =
   12`,
  REWRITE_TAC[ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`;
              s2n_els_room_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[EL; HD; TL; LENGTH; s2n_cert_status_data_gcc13_O2;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_HSEE_CERT_SUPPORTED = prove
 (`!j. j < 2
       ==> MEM (EL j [word 5; word 18:int16])
               s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_HSEE_CERT_NOERR = prove
 (`!(av:byte) (rcv:num) (chain:(int64#byte list)list) (wcv:num) (bsz:num).
     val av = 34 /\
     ALL (\(p,c). LENGTH c < 2 EXP 24) chain /\
     wcv + 16 + s2n_scc_room_gcc13_O2 T chain <= bsz
     ==> s2n_scc_error_gcc13_O2 (33 < val av)
           (s2n_scc_list_error_gcc13_O2 (\j. EL j [word 5; word 18])
             (\j. EL j [word 1; word 1]) (\j. EL j [word 0; word 0])
             (\j. F) (\j. EL j [s2n_cert_status_data_gcc13_O2 []; []])
             (\j. 402653202) av rcv 2 bsz)
           (s2n_els_exts_gcc13_O2 (\j. EL j [word 5; word 18])
             (\j. EL j [word 1; word 1]) (\j. EL j [word 0; word 0])
             (\j. F) (\j. EL j [s2n_cert_status_data_gcc13_O2 []; []])
             av rcv 2)
           bsz (wcv + (if val av = 34 then 1 else 0)) chain = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_HSEE_CERT_NOSEND] THEN
  MATCH_MP_TAC S2N_HSEE_SCC_ERROR_NONE THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `w':num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HSEE_LIST_ERROR_NONE THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      MATCH_MP_TAC S2N_HSEE_CERT_SUPPORTED THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[tls_extensions; tls_list; MAP; ITLIST; LENGTH;
                LENGTH_TLS_VECTOR] THEN ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_HSEE_CERT_MSG = prove
 (`!(av:byte) (chain:(int64#byte list)list).
     val av = 34
     ==> s2n_scs_message_gcc13_O2 av [] chain =
         tls_certificate ([],s2n_scc_entries_gcc13_O2 [] chain)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[s2n_scs_message_gcc13_O2]);;

let S2N_HSEE_CERT_LIST_LENGTH = prove
 (`!(chain:(int64#byte list)list).
     LENGTH(s2n_scc_list_gcc13_O2 T [] chain) = s2n_scc_room_gcc13_O2 T chain`,
  REWRITE_TAC[s2n_scc_list_gcc13_O2; S2N_HSEE_SCC_ROOM_LENGTH]);;

let S2N_HSEE_CERT_MSG_LENGTH = prove
 (`!(chain:(int64#byte list)list).
     LENGTH(tls_certificate ([],s2n_scc_entries_gcc13_O2 [] chain)) =
     4 + s2n_scc_room_gcc13_O2 T chain`,
  REWRITE_TAC[tls_certificate; LENGTH_APPEND; LENGTH_TLS_VECTOR; LENGTH;
              S2N_HSEE_SCC_ROOM_LENGTH] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Facts about every pair of a chain and the regions of its certificates.    *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ALL_PAIR_STEP = prove
 (`!(chain:(int64#byte list)list) (A:int64->byte list->bool)
    (B:int64->byte list->bool) (T:int64->byte list->bool).
     (!p c. A p c /\ B p c ==> T p c) /\
     ALL (\(p,c). A p c) chain /\ ALL (\(p,c). B p c) chain
     ==> ALL (\(p,c). T p c) chain`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`chain:(int64#byte list)list`,`chain:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let S2N_HSEE_ALL_PAIR_STEP3 = prove
 (`!(chain:(int64#byte list)list) (A:int64->byte list->bool)
    (B:int64->byte list->bool) (C:int64->byte list->bool)
    (T:int64->byte list->bool).
     (!p c. A p c /\ B p c /\ C p c ==> T p c) /\
     ALL (\(p,c). A p c) chain /\ ALL (\(p,c). B p c) chain /\
     ALL (\(p,c). C p c) chain
     ==> ALL (\(p,c). T p c) chain`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`chain:(int64#byte list)list`,`chain:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let S2N_HSEE_NARROW4 = prove
 (`!(x:int64#num) (narrow:int64#num) (wide:int64#num) (r1:int64#num)
    (r2:int64#num) (r3:int64#num).
     contained narrow wide /\ ALL (nonoverlapping x) [wide; r1; r2; r3]
     ==> ALL (nonoverlapping x) [narrow; r1; r2; r3]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `wide:int64#num` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_CERT_PAIR = prove
 (`!(p:int64) (c:byte list) (cdata:int64->int64) (narrow:int64#num)
    (wide:int64#num) (r1:int64#num) (r2:int64#num) (r3:int64#num).
     (1 <= LENGTH c /\ LENGTH c < 2 EXP 24) /\
     (~(cdata p = word 0) /\
      ALL (nonoverlapping (p,112)) [wide; r1; r2; r3] /\
      ALL (nonoverlapping (cdata p,LENGTH c)) [wide; r1; r2; r3]) /\
     contained narrow wide
     ==> LENGTH c < 2 EXP 32 /\
         (cdata p = word 0 ==> c = []) /\
         ALL (nonoverlapping (p,112)) [narrow; r1; r2; r3] /\
         ALL (nonoverlapping (cdata p,LENGTH c)) [narrow; r1; r2; r3]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    DISCH_TAC THEN ASM_MESON_TAC[];
    MATCH_MP_TAC S2N_HSEE_NARROW4 THEN EXISTS_TAC `wide:int64#num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_HSEE_NARROW4 THEN EXISTS_TAC `wide:int64#num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The chain of the certificate of the choice, read at the state s' after    *)
(* the write: the structs and the bytes of the chain that the handler read   *)
(* are apart from the memory that it writes, so that the chain of s2n_cert_  *)
(* rel at s' is the chain that the message has.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_SCC_TO_REL = prove
 (`!(chain:(int64#byte list)list) (cdata:int64->int64) (link:int64)
    (s:armstate).
     s2n_scc_chain_gcc13_O2 cdata link chain s /\
     ALL (\(p,c). ~(cdata p = word 0)) chain
     ==> s2n_chain_rel link (MAP SND chain) s`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[s2n_scc_chain_gcc13_O2; s2n_chain_rel; MAP; ALL];
    SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
    REWRITE_TAC[s2n_scc_chain_gcc13_O2; s2n_chain_rel; MAP; SND; ALL;
                LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`cdata:int64->int64`;
      `word_add (p:int64) (word s2n_cert__next)`; `s:armstate`]) THEN
    ASM_REWRITE_TAC[]]);;

let hsee_chain_contra =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_neg(concl th) then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[];;

let S2N_HSEE_CHAIN_UNIQ = prove
 (`!(cs:(byte list)list) (cs':(byte list)list) (link:int64) (s:armstate).
     ALL (\c. LENGTH c < 2 EXP 32) cs /\ ALL (\c. LENGTH c < 2 EXP 32) cs' /\
     s2n_chain_rel link cs s /\ s2n_chain_rel link cs' s
     ==> cs = cs'`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs':(byte list)list` list_CASES) THEN
  REWRITE_TAC[s2n_chain_rel; ALL; NOT_CONS_NIL] THENL
   [hsee_chain_contra; hsee_chain_contra; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`link:int64`; `s:armstate`] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `word(LENGTH(h:byte list)):int32 = word(LENGTH(h':byte list))`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
      if is_eq(concl a) && is_eq(concl b) &&
         lhand(concl a) = lhand(concl b) &&
         rand(concl a) = `word(LENGTH(h:byte list)):int32` &&
         rand(concl b) = `word(LENGTH(h':byte list)):int32`
      then ACCEPT_TAC(TRANS (SYM a) b) else NO_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(h':byte list) = LENGTH(h:byte list)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check(fun th ->
      concl th = `word(LENGTH(h:byte list)):int32 =
                  word(LENGTH(h':byte list))`)) THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `LENGTH(h:byte list) MOD 2 EXP 32 = LENGTH h` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(h':byte list) MOD 2 EXP 32 = LENGTH h'`
      SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `h':byte list = h` ASSUME_TAC THENL
   [FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
      if is_eq(concl a) && is_eq(concl b) &&
         has_const_named "bytelist" (concl a) &&
         has_const_named "bytelist" (concl b) &&
         rand(concl a) = `h:byte list` && rand(concl b) = `h':byte list`
      then ACCEPT_TAC(SYM(TRANS (SYM a)
        (REWRITE_RULE[ASSUME `LENGTH(h':byte list) = LENGTH(h:byte list)`] b)))
      else NO_TAC));
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CONS_11] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t':(byte list)list`;
    `word_add (read (memory :> bytes64 (link:int64)) (s:armstate))
              (word s2n_cert__next)`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_NOV_SUB = prove
 (`!(x:int64#num) (z:int64#num) (l:(int64#num)list).
     contained x z /\ ALL (nonoverlapping z) l ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`x:int64#num`; `h:int64#num`; `z:int64#num`]
                  CONTAINED_NONOVERLAPPING) THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSEE_NOV_W = prove
 (`!(r:int64#num) (W':(int64#num)list) (W:(int64#num)list).
     ALL (nonoverlapping r) W' /\ ALL (\w. EX (contained w) W') W
     ==> ALL (nonoverlapping r) W`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
    MP_TAC(ISPECL [`h:int64#num`; `r:int64#num`; `W':(int64#num)list`]
                  EX_CONTAINED_NONOVERLAPPING) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSEE_NOV_FIELD = prove
 (`!(p:int64) j k (l:(int64#num)list).
     j + k <= s2n_cert_size /\ ALL (nonoverlapping (p,s2n_cert_size)) l
     ==> ALL (nonoverlapping (word_add p (word j),k)) l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HSEE_NOV_SUB THEN
  EXISTS_TAC `(p:int64,s2n_cert_size)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_ARITH_TAC);;

let S2N_HSEE_RBL = prove
 (`!(a:int64) n (s:armstate).
     read (memory :> bytelist(a,n)) s =
     bytelist_of_num n (read (memory :> bytes(a,n)) s)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; read; through]);;

let S2N_HSEE_CHAIN_AGREE = prove
 (`!(chain:(int64#byte list)list) (cdata:int64->int64) (link:int64)
    (W':(int64#num)list) (W:(int64#num)list) (s:armstate) (s':armstate).
     s2n_scc_chain_gcc13_O2 cdata link chain s /\
     ALL (nonoverlapping (link,8)) W' /\
     ALL (\(p:int64,c:byte list).
            ALL (nonoverlapping (p,s2n_cert_size)) W' /\
            ALL (nonoverlapping (cdata p,LENGTH c)) W') chain /\
     ALL (\w. EX (contained w) W') W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> s2n_scc_chain_gcc13_O2 cdata link chain s'`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[s2n_scc_chain_gcc13_O2] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`W:(int64#num)list`; `link:int64`; `s:armstate`;
                  `s':armstate`] (CONJUNCT1 S2N_HSL_FRAME_KEEP)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HSEE_NOV_W THEN
      EXISTS_TAC `W':(int64#num)list` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int64`; `c:byte list`] THEN
    REWRITE_TAC[s2n_scc_chain_gcc13_O2; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
    SUBGOAL_THEN `ALL (nonoverlapping (link:int64,8)) W` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_NOV_W THEN EXISTS_TAC `W':(int64#num)list` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ALL (nonoverlapping (word_add (p:int64) (word 80),8)) W'`
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_NOV_FIELD THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ALL (nonoverlapping (word_add (p:int64) (word 80),8)) W`
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_NOV_W THEN EXISTS_TAC `W':(int64#num)list` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ALL (nonoverlapping (word_add (p:int64) (word 88),4)) W'`
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_NOV_FIELD THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ALL (nonoverlapping (word_add (p:int64) (word 88),4)) W`
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_NOV_W THEN EXISTS_TAC `W':(int64#num)list` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ALL (nonoverlapping (word_add (p:int64) (word 104),8)) W'`
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_NOV_FIELD THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ALL (nonoverlapping ((cdata:int64->int64) (p:int64),
                           LENGTH(c:byte list))) W`
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_NOV_W THEN EXISTS_TAC `W':(int64#num)list` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`cdata:int64->int64`;
      `word_add (p:int64) (word s2n_cert__next)`; `W':(int64#num)list`;
      `W:(int64#num)list`; `s:armstate`; `s':armstate`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    (* the reads at s' are those at s *)
    MP_TAC(SPECL [`W:(int64#num)list`; `link:int64`; `s:armstate`;
                  `s':armstate`] (CONJUNCT1 S2N_HSL_FRAME_KEEP)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`W:(int64#num)list`; `word_add (p:int64) (word 80)`;
                  `s:armstate`; `s':armstate`]
           (CONJUNCT1 S2N_HSL_FRAME_KEEP)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`W:(int64#num)list`; `word_add (p:int64) (word 88)`;
                  `s:armstate`; `s':armstate`]
           (CONJUNCT1(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`W:(int64#num)list`; `(cdata:int64->int64) (p:int64)`;
                  `LENGTH(c:byte list)`; `s:armstate`; `s':armstate`]
           S2N_HSL_FRAME_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[S2N_HSEE_RBL] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && has_const_named "bytelist" (concl th)
      then ACCEPT_TAC(REWRITE_RULE[S2N_HSEE_RBL] th) else NO_TAC)]);;

(* the last Certificate message of the trace with a well-formed Certificate  *)
(* message appended is that message                                          *)

let S2N_HSEE_MS_CERT_APPEND = prove
 (`!(ms:(byte list)list) c cs.
     tls_certificate_wf (c,cs) /\
     tls_handshake_wf (tls_msg_certificate,tls_certificate (c,cs))
     ==> tls_ms_cert (APPEND ms
           [tls_handshake (tls_msg_certificate,tls_certificate (c,cs))]) =
         SOME (c,cs)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ms_cert; TLS_LAST_DEC_APPEND; tls_last_dec; tls_dec_typed;
              TLS_ORELSE_NONE] THEN
  ASM_SIMP_TAC[S2N_HSEE_HS_DEC; tls_dec_typed_aux; S2N_HSEE_CERT_DEC;
               tls_orelse]);;

(* every certificate of the configuration that the pointer chk selects has   *)
(* the chain that memory has at chk                                          *)

let S2N_HSEE_CERT_TIE = prove
 (`!pkv ka kl schemes (ds:(num#int64)list) (cs:tls_cert list) (chk:int64)
    (cch:int64) (chain:(int64#byte list)list) (cdata:int64->int64)
    (s:armstate).
     s2n_certs_rel pkv ka kl schemes ds cs s /\
     read (memory :> bytes64
       (word_add chk (word s2n_cert_chain_and_key__cert_chain))) s = cch /\
     s2n_scc_chain_gcc13_O2 cdata (word_add cch (word s2n_cert_chain__head))
       chain s /\
     ALL (\(p,c). ~(cdata p = word 0)) chain /\
     ALL (\c. LENGTH c < 2 EXP 32) (MAP SND chain) /\
     ALL (\cert. ALL (\c. LENGTH c < 2 EXP 32) (tls_cert_chain cert)) cs
     ==> ALL (\cert. MAP SND chain = tls_cert_chain cert)
             (s2n_certs_at ds cs chk)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `cert:tls_cert` THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `schemes:int16 list`; `ds:(num#int64)list`;
                `cs:tls_cert list`; `chk:int64`; `cert:tls_cert`; `s:armstate`]
         S2N_HSEE_CERTS_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:num` MP_TAC)) THEN
  REWRITE_TAC[s2n_cert_rel; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\c:byte list. LENGTH c < 2 EXP 32) (tls_cert_chain cert)`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_comb(concl th) && rand(concl th) = `cs:tls_cert list` &&
         has_const_named "ALL" (concl th) &&
         can (find_term (fun t -> t = `tls_cert_chain`)) (concl th)
      then
        let th' = EQ_MP (SYM (ISPECL [rand(rator(concl th)); rand(concl th)]
                                     ALL_MEM)) th in
        ACCEPT_TAC(CONV_RULE BETA_CONV
          (MP (SPEC `cert:tls_cert` th') (ASSUME `MEM (cert:tls_cert) cs`)))
      else NO_TAC);
    ALL_TAC] THEN
  MP_TAC(SPECL [`MAP SND (chain:(int64#byte list)list)`;
                `tls_cert_chain cert`;
                `word_add (cch:int64) (word s2n_cert_chain__head)`;
                `s:armstate`] S2N_HSEE_CHAIN_UNIQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HSEE_SCC_TO_REL THEN
    EXISTS_TAC `cdata:int64->int64` THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HSEE_ALL_SND = prove
 (`!(chain:(int64#byte list)list) (P:byte list->bool).
     ALL (\(p,c). P c) chain ==> ALL P (MAP SND chain)`,
  GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`chain:(int64#byte list)list`,`chain:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rest of the invariant with a Certificate message in flight.           *)
(* S2N_HSL_REST_MSG excludes the Certificate message: the stored choice      *)
(* s2n_int_choice ties the chain of the last Certificate message to the      *)
(* chain of the certificates that the pointer to the chain and key selects.  *)
(* The choice with the message appended is the choice before it when that    *)
(* tie holds for the message appended (the legality of the choices does not  *)
(* read the Certificate messages), and the rest with the message in flight   *)
(* is the rest without it with that choice.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_INT_CHOICE_CERT = prove
 (`!cfg (conn:int64) (ms:(byte list)list) (m:byte list) (s:armstate).
     tls_nonhello_msg m /\ ~(ms = []) /\
     s2n_int_choice cfg conn ms s /\
     ((?m'. MEM m' (APPEND ms [m]) /\ ~(m' = []) /\
            HD m' = tls_msg_certificate)
      ==> ~(tls_ms_cert (APPEND ms [m]) = NONE) /\
          ALL (\cert. tls_opt_chain (tls_ms_cert (APPEND ms [m])) =
                      tls_cert_chain cert)
              (s2n_certs_at
                (s2n_default_certs
                  (read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s) s)
                (tls_cfg_certs cfg)
                (read (memory :> bytes64
                  (word_add conn
                    (word
                      s2n_connection__handshake_params__our_chain_and_key)))
                  s)))
     ==> s2n_int_choice cfg conn (APPEND ms [m]) s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> hsl_is_app "s2n_int_choice" th)) THEN
  ASM_SIMP_TAC[s2n_int_choice; s2n_rel_choice; TLS_MS_CH_APPEND;
               TLS_MS_SH_APPEND; APPEND_EQ_NIL; NOT_CONS_NIL; LET_DEF;
               LET_END_DEF]);;

let S2N_HSEE_REST_CERT_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H)
    (ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
    (R:byte list) (rest:byte list) (S:byte list) (inp:byte list)
    (m:byte list) (s:armstate).
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr) /\
     tls_sent_sh (tls_ev_msgs tr) /\
     s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
       P cfg conn recvf sendf rctx sctx io iol inpf outpf live h
       (TlsGhost ss tr [] ri ro R rest S inp) s /\
     s2n_int_choice cfg conn (APPEND (tls_ev_msgs tr) [m]) s
     ==> s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
           P cfg conn recvf sendf rctx sctx io iol inpf outpf live h
           (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) s`;;

let S2N_HSEE_REST_CERT = prove
 (S2N_HSEE_REST_CERT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TLS_MS_NONNIL_OF_SENT_SH) THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_hsl_rest" th then
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_hsl_rest;
        s2n_hsl_int_core_nohio; s2n_int_out; tls_g_tr; tls_g_ri; tls_g_rest;
        tls_g_inp; tls_g_S; tls_g_fl; tls_g_ss; tls_g_ro; tls_g_R; APPEND_NIL;
        tls_g_out; tls_g_wire] th))
    else NO_TAC) THEN
  REWRITE_TAC[s2n_hsl_rest; s2n_hsl_int_core_nohio; s2n_int_out; tls_g_tr;
              tls_g_ri; tls_g_rest; tls_g_inp; tls_g_S; tls_g_fl; tls_g_ss;
              tls_g_ro; tls_g_R; APPEND_NIL; TLS_EV_MSGS_APPEND_MSG;
              tls_g_out; tls_g_wire] THEN
  ASM_SIMP_TAC[TLS_SRV_WIRE_APPEND_SENT; S2N_INT_SID_APPEND;
               S2N_INT_CH_APPEND; S2N_INT_MISC_MSG; S2N_INT_HASHES_MSG;
               S2N_INT_KEX_MSG; S2N_INT_HEAP_APPEND; S2N_INT_FRESH_APPEND;
               S2N_INT_SCHEME_APPEND]);;

(* the lengths of the certificates of the configuration are below 2 EXP 32 *)

let S2N_HSEE_LEN32 = prove
 (`!(l:(byte list)list).
     ALL (\c. 1 <= LENGTH c /\ LENGTH c < 2 EXP 24) l
     ==> ALL (\c. LENGTH c < 2 EXP 32) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `LENGTH (h:byte list) < 2 EXP 24` THEN ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSEE_CERTS_LEN32 = prove
 (`!(cs:tls_cert list).
     ALL (\cert. ALL (\c. 1 <= LENGTH c /\ LENGTH c < 2 EXP 24)
                     (tls_cert_chain cert)) cs
     ==> ALL (\cert. ALL (\c. LENGTH c < 2 EXP 32) (tls_cert_chain cert)) cs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_LEN32 THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* What the invariant gives about the certificates of the configuration, the *)
(* chain and key of the connection and the extension lists of the            *)
(* Certificate message (so that these are not in the gap): the room of the   *)
(* chain in handshake.io, the sizes of the OCSP response and of the list of  *)
(* timestamps of the chain and key, the counts of the extension lists and    *)
(* the fields of their two extension types.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_SCC_ROOM_CHAIN = prove
 (`!(chain:(int64#byte list)list).
     s2n_scc_room_gcc13_O2 T chain = s2n_chain_room (MAP SND chain)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_scc_room_gcc13_O2; s2n_chain_room; MAP] THEN
  SPEC_TAC(`h:int64#byte list`,`h:int64#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_scc_room_gcc13_O2; s2n_chain_room; MAP; SND;
              COND_CLAUSES] THEN
  REPEAT GEN_TAC THEN ASM_ARITH_TAC);;

let S2N_HSEE_CERTS_AT_MEM = prove
 (`!(ds:(num#int64)list) (cs:tls_cert list) (chk:int64) (cert:tls_cert).
     MEM cert (s2n_certs_at ds cs chk) ==> ?t. MEM (t,chk) ds`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[s2n_certs_at; MEM]; ALL_TAC] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THENL
   [REWRITE_TAC[s2n_certs_at; MEM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`chk:int64`; `cert:tls_cert`] THEN
  REWRITE_TAC[s2n_certs_at] THEN COND_CASES_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `FST(h:num#int64)` THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `SND(h:num#int64) = chk`)) THEN
    REWRITE_TAC[MEM; PAIR];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `chk:int64`;
                                  `cert:tls_cert`]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MEM] THEN MESON_TAC[]]);;

let S2N_HSEE_CFG_OK_CHK = prove
 (`!pc (conn:int64) (s:armstate) (t:num) (chk:int64).
     s2n_cfg_ok pc conn s /\
     MEM (t,chk) (s2n_default_certs
       (read (memory :> bytes64
         (word_add conn (word s2n_connection__config))) s) s)
     ==> read (memory :> bytes32 (word_add chk
           (word s2n_cert_chain_and_key__ocsp_status__size))) s = word 0 /\
         read (memory :> bytes32 (word_add chk
           (word s2n_cert_chain_and_key__sct_list__size))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS(CONJUNCT1 th) in
    let l = find (fun t -> is_comb(concl t) &&
        (try fst(dest_const(fst(strip_comb(rand(concl t))))) =
             "s2n_default_certs"
         with _ -> false)) cj in
    let am = EQ_MP (SYM (ISPECL [rand(rator(concl l)); rand(concl l)]
                                ALL_MEM)) l in
    let inst = REWRITE_RULE[SND; LET_DEF; LET_END_DEF]
      (CONV_RULE(DEPTH_CONV BETA_CONV)
        (MP (SPEC `(t:num,chk:int64)` am) (CONJUNCT2 th))) in
    let cs = CONJUNCTS inst in
    ACCEPT_TAC(CONJ (el 0 cs) (el 1 cs))));;

let S2N_HSEE_CFG_REL_CERT = prove
 (`!pkv ka kl (conn:int64) (cfg:tls_cfg) (s:armstate) (cert:tls_cert).
     s2n_cfg_rel pkv ka kl conn cfg s /\ MEM cert (tls_cfg_certs cfg)
     ==> ALL (\c. 1 <= LENGTH c /\ LENGTH c < 2 EXP 24)
             (tls_cert_chain cert) /\
         s2n_chain_room (tls_cert_chain cert) + 20 <= 17413`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_rel; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS(CONJUNCT1 th) in
    let l = find (fun t -> has_const_named "s2n_chain_room" (concl t)) cj in
    let am = EQ_MP (SYM (ISPECL [rand(rator(concl l)); rand(concl l)]
                                ALL_MEM)) l in
    ACCEPT_TAC(CONV_RULE BETA_CONV (MP (SPEC `cert:tls_cert` am)
                                       (CONJUNCT2 th)))));;

let S2N_HSEE_CERT_ENV_STATIC = prove
 (`!pc imp hs12 sm12 s.
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes8 (word(pc + 1048888 + 16 * 6 + 8))) s =
         word 2 /\
         read (memory :> bytes8 (word(pc + 1048888 + 16 * 9 + 8))) s =
         word 0 /\
         (!j. j < 2
              ==> read (memory :> bytes16
                    (word(pc + EL j [1027464; 1028976]))) s =
                  EL j [word 5; word 18] /\
                  read (memory :> bytes8
                    (word_add (word(pc + EL j [1027464; 1028976]))
                              (word 2))) s =
                  EL j [word 1; word 1] /\
                  read (memory :> bytes16
                    (word_add (word(pc + EL j [1027464; 1028976]))
                              (word 4))) s =
                  EL j [word 0; word 0])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env; s2n_lib_static] THEN
  STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[S2N_HSEE_WORD_OFF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_CFG_REL_LEN32 = prove
 (`!pkv ka kl (conn:int64) (cfg:tls_cfg) (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> ALL (\cert. ALL (\c. LENGTH c < 2 EXP 32) (tls_cert_chain cert))
             (tls_cfg_certs cfg)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\cert:tls_cert. ALL (\c:byte list. LENGTH c < 2 EXP 32)
                                      (tls_cert_chain cert)`;
                 `tls_cfg_certs cfg`] ALL_MEM) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  X_GEN_TAC `cert:tls_cert` THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN MATCH_MP_TAC S2N_HSEE_LEN32 THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP S2N_HSEE_CFG_REL_CERT
      (CONJ th (ASSUME `MEM (cert:tls_cert) (tls_cfg_certs cfg)`)))) THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let S2N_HSEE_CERTS_AT_MEM_CS = prove
 (`!(ds:(num#int64)list) (cs:tls_cert list) (chk:int64) (cert:tls_cert).
     MEM cert (s2n_certs_at ds cs chk) ==> MEM cert cs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[s2n_certs_at; MEM]; ALL_TAC] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THENL
   [REWRITE_TAC[s2n_certs_at; MEM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`chk:int64`; `cert:tls_cert`] THEN
  REWRITE_TAC[s2n_certs_at] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[MEM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `chk:int64` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[MEM] THEN DISCH_TAC THEN DISJ2_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `chk:int64` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The blocks of the allocator that the stored choice reaches (the           *)
(* configuration, the chain and key and the struct of its private key:       *)
(* s2n_int_heap), the private key and the configuration as s2n_cfg_ok has    *)
(* them: the EVP key is not NULL and has the functions size and sign of the  *)
(* image, the flag verify_after_sign (bit 5 of the byte at offset 1; the     *)
(* theorem of the handler reads it as bit 13 of the first word) is clear and *)
(* no asynchronous operation is in progress.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_VERIFY_BIT = prove
 (`!(a:int64) (s:armstate).
     bit 13 (read (memory :> bytes32 a) s) <=>
     bit 5 (read (memory :> bytes8 (word_add a (word 1))) s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`; `4`; `read (memory :> bytes(a,4)) s`; `0`;
                `s:armstate`] S2N_HSEE_READ_BYTES32) THEN
  MP_TAC(SPECL [`a:int64`; `4`; `read (memory :> bytes(a,4)) s`; `1`;
                `s:armstate`] S2N_HSEE_READ_BYTES8) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [REFL_TAC; ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL [CONJ_TAC THENL [REFL_TAC; ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN SUBST1_TAC THEN
  SPEC_TAC(`read (memory :> bytes(a,4)) s`,`d:num`) THEN
  GEN_TAC THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_32; DIMINDEX_8; DIV_DIV; EXP;
              MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSEE_HEAP_BLOCKS = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (config:int64) (cak:int64) (pkey:int64) (t:num).
     read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s = config
     ==> read (memory :> bytes64
           (word_add cak (word s2n_cert_chain_and_key__private_key))) s = pkey
     ==> MEM (t,cak) (s2n_default_certs config s)
     ==> s2n_int_heap pc cfg conn live h ms s
     ==> MEM (config,s2n_config_size) (live h) /\
         MEM (cak,s2n_cert_chain_and_key_size) (live h) /\
         MEM (pkey,48) (live h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  W(fun (asl,_) ->
    let l = snd(find (fun (_,th) -> let c = concl th in
        is_comb c && has_const_named "ALL" c &&
        (try fst(dest_const(fst(strip_comb(rand c)))) = "s2n_default_certs"
         with _ -> false)) asl) in
    let am = EQ_MP (SYM (ISPECL [rand(rator(concl l)); rand(concl l)]
                                ALL_MEM)) l in
    let inst = REWRITE_RULE[SND] (CONV_RULE(DEPTH_CONV BETA_CONV)
      (MP (SPEC `(t:num,cak:int64)` am)
          (ASSUME `MEM (t:num,cak:int64) (s2n_default_certs
            (read (memory :> bytes64
              (word_add (conn:int64) (word 8))) (s:armstate)) s)`))) in
    STRIP_ASSUME_TAC inst) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_CFG_OK_PKEY = prove
 (`!pc (conn:int64) (s:armstate) (t:num) (cak:int64) (config:int64)
    (pkey:int64) (epk:int64).
     read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s = config
     ==> read (memory :> bytes64
           (word_add cak (word s2n_cert_chain_and_key__private_key))) s = pkey
     ==> read (memory :> bytes64 pkey) s = epk
     ==> MEM (t,cak) (s2n_default_certs config s)
     ==> s2n_cfg_ok pc conn s
     ==> ~(epk = word 0) /\
         read (memory :> bytes64
           (word_add pkey (word s2n_pkey__size))) s =
         word(pc + s2n_pkey_evp_size) /\
         read (memory :> bytes64
           (word_add pkey (word s2n_pkey__sign))) s =
         word(pc + s2n_pkey_evp_sign)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  W(fun (asl,_) ->
    let l = snd(find (fun (_,th) -> let c = concl th in
        is_comb c && has_const_named "ALL" c &&
        (try fst(dest_const(fst(strip_comb(rand c)))) = "s2n_default_certs"
         with _ -> false)) asl) in
    let am = EQ_MP (SYM (ISPECL [rand(rator(concl l)); rand(concl l)]
                                ALL_MEM)) l in
    let inst = REWRITE_RULE[SND; LET_DEF; LET_END_DEF; WORD_ADD_0]
      (CONV_RULE(DEPTH_CONV BETA_CONV)
        (MP (SPEC `(t:num,cak:int64)` am)
            (ASSUME `MEM (t:num,cak:int64) (s2n_default_certs
              (read (memory :> bytes64
                (word_add (conn:int64) (word 8))) (s:armstate)) s)`))) in
    let cs = CONJUNCTS inst in
    ACCEPT_TAC(CONJ (el 2 cs) (CONJ (el 3 cs) (el 4 cs)))));;

let S2N_HSEE_CFG_OK_VFY = prove
 (`!pc (conn:int64) (s:armstate) (config:int64).
     read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s = config
     ==> s2n_cfg_ok pc conn s
     ==> ~bit 13 (read (memory :> bytes32 config) s) /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__async_state))) s = word 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[S2N_HSEE_VERIFY_BIT] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;
