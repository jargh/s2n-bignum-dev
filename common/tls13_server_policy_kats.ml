(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Worked examples for tls13_server_policy.ml and tls13_server_trace.ml: the *)
(* legality predicates, the traces and the wire evaluated on the three       *)
(* handshakes of RFC 8448 (the 1-RTT handshake, the one with a               *)
(* HelloRetryRequest and the compatibility mode one). The theorems hold for  *)
(* every hash function and AEAD (parameters of the primitives), except the   *)
(* two Finished checks, which are theorems for the SHA-256 of                *)
(* common/tls13_sha256.ml (the statements generic in the hash have them as   *)
(* antecedents).                                                             *)
(* ========================================================================= *)

needs "common/tls13_server_machine.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 9. THE WORKED EXAMPLE: the simple 1-RTT handshake of RFC 8448, 3, as *)
(* the server sees it, against the legality predicates above, for a server   *)
(* configured with the suite 0x1301, the groups x25519 and secp256r1 and the *)
(* certificate chain that RFC 8448 gives, which can sign with rsa_pss_rsae_  *)
(* sha256 (0x0804). The primitives are a model P0 that is right on this      *)
(* trace only: the server's key pair is 7 with public value the one of the   *)
(* ServerHello, the shared secret is the one in RFC 8448, any bytes in a     *)
(* CertificateVerify are signed by the certificate's key; the hash H, SEAL   *)
(* and OPEN are free: the theorems below hold for all of them. (The checks   *)
(* that need a hash, the Finished messages, are antecedents of the theorems  *)
(* here and are proved for SHA-256 in tls13_server_finished_kats.ml.)        *)
(* ------------------------------------------------------------------------- *)

needs "common/tls13_kats.ml";;

(* The value of the second conjunct of a KAT theorem (the decoded message),  *)
(* and of a KAT theorem that is one equation.                                *)

let ex_kat_val th = rand(rand(snd(dest_conj(concl th))));;
let ex_kat_val1 th = rand(rand(concl th));;

(* A call-by-value evaluator for the predicates on the data of the example.  *)

let ex_compset () =
  let cs = Compute.bool_compset() in
  Compute.add_thms (TLS_ENCODINGS @ TLS_MSG_TYPES @ TLS_EXT_TYPES @
                    TLS_CONTENT_TYPES @ TLS_ALERTS @
                    [MAP; ITLIST; ALL; APPEND; REPLICATE; MEM; EX; FST; SND;
                     FILTER; HD; TL; UNCURRY_DEF; PAIRWISE; option_DISTINCT;
                     option_INJ; CONS_11; NOT_CONS_NIL; PAIR_EQ;
                     prove(`!(h:A) t. ~([] = CONS h t)`,
                           MESON_TAC[NOT_CONS_NIL]);
                     prove(`!(a:A). ~(NONE = SOME a)`,
                           MESON_TAC[option_DISTINCT])]) cs;
  List.iter (fun t -> Compute.add_conv (t,1,LENGTH_CONV) cs)
   [`LENGTH:byte list->num`; `LENGTH:(byte list)list->num`;
    `LENGTH:int16 list->num`];
  List.iter (fun t -> Compute.add_conv (t,1,WORD_RED_CONV) cs)
   [`val:byte->num`; `val:int16->num`; `val:int32->num`];
  List.iter (fun t -> Compute.add_conv (t,2,WORD_RED_CONV) cs)
   [`(=):byte->byte->bool`; `(=):int16->int16->bool`;
    `(=):int32->int32->bool`];
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  Compute.add_conv (`bytelist_of_num`,2,BYTELIST_OF_NUM_CONV) cs;
  Compute.add_conv (`REVERSE:byte list->byte list`,1,REVERSE_CONV) cs;
  Compute.add_thms
   [tls_find_ext; tls_ch_ext; tls_opt_decode; tls_ch_versions; tls_ch_groups;
    tls_ch_sigalgs; tls_ch_shares; tls_opt_mem; tls_opt_has; tls_mem_fst;
    tls_opt_ex; tls_ch_suites; tls_ch_sid; tls_ch_random; tls_ch_in_scope;
    tls_cfg_suites; tls_cfg_groups; tls_cfg_certs; tls_cert_chain;
    tls_cert_schemes; tls_cert_key; tls_group_nid; tls_group_legal;
    tls_suite_legal; tls_suite_known; tls_cert_legal; tls_offered_usable;
    tls_cv_scheme_ok; tls_has_share; tls_cfg_mixed;
    tls_ch_servable; tls_ch_dec; tls_ch_repair; tls_msg_ch_aux; tls_msg_ch;
    tls_srv_ch_ok; tls_ch_after_hrr; tls_ch2_ok; tls_hrr_cookie;
    tls_hrr_exts_ok; tls_sh_suite; tls_sh_version;
    tls_sh_sid; tls_sh_comp; tls_sh_exts; tls_sh_is_hrr; tls_sh_ext_decode;
    tls_hrr_group; tls_sh_exts_two; tls_distinct; tls_ms_ch; tls_ms_ch1;
    tls_ms_sh; tls_last_dec; tls_first_dec; tls_orelse; tls_dec_typed;
    tls_dec_typed_aux; tls_opt_all;
    tls_ee_ext_ok; tls_p_H; tls_p_pub; tls_p_pt; tls_p_dh; tls_p_ptv;
    tls_p_SIG; tls_p_SEAL; tls_p_OPEN; tls_hello_retry_request_random;
    tls_srv_hrr_ok; tls_srv_sh_ok; tls_srv_ee_ok; tls_srv_cert_ok;
    tls_srv_cv_ok; tls_ms_cert; tls_opt_chain; tls_opt_suite; tls_ms_suite;
    tls_srv_ok; tls_ev_event; tls_ev_msgs; tls_srv_legal;
    tls_server_event_of; tls_server_handshake_event; tls_server_hello_event;
    tls_server_ee_event; tls_server_certificate_event; tls_opt_map] cs;
  cs;;

let ex_cs = ex_compset ();;

(* An equation of a bound variable with a term (the HelloRetryRequest of    *)
(* the trace, in the clauses that compare the suite and the group of the     *)
(* ServerHello with it) unwinds.                                             *)

let EX_UNWIND1 = MESON[] `!(a:A) (P:A->bool). (!x. a = x ==> P x) <=> P a`;;
let EX_UNWIND2 = MESON[] `!(a:A) (P:A->bool). (!x. x = a ==> P x) <=> P a`;;

let rec ex_ev_with cs tm =
  let th1 = Compute.CBV_CONV cs tm in
  let tm1 = rand(concl th1) in
  let th2 = (DEPTH_CONV GEN_BETA_CONV THENC
             GEN_REWRITE_CONV TOP_DEPTH_CONV [EX_UNWIND1; EX_UNWIND2]) tm1 in
  let tm2 = rand(concl th2) in
  if tm2 = tm1 then th1 else TRANS th1 (TRANS th2 (ex_ev_with cs tm2));;

let ex_ev = ex_ev_with ex_cs;;

(* The data of the example, as terms from the KAT theorems: the decoded      *)
(* messages, the chain of the server's certificate, the key exchange values  *)
(* and the signature.                                                        *)

let ex_ch_tm = ex_kat_val RFC8448_1RTT_CLIENT_HELLO;;
let ex_cert_tm = ex_kat_val RFC8448_1RTT_SERVER_CERTIFICATE;;
let ex_cv_tm = ex_kat_val RFC8448_1RTT_SERVER_CERTIFICATE_VERIFY;;

Compute.add_thms
 [RFC8448_1RTT_CLIENT_HELLO_SUPPORTED_VERSIONS;
  RFC8448_1RTT_CLIENT_HELLO_SUPPORTED_GROUPS;
  RFC8448_1RTT_CLIENT_HELLO_KEY_SHARE;
  RFC8448_1RTT_CLIENT_HELLO_SIGNATURE_ALGORITHMS;
  RFC8448_1RTT_SERVER_HELLO_KEY_SHARE;
  RFC8448_1RTT_SERVER_HELLO_SUPPORTED_VERSIONS;
  REWRITE_RULE[TLS_DECODE_EQ_SOME] (CONJUNCT2 RFC8448_1RTT_CLIENT_HELLO);
  REWRITE_RULE[TLS_DECODE_EQ_SOME] (CONJUNCT2 RFC8448_1RTT_SERVER_HELLO);
  RFC8448_1RTT_CLIENT_HELLO; RFC8448_1RTT_SERVER_HELLO;
  RFC8448_1RTT_ENCRYPTED_EXTENSIONS; RFC8448_1RTT_SERVER_CERTIFICATE;
  RFC8448_1RTT_SERVER_CERTIFICATE_VERIFY; tls_server_hello_random] ex_cs;;

(* The decoders of the library on the data of the examples: the lenient     *)
(* decoders accept what the decoders of RFC 8446 accept.                     *)

let ex_to_decode th =
  let (l,r) = dest_eq(concl th) in
  let (p,d) = dest_comb l in
  let (x,_) = dest_pair(rand r) in
  EQ_MP (SYM (ISPECL [p; d; x] TLS_DECODE_EQ_SOME)) th;;

let ex_lenient_ch th =
  MATCH_MP TLS_GET_CLIENT_HELLO_LENIENT
    (REWRITE_RULE[TLS_DECODE_EQ_SOME] (CONJUNCT2 th));;

let ex_lenient_ks th =
  ex_to_decode(MATCH_MP TLS_GET_KEY_SHARE_CLIENT_LENIENT
                 (REWRITE_RULE[TLS_DECODE_EQ_SOME] th));;

Compute.add_thms
 [ex_lenient_ch RFC8448_1RTT_CLIENT_HELLO;
  ex_lenient_ks RFC8448_1RTT_CLIENT_HELLO_KEY_SHARE] ex_cs;;

let ex_chain_val =
  let (_,cl) = dest_pair ex_cert_tm in
  rand(concl(ex_ev(mk_comb(mk_comb(
    `MAP:(byte list#tls_exts->byte list)->
         (byte list#tls_exts)list->(byte list)list`,
    `FST:byte list#tls_exts->byte list`),cl))));;

(* The configuration, the shared secret, the server's public value and the   *)
(* signature, as constants.                                                  *)

let ex_cfg = new_definition
  (mk_eq(`ex_cfg:tls_cfg`,
   mk_comb(mk_comb(mk_comb(`TlsCfg`,
     `[word 0x1301:int16; word 0x1302; word 0x1303]`),
     `[word 0x001d:int16; word 0x0017]`),
     mk_list([mk_pair(ex_chain_val,
                      mk_pair(`[word 0x0804:int16]`,`5`))],
             `:tls_cert`))));;

let ex_ss = new_definition
  (mk_eq(`ex_ss:byte list`,
   rand(concl(ex_ev(mk_comb(`MAP (word:num->byte)`,
     `[0x8b;0xd4;0x05;0x4f;0xb5;0x5b;0x9d;0x63;0xfd;0xfb;0xac;0xf9;0xf0;0x4b;
       0x9f;0x0d;0x35;0xe6;0xd6;0x3f;0x53;0x75;0x63;0xef;0xd4;0x62;0x72;0x90;
       0x0f;0x89;0x49;0x2d]`))))));;

let ex_kx = new_definition
  (mk_eq(`ex_kx:byte list`,
         snd(dest_pair(ex_kat_val1 RFC8448_1RTT_SERVER_HELLO_KEY_SHARE))));;

let ex_cvsig = new_definition
  (mk_eq(`ex_cvsig:byte list`, snd(dest_pair ex_cv_tm)));;

let ex_P = new_definition
 `ex_P (H:tls_hashf) (SEAL:tls_sealf) (OPEN:tls_openf) =
    TlsPrims H SEAL OPEN
     (\g k. if g = 948 /\ k = 7 then ex_kx else [])
     (\g (b:byte list). b) (\g k (p:byte list). ex_ss)
     (\g (b:byte list). T)
     (\key sc (c:byte list) (sg:byte list). key = 5 /\ sg = ex_cvsig)`;;

Compute.add_thms [ex_cfg; ex_ss; ex_kx; ex_cvsig; ex_P] ex_cs;;

(* The messages of the trace (constants of common/tls13_kats.ml).            *)

let ex_ms = map (fun s -> mk_const(s,[]))
  ["rfc8448_1rtt_client_hello"; "rfc8448_1rtt_server_hello";
   "rfc8448_1rtt_encrypted_extensions"; "rfc8448_1rtt_server_certificate";
   "rfc8448_1rtt_server_certificate_verify"; "rfc8448_1rtt_server_finished";
   "rfc8448_1rtt_client_finished"];;

let ex_ok recv k =
  let ms = mk_list(fst(chop_list k ex_ms),`:byte list`) in
  subst [ms,`ms:(byte list)list`; List.nth ex_ms k,`m:byte list`;
         (if recv then `T` else `F`),`rv:bool`]
   `tls_srv_ok (ex_P H SEAL OPEN) ex_cfg ex_ss ms rv m`;;

(* Each of the messages up to the CertificateVerify is accepted (the client  *)
(* ClientHello) or legal (the server's messages), for any H, SEAL and OPEN:  *)
(* the ClientHello is in scope and servable and decodes; the ServerHello     *)
(* has a legal suite and group and the key share of the key pair 7 whose     *)
(* shared secret with the client's share is ex_ss; the EncryptedExtensions   *)
(* are all offered; the Certificate is the configured chain; the signature   *)
(* is the key's.                                                             *)

let ex_prove tm =
  prove(tm, CONV_TAC ex_ev THEN REWRITE_TAC[FORALL_SIMP; AND_CLAUSES] THEN
            TRY(EXISTS_TAC `7` THEN CONV_TAC ex_ev THEN REWRITE_TAC[]));;

let EX_CH_OK = ex_prove (ex_ok true 0);;
let EX_SH_OK = ex_prove (ex_ok false 1);;
let EX_EE_OK = ex_prove (ex_ok false 2);;
let EX_CERT_OK = ex_prove (ex_ok false 3);;
let EX_CV_OK = ex_prove (ex_ok false 4);;

(* The whole handshake: if the two Finished messages are right (they are,   *)
(* for SHA-256: checked outside HOL), the trace of the 7 messages is a legal *)
(* trace of a server handshake, from START to CONNECTED.                     *)

Compute.add_thms
 [RFC8448_1RTT_SERVER_FINISHED; RFC8448_1RTT_CLIENT_FINISHED;
  tls_srv_ccs_ok; tls_srv_ccs_first; tls_server_handshake_events;
  tls_server_record_handshake; tls_ev_event; tls_opt_map; tls_wire_in;
  tls_wire_out; tls_plain; tls_record_aad; tls_srv_trace;
  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
  TLS_SERVER_RECORD_EVENT_DISTINCT; TLS_SERVER_RECORD_EVENT_INJECTIVE;
  tls_server_retries; tls_server_flight1; tls_server_flight2_events;
  tls_srv_auth_ok; tls_items; tls_flush; tls_msg_prot; tls_ro_ok; tls_strip;
  tls_ri_epochs; tls_rec_prot; tls_in_hs; tls_in_ccs; tls_ev_recv_msgs;
  tls_ev_recv_ccs; tls_in_ccs_off; tls_ev_ccs_off; tls_sent_sh;
  tls_ms_suite] ex_cs;;

let ex_tr = mk_list
 (map (fun (r,m) -> mk_comb(mk_comb(`EvMsg`,r),m))
      (zip [`T`;`F`;`F`;`F`;`F`;`F`;`T`] ex_ms), `:tls_ev`);;

let ex_rs =
 `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
   HandshakeEvent (SendEncryptedExtensions F);
   HandshakeEvent SendCertificate; HandshakeEvent SendCertificateVerify;
   HandshakeEvent SendFinished; HandshakeEvent RecvFinished]`;;

let ex_run = prove
 (subst [ex_rs,`rs:tls_server_record_event list`]
   `tls_server_run S_START (tls_server_handshake_events rs) S_CONNECTED`,
  REWRITE_TAC[GSYM tls_server_handshake; TLS_SERVER_HANDSHAKE] THEN
  MAP_EVERY EXISTS_TAC [`0`; `F`; `F`; `T`; `0`; `F`] THEN
  REWRITE_TAC[tls_server_handshake_events; tls_server_record_handshake; MAP;
              tls_server_retries; tls_server_flight1;
              tls_server_flight2_events; REPLICATE; ITLIST; APPEND;
              APPEND_NIL; COND_CLAUSES]);;

(* The whole handshake: if the two Finished messages are right (they are,    *)
(* for SHA-256: checked outside HOL), the trace of the 7 messages is a legal *)
(* trace of a server handshake, from START to CONNECTED.                     *)

let EX_TRACE = prove
 (subst [ex_tr,`tr:tls_ev list`;
         ex_ok false 5,`fs:bool`; ex_ok true 6,`fc:bool`]
   `fs /\ fc
    ==> tls_srv_trace (ex_P H SEAL OPEN) ex_cfg ex_ss tr S_CONNECTED`,
  STRIP_TAC THEN REWRITE_TAC[tls_srv_trace; tls_srv_legal; APPEND] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST (FIRST_ASSUM ACCEPT_TAC ::
           map ACCEPT_TAC [EX_CH_OK; EX_SH_OK; EX_EE_OK; EX_CERT_OK;
                           EX_CV_OK]);
    EXISTS_TAC ex_rs THEN REPEAT CONJ_TAC THENL
     [CONV_TAC ex_ev; ACCEPT_TAC ex_run; CONV_TAC ex_ev; CONV_TAC ex_ev;
      CONV_TAC ex_ev]]);;

(* The plaintext records of the example are those of RFC 8448: the          *)
(* ClientHello record (with legacy_record_version 0x0301) is read as the     *)
(* record of the ClientHello, and the ServerHello is sent as the record that *)
(* RFC 8448 shows; the protected record that carries the server's flight has *)
(* the additional data and the length of RFC 8446, 5.2 (header with the      *)
(* length of the ciphertext in front of it).                                 *)

(* The wire examples need the messages as lists of bytes.                    *)

(* the wire examples have their own evaluator, in which the messages are     *)
(* unfolded to their bytes (the evaluator ex_ev needs them as constants, for *)
(* the facts that decode them)                                               *)

let ex_cs_w = ex_compset ();;
Compute.add_thms [tls_wire_in; tls_wire_out; tls_plain; tls_record_aad;
                  rfc8448_1rtt_client_hello; rfc8448_1rtt_server_hello]
                 ex_cs_w;;
let ex_ev_w = ex_ev_with ex_cs_w;;

let ex_rec1 = rand(lhs(concl RFC8448_1RTT_RECORD_1));;
let ex_rec2 = rand(lhs(concl RFC8448_1RTT_RECORD_2));;
let ex_rec3 = rand(lhs(concl(CONJUNCT1 RFC8448_1RTT_RECORD_3)));;
let ex_enc3 =
  snd(dest_pair(snd(dest_pair(rand(rand(concl
    (CONJUNCT1 RFC8448_1RTT_RECORD_3)))))));;

let EX_WIRE_IN = prove
 (subst [ex_rec1,`rec1:byte list`]
   `tls_wire_in (ex_P H SEAL OPEN) (word 0x1301) ex_ss
      [rfc8448_1rtt_client_hello; rfc8448_1rtt_server_hello] 0
      [TlsRec (word 22) rfc8448_1rtt_client_hello F] rec1`,
  REWRITE_TAC[tls_wire_in] THEN
  EXISTS_TAC ex_rec1 THEN EXISTS_TAC `[]:byte list` THEN
  CONV_TAC ex_ev_w THEN EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev_w);;

let EX_WIRE_OUT = prove
 (subst [ex_rec2,`rec2:byte list`]
   `tls_wire_out (ex_P H SEAL OPEN) (word 0x1301) ex_ss
      [rfc8448_1rtt_client_hello; rfc8448_1rtt_server_hello] 0
      [TlsRec (word 22) rfc8448_1rtt_server_hello F] = rec2`,
  CONV_TAC ex_ev_w);;

let EX_AAD = prove
 (subst [ex_enc3,`e:byte list`; ex_rec3,`rec3:byte list`]
   `APPEND (tls_record_aad (LENGTH e)) e = rec3`,
  CONV_TAC ex_ev_w);;

(* The empty exchange conforms (the initial state of the invariant).        *)

let TLS_SRV_INIT = prove
 (`!P cfg. tls_srv_conforms P cfg [] [] []`,
  REPEAT GEN_TAC THEN
  MP_TAC(MATCH_MP TLS_INV_ABS_CONFORMS
    (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `[]:byte list`; `[]:byte list`]
           TLS_INV_ABS_INIT)) THEN
  REWRITE_TAC[tls_g_R; tls_g_rest; tls_g_S]);;

(* The theorems of the example hold for all H, SEAL and OPEN (their only    *)
(* free variables), and without hypotheses.                                  *)

let () =
  List.iter (fun (n,th) ->
      if hyp th <> [] ||
         exists (fun v -> not (mem (fst(dest_var v)) ["H"; "SEAL"; "OPEN"]))
                (frees(concl th))
      then failwith ("tls13_server_policy_kats.ml: example " ^ n ^
                     " has hyps or frees"))
   ["EX_CH_OK",EX_CH_OK; "EX_SH_OK",EX_SH_OK; "EX_EE_OK",EX_EE_OK;
    "EX_CERT_OK",EX_CERT_OK; "EX_CV_OK",EX_CV_OK; "EX_RUN",ex_run;
    "EX_TRACE",EX_TRACE; "TLS_SRV_INIT",TLS_SRV_INIT;
    "EX_WIRE_IN",EX_WIRE_IN; "EX_WIRE_OUT",EX_WIRE_OUT; "EX_AAD",EX_AAD];;

(* ------------------------------------------------------------------------- *)
(* PART 10. TWO MORE TRACES of RFC 8448: the handshake with a                *)
(* HelloRetryRequest (5; the HRR has a cookie, which the second ClientHello  *)
(* echoes) and the compatibility mode handshake (7; the ClientHello has a    *)
(* session id, and the change_cipher_spec records of D.4 are in the trace),  *)
(* checked as the 1-RTT handshake of part 9: the messages are legal for a    *)
(* server configured with the suite 0x1301, the group of the ServerHello     *)
(* and the chain of the trace, for the model of the primitives that is right *)
(* on the trace (key pair 7, the secret of RFC 8448), for any H, SEAL and    *)
(* OPEN; the trace is legal if the two Finished messages are right.          *)
(* ------------------------------------------------------------------------- *)

(* The model P0 of the primitives of a trace, as constants ex_<tag>_*: the   *)
(* public value kx of the server's key pair (its key share in the            *)
(* ServerHello) for group NID nid, the secret ss, the signature of the       *)
(* CertificateVerify.                                                        *)

let ex_build tag cert_th cv_th ks_th ss_nums nid groups =
  let def n tm =
    new_definition(mk_eq(mk_var("ex_"^tag^"_"^n,type_of tm),tm)) in
  let chain =
    let (_,cl) = dest_pair(ex_kat_val cert_th) in
    rand(concl(ex_ev(mk_comb(mk_comb(
      `MAP:(byte list#tls_exts->byte list)->
           (byte list#tls_exts)list->(byte list)list`,
      `FST:byte list#tls_exts->byte list`),cl)))) in
  let cfg = def "cfg"
    (mk_comb(mk_comb(mk_comb(`TlsCfg`,`[word 0x1301:int16; word 0x1302;
                                         word 0x1303]`), groups),
             mk_list([mk_pair(chain,
                              mk_pair(`[word 0x0804:int16]`,`5`))],
                     `:tls_cert`))) in
  let ss = def "ss"
    (rand(concl(ex_ev(mk_comb(`MAP (word:num->byte)`,
       mk_list(map mk_small_numeral ss_nums,`:num`)))))) in
  let kx = def "kx" (snd(dest_pair(ex_kat_val1 ks_th))) in
  let sg = def "sig" (snd(dest_pair(ex_kat_val cv_th))) in
  let pc = def "P"
    (subst [rand(concl kx),`kx:byte list`; rand(concl ss),`ss:byte list`;
            rand(concl sg),`sg:byte list`; mk_small_numeral nid,`nid:num`]
     `\(H:tls_hashf) (SEAL:tls_sealf) (OPEN:tls_openf).
        TlsPrims H SEAL OPEN
         (\g k. if g = nid /\ k = 7 then kx else [])
         (\g (b:byte list). b) (\g k (p:byte list). ss)
         (\g (b:byte list). T)
         (\key sc (c:byte list) (sg':byte list). key = 5 /\ sg' = sg)`) in
  Compute.add_thms [cfg; ss; kx; sg; pc] ex_cs;
  (mk_const("ex_"^tag^"_cfg",[]), mk_const("ex_"^tag^"_ss",[]),
   mk_const("ex_"^tag^"_P",[]));;

(* The statement that message k of a list is accepted (recv) or legal, with  *)
(* the messages before it.                                                   *)

let ex_okg (cfg,ss,pc) msgs recv k =
  let ms = mk_list(fst(chop_list k msgs),`:byte list`) in
  subst [ms,`ms:(byte list)list`; List.nth msgs k,`m:byte list`;
         (if recv then `T` else `F`),`rv:bool`; cfg,`cfg:tls_cfg`;
         ss,`ss:byte list`;
         mk_comb(mk_comb(mk_comb(pc,`H:tls_hashf`),`SEAL:tls_sealf`),
                 `OPEN:tls_openf`),`P:tls_prims`]
   `tls_srv_ok P cfg ss ms rv m`;;

let ex_msgs names = map (fun s -> mk_const(s,[])) names;;

(* The events of a trace: (i,r) is message i of the list, received if r;   *)
(* (-1,r) is a change_cipher_spec record, received if r.                   *)

let ex_trace_tm msgs items =
  let bl r = if r then `T` else `F` in
  mk_list(map (fun (i,r) ->
    if i < 0 then mk_comb(`EvCcs`,bl r)
    else mk_comb(mk_comb(`EvMsg`,bl r),List.nth msgs i)) items,`:tls_ev`);;

(* The theorem that the trace is legal and ends in CONNECTED, if the last    *)
(* two messages (the Finished messages) are right; dirs says which messages  *)
(* are received, rs are the events of the state machine (with the            *)
(* change_cipher_spec records), wit the witnesses of TLS_SERVER_HANDSHAKE.   *)

let ex_trace_thm (cfg,ss,pc) msgs dirs items rs wit =
  let n = length msgs in
  let oks = map (fun k -> ex_prove (ex_okg (cfg,ss,pc) msgs (el k dirs) k))
                (0 -- (n - 3)) in
  let fs = ex_okg (cfg,ss,pc) msgs false (n - 2)
  and fc = ex_okg (cfg,ss,pc) msgs true (n - 1) in
  let run = prove
   (subst [rs,`rs:tls_server_record_event list`]
     `tls_server_run S_START (tls_server_handshake_events rs) S_CONNECTED`,
    REWRITE_TAC[GSYM tls_server_handshake; TLS_SERVER_HANDSHAKE] THEN
    MAP_EVERY EXISTS_TAC wit THEN
    REWRITE_TAC[tls_server_handshake_events; tls_server_record_handshake;
                MAP; tls_server_retries; tls_server_flight1;
                tls_server_flight2_events; REPLICATE; ITLIST; APPEND;
                APPEND_NIL; COND_CLAUSES]) in
  let hn = mk_comb(mk_comb(mk_comb(pc,`H:tls_hashf`),`SEAL:tls_sealf`),
                   `OPEN:tls_openf`) in
  prove
   (subst [ex_trace_tm msgs items,`tr:tls_ev list`; fs,`fs:bool`;
           fc,`fc:bool`; cfg,`cfg:tls_cfg`; ss,`ss:byte list`;
           hn,`P:tls_prims`]
     `fs /\ fc ==> tls_srv_trace P cfg ss tr S_CONNECTED`,
    STRIP_TAC THEN REWRITE_TAC[tls_srv_trace; tls_srv_legal; APPEND] THEN
    CONJ_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST (FIRST_ASSUM ACCEPT_TAC ::
                                  map ACCEPT_TAC oks);
      EXISTS_TAC rs THEN REPEAT CONJ_TAC THENL
       [CONV_TAC ex_ev; ACCEPT_TAC run; CONV_TAC ex_ev; CONV_TAC ex_ev;
        CONV_TAC ex_ev]]);;

(* ------------------------------------------------------------------------- *)
(* The handshake with a HelloRetryRequest: ClientHello with a key share for  *)
(* x25519 only, HRR for secp256r1 with a cookie, the second ClientHello with *)
(* a P-256 share and the cookie, then the flight.                            *)
(* ------------------------------------------------------------------------- *)

Compute.add_thms
 (map (REWRITE_RULE[TLS_DECODE_EQ_SOME] o CONJUNCT2)
   [RFC8448_HRR_CLIENT_HELLO_1; RFC8448_HRR_CLIENT_HELLO_2;
    RFC8448_HRR_SERVER_HELLO] @
  [RFC8448_HRR_CLIENT_HELLO_1; RFC8448_HRR_CLIENT_HELLO_1_SUPPORTED_GROUPS;
   RFC8448_HRR_CLIENT_HELLO_1_KEY_SHARE;
   RFC8448_HRR_CLIENT_HELLO_1_SUPPORTED_VERSIONS;
   RFC8448_HRR_CLIENT_HELLO_1_SIGNATURE_ALGORITHMS;
   RFC8448_HRR_HELLO_RETRY_REQUEST; RFC8448_HRR_HELLO_RETRY_REQUEST_KEY_SHARE;
   RFC8448_HRR_HELLO_RETRY_REQUEST_COOKIE;
   RFC8448_HRR_HELLO_RETRY_REQUEST_SUPPORTED_VERSIONS;
   RFC8448_HRR_CLIENT_HELLO_2; RFC8448_HRR_CLIENT_HELLO_2_SUPPORTED_GROUPS;
   RFC8448_HRR_CLIENT_HELLO_2_KEY_SHARE;
   RFC8448_HRR_CLIENT_HELLO_2_SUPPORTED_VERSIONS;
   RFC8448_HRR_CLIENT_HELLO_2_SIGNATURE_ALGORITHMS;
   RFC8448_HRR_CLIENT_HELLO_2_COOKIE; RFC8448_HRR_SERVER_HELLO;
   RFC8448_HRR_SERVER_HELLO_KEY_SHARE;
   RFC8448_HRR_SERVER_HELLO_SUPPORTED_VERSIONS;
   RFC8448_HRR_ENCRYPTED_EXTENSIONS; RFC8448_HRR_SERVER_CERTIFICATE;
   RFC8448_HRR_SERVER_CERTIFICATE_VERIFY; RFC8448_HRR_SERVER_FINISHED;
   RFC8448_HRR_CLIENT_FINISHED]) ex_cs;;

Compute.add_thms
 [ex_lenient_ch RFC8448_HRR_CLIENT_HELLO_1;
  ex_lenient_ch RFC8448_HRR_CLIENT_HELLO_2;
  ex_lenient_ks RFC8448_HRR_CLIENT_HELLO_1_KEY_SHARE;
  ex_lenient_ks RFC8448_HRR_CLIENT_HELLO_2_KEY_SHARE] ex_cs;;

let ex_hrr_cps =
  ex_build "hrr" RFC8448_HRR_SERVER_CERTIFICATE
    RFC8448_HRR_SERVER_CERTIFICATE_VERIFY RFC8448_HRR_SERVER_HELLO_KEY_SHARE
    [0xc1;0x42;0xce;0x13;0xca;0x11;0xb5;0xc2;0x23;0x36;0x52;0xe6;0x3a;0xd3;
     0xd9;0x78;0x44;0xf1;0x62;0x1f;0xbf;0xb9;0xde;0x69;0xd5;0x47;0xdc;0x8f;
     0xed;0xea;0xbe;0xb4]
    415 `[word 0x0017:int16]`;;

let ex_hrr_msgs = ex_msgs
 ["rfc8448_hrr_client_hello_1"; "rfc8448_hrr_hello_retry_request";
  "rfc8448_hrr_client_hello_2"; "rfc8448_hrr_server_hello";
  "rfc8448_hrr_encrypted_extensions"; "rfc8448_hrr_server_certificate";
  "rfc8448_hrr_server_certificate_verify"; "rfc8448_hrr_server_finished";
  "rfc8448_hrr_client_finished"];;

let EX_HRR_TRACE = ex_trace_thm ex_hrr_cps ex_hrr_msgs
  [true;false;true;false;false;false;false;false;true]
  [(0,true); (1,false); (2,true); (3,false); (4,false); (5,false);
   (6,false); (7,false); (8,true)]
  `[HandshakeEvent RecvClientHello; HandshakeEvent SendHelloRetryRequest;
    HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
    HandshakeEvent (SendEncryptedExtensions F);
    HandshakeEvent SendCertificate; HandshakeEvent SendCertificateVerify;
    HandshakeEvent SendFinished; HandshakeEvent RecvFinished]`
  [`SUC 0`; `F`; `F`; `T`; `0`; `F`];;

(* ------------------------------------------------------------------------- *)
(* The compatibility mode handshake: the ClientHello has a session id, so    *)
(* the server sends a change_cipher_spec record after its ServerHello (D.4,  *)
(* tls_srv_ccs_first) and the client one before its Finished.                *)
(* ------------------------------------------------------------------------- *)

(* The records of the state machine are compared in both orders.             *)

let EX_RECORD_EVENT_DISTINCT = prove
 (`(!a. ~(SendChangeCipherSpec = HandshakeEvent a)) /\
   (!a. ~(RecvChangeCipherSpec = HandshakeEvent a)) /\
   (!a. ~(HandshakeEvent a = SendChangeCipherSpec)) /\
   (!a. ~(HandshakeEvent a = RecvChangeCipherSpec)) /\
   ~(SendChangeCipherSpec = RecvChangeCipherSpec) /\
   ~(RecvChangeCipherSpec = SendChangeCipherSpec)`,
  MESON_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT]);;

Compute.add_thms [EX_RECORD_EVENT_DISTINCT; TLS_SERVER_RECORD_EVENT_INJECTIVE;
                  tls_srv_ccs_ok; tls_srv_ccs_first] ex_cs;;

Compute.add_thms
 (map (REWRITE_RULE[TLS_DECODE_EQ_SOME] o CONJUNCT2)
   [RFC8448_COMPAT_CLIENT_HELLO; RFC8448_COMPAT_SERVER_HELLO] @
  [RFC8448_COMPAT_CLIENT_HELLO; RFC8448_COMPAT_CLIENT_HELLO_SUPPORTED_GROUPS;
   RFC8448_COMPAT_CLIENT_HELLO_KEY_SHARE;
   RFC8448_COMPAT_CLIENT_HELLO_SUPPORTED_VERSIONS;
   RFC8448_COMPAT_CLIENT_HELLO_SIGNATURE_ALGORITHMS;
   RFC8448_COMPAT_SERVER_HELLO; RFC8448_COMPAT_SERVER_HELLO_KEY_SHARE;
   RFC8448_COMPAT_SERVER_HELLO_SUPPORTED_VERSIONS;
   RFC8448_COMPAT_ENCRYPTED_EXTENSIONS; RFC8448_COMPAT_SERVER_CERTIFICATE;
   RFC8448_COMPAT_SERVER_CERTIFICATE_VERIFY; RFC8448_COMPAT_SERVER_FINISHED;
   RFC8448_COMPAT_CLIENT_FINISHED]) ex_cs;;

Compute.add_thms
 [ex_lenient_ch RFC8448_COMPAT_CLIENT_HELLO;
  ex_lenient_ks RFC8448_COMPAT_CLIENT_HELLO_KEY_SHARE] ex_cs;;

let ex_compat_cps =
  ex_build "compat" RFC8448_COMPAT_SERVER_CERTIFICATE
    RFC8448_COMPAT_SERVER_CERTIFICATE_VERIFY
    RFC8448_COMPAT_SERVER_HELLO_KEY_SHARE
    [0xee;0xf7;0x90;0x55;0x90;0x77;0xdb;0x5b;0xb6;0x3b;0x66;0x84;0xe4;0x16;
     0x9f;0x05;0x1e;0x8f;0xb3;0x4c;0xe5;0x9b;0xaf;0xce;0x2f;0x9c;0x8e;0xe6;
     0x8c;0xc4;0xeb;0x79]
    948 `[word 0x001d:int16]`;;

let ex_compat_msgs = ex_msgs
 ["rfc8448_compat_client_hello"; "rfc8448_compat_server_hello";
  "rfc8448_compat_encrypted_extensions"; "rfc8448_compat_server_certificate";
  "rfc8448_compat_server_certificate_verify"; "rfc8448_compat_server_finished";
  "rfc8448_compat_client_finished"];;

let EX_COMPAT_TRACE = ex_trace_thm ex_compat_cps ex_compat_msgs
  [true;false;false;false;false;false;true]
  [(0,true); (1,false); (-1,false); (2,false); (3,false); (4,false);
   (5,false); (-1,true); (6,true)]
  `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
    SendChangeCipherSpec; HandshakeEvent (SendEncryptedExtensions F);
    HandshakeEvent SendCertificate; HandshakeEvent SendCertificateVerify;
    HandshakeEvent SendFinished; RecvChangeCipherSpec;
    HandshakeEvent RecvFinished]`
  [`0`; `F`; `F`; `T`; `0`; `F`];;

(* The records of the compatibility mode handshake: the server's            *)
(* ServerHello record is followed by the change_cipher_spec record (the      *)
(* byte 1, in a plaintext record of version 0x0303) that D.4 asks for, and   *)
(* the server reads the same record before the Finished of the client.       *)

Compute.add_thms [rfc8448_compat_client_hello; rfc8448_compat_server_hello;
                  tls_srv_ccs_ok; tls_srv_ccs_first] ex_cs_w;;

let ex_crec2 = rand(lhs(concl RFC8448_COMPAT_RECORD_2));;
let ex_crec3 = rand(lhs(concl RFC8448_COMPAT_RECORD_3));;
let ex_crec5 = rand(lhs(concl RFC8448_COMPAT_RECORD_5));;

let ex_compat_hn =
  let (_,_,pc) = ex_compat_cps in
  mk_comb(mk_comb(mk_comb(pc,`H:tls_hashf`),`SEAL:tls_sealf`),
          `OPEN:tls_openf`);;
let ex_compat_ss = let (_,ss,_) = ex_compat_cps in ss;;

let EX_COMPAT_WIRE_OUT = prove
 (subst [ex_crec2,`rec2:byte list`; ex_crec3,`rec3:byte list`;
         ex_compat_hn,`P:tls_prims`; ex_compat_ss,`ss:byte list`]
   `tls_wire_out P (word 0x1301) ss
      [rfc8448_compat_client_hello; rfc8448_compat_server_hello] 0
      [TlsRec (word 22) rfc8448_compat_server_hello F;
       TlsRec (word 20) [word 1] F] = APPEND rec2 rec3`,
  CONV_TAC ex_ev_w);;

let EX_COMPAT_CCS_IN = prove
 (subst [ex_crec5,`rec5:byte list`;
         ex_compat_hn,`P:tls_prims`; ex_compat_ss,`ss:byte list`]
   `tls_wire_in P (word 0x1301) ss
      [rfc8448_compat_client_hello; rfc8448_compat_server_hello] 0
      [TlsRec (word 20) [word 1] F] rec5`,
  REWRITE_TAC[tls_wire_in] THEN
  EXISTS_TAC ex_crec5 THEN EXISTS_TAC `[]:byte list` THEN
  CONV_TAC ex_ev_w THEN EXISTS_TAC `word 0x0303:int16` THEN CONV_TAC ex_ev_w);;

(* The theorems of this part hold for all H, SEAL and OPEN, and without      *)
(* hypotheses (the checks of the legality of the two Finished messages are   *)
(* the antecedents of the trace theorems).                                   *)

let () =
  List.iter (fun (n,th) ->
      if hyp th <> [] ||
         exists (fun v -> not (mem (fst(dest_var v)) ["H"; "SEAL"; "OPEN"]))
                (frees(concl th))
      then failwith ("tls13_server_policy_kats.ml: example " ^ n ^
                     " has hyps or frees"))
   ["EX_HRR_TRACE",EX_HRR_TRACE; "EX_COMPAT_TRACE",EX_COMPAT_TRACE;
    "EX_COMPAT_WIRE_OUT",EX_COMPAT_WIRE_OUT;
    "EX_COMPAT_CCS_IN",EX_COMPAT_CCS_IN];;
