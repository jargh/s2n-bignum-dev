(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The server's policy for the top-level theorem: the configuration and the  *)
(* views of a ClientHello (part 3), the primitives as parameters and the     *)
(* legality of the server's choices (part 4), and the messages that the      *)
(* server may accept and send, with the exit classes (part 5). TLS 1.3 only, *)
(* ECDHE only, no PSK (TOPLEVEL_DESIGN.md, sections 3 and 4).                *)
(* ========================================================================= *)

needs "common/tls13_server.ml";;
needs "common/tls13_ks.ml";;
needs "common/tls13_record.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 3. The configuration of the server and the views of a ClientHello    *)
(* on which the legality of its choices is stated. A certificate is its      *)
(* chain (the certificate data of the entries, the end-entity first), the    *)
(* signature schemes that its key can make and its private key (a number,    *)
(* the key of the signing contracts of AWS-LC).                              *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("tls_cert",`:(byte list)list # int16 list # num`);;

let tls_cert_chain = new_definition
 `tls_cert_chain (c:tls_cert) = FST c`;;
let tls_cert_schemes = new_definition
 `tls_cert_schemes (c:tls_cert) = FST (SND c)`;;
let tls_cert_key = new_definition
 `tls_cert_key (c:tls_cert) = SND (SND c)`;;

let tls_cfg_INDUCT,tls_cfg_RECURSION = define_type
 "tls_cfg = TlsCfg (int16 list) (int16 list) (tls_cert list)";;

let tls_cfg_suites = define `tls_cfg_suites (TlsCfg s g c) = s`;;
let tls_cfg_groups = define `tls_cfg_groups (TlsCfg s g c) = g`;;
let tls_cfg_certs = define `tls_cfg_certs (TlsCfg s g c) = c`;;

let tls_find_ext = define
 `tls_find_ext (t:int16) ([]:tls_exts) = NONE /\
  tls_find_ext t (CONS (u,d) r) = if u = t then SOME d else tls_find_ext t r`;;

let tls_ch_ext = define
 `tls_ch_ext (ClientHello v r s c m NONE) t = NONE /\
  tls_ch_ext (ClientHello v r s c m (SOME es)) t = tls_find_ext t es`;;

let tls_ch_suites = define `tls_ch_suites (ClientHello v r s c m e) = c`;;
let tls_ch_sid = define `tls_ch_sid (ClientHello v r s c m e) = s`;;
let tls_ch_random = define `tls_ch_random (ClientHello v r s c m e) = r`;;
let tls_ch_comp = define `tls_ch_comp (ClientHello v r s c m e) = m`;;

let tls_opt_decode = define
 `tls_opt_decode (g:byte list->(A#byte list)option) NONE = NONE /\
  tls_opt_decode g (SOME d) = tls_decode g d`;;

(* ------------------------------------------------------------------------- *)
(* The decoders that the library applies to the bytes of a ClientHello,     *)
(* which accept more than those of RFC 8446 (FINDINGS 9, 13, 14, 35, 37):    *)
(* the compression methods may be empty (the floor of the vector is 0), the  *)
(* extensions are absent if fewer than 2 bytes follow, and otherwise a block *)
(* of any length (floor 0 instead of 8); the key_exchange of an entry of a   *)
(* key_share may be empty (floor 0 instead of 1). Everything that follows    *)
(* the ClientHello is left unread by the caller (REL_CH_FRAME). These are    *)
(* the decoders s2n_get_client_hello_gcc13_O2 of s2n_client_hello_parse_raw_ *)
(* spec.ml and the key share decoder of s2n_client_key_share_recv, except    *)
(* that the library fails on a repeated extension of one of the 21 types     *)
(* that it supports (a failure is always allowed).                           *)
(* ------------------------------------------------------------------------- *)

let tls_get_client_hello_lenient = new_definition
 `tls_get_client_hello_lenient l0 =
    tls_bind (tls_get_u16 l0) (\v l1.
    tls_bind (tls_get_bytes 32 l1) (\r l2.
    tls_bind (tls_get_vector 1 0 32 l2) (\s l3.
    tls_bind (tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 l3) (\c l4.
    tls_bind (tls_get_vector 1 0 (2 EXP 8 - 1) l4) (\m l5.
    if LENGTH l5 < 2 then SOME(ClientHello v r s c m NONE,l5)
    else tls_bind (tls_get_extensions 0 (2 EXP 16 - 1) l5) (\es l6.
         SOME(ClientHello v r s c m (SOME es),l6)))))))`;;

let tls_get_key_share_entry_lenient = new_definition
 `tls_get_key_share_entry_lenient l =
    tls_bind (tls_get_u16 l)
     (\g r. tls_bind (tls_get_vector 2 0 (2 EXP 16 - 1) r)
             (\k r. SOME((g,k),r)))`;;

let tls_get_key_share_client_lenient = new_definition
 `tls_get_key_share_client_lenient =
    tls_get_vector_of 2 0 (2 EXP 16 - 1) tls_get_key_share_entry_lenient`;;

(* ------------------------------------------------------------------------- *)
(* The lenient decoders accept what the decoders of RFC 8446 accept: a      *)
(* decoder refines another if every result of the first is a result of the  *)
(* second (tls_refines), a property that sequencing, vectors and lists      *)
(* preserve.                                                                *)
(* ------------------------------------------------------------------------- *)

let TLS_GET_VECTOR_FLOOR = prove
 (`!k lo lo' hi l (b:byte list) r.
        lo' <= lo /\ tls_get_vector k lo hi l = SOME(b,r)
        ==> tls_get_vector k lo' hi l = SOME(b,r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_get_vector; TLS_BIND_EQ_SOME] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`x:num`; `r0:byte list`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o lhs o concl)) THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let TLS_GET_LIST_MONO = prove
 (`!n (p:byte list->(A#byte list)option) (p':byte list->(A#byte list)option).
     (!l' y r'. p l' = SOME(y,r') ==> p' l' = SOME(y,r'))
     ==> !l xs r. tls_get_list n p l = SOME(xs,r)
                  ==> tls_get_list n p' l = SOME(xs,r)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[tls_get_list] THEN
  TRY(REPEAT GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[option_DISTINCT] THEN NO_TAC) THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `l:byte list = []` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `r0:byte list`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `ys:A list` (X_CHOOSE_THEN `r1:byte list`
        STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `x:A` THEN EXISTS_TAC `r0:byte list` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ys:A list` THEN EXISTS_TAC `r1:byte list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let tls_refines = new_definition
 `tls_refines (a:(A#byte list)option) (b:(A#byte list)option) <=>
    !y. a = SOME y ==> b = SOME y`;;

let TLS_REFINES_REFL = prove
 (`!a:(A#byte list)option. tls_refines a a`,
  REWRITE_TAC[tls_refines]);;

let TLS_BIND_MONO = prove
 (`!(m:(A#byte list)option) m' (f:A->byte list->(B#byte list)option) f'.
     tls_refines m m' /\ (!x r. tls_refines (f x r) (f' x r))
     ==> tls_refines (tls_bind m f) (tls_bind m' f')`,
  REWRITE_TAC[tls_refines; FORALL_OPTION_THM; FORALL_PAIR_THM; tls_bind] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

let TLS_GET_VECTOR_REFINES = prove
 (`!k lo lo' hi l. lo' <= lo
     ==> tls_refines (tls_get_vector k lo hi l) (tls_get_vector k lo' hi l)`,
  REWRITE_TAC[tls_refines; FORALL_PAIR_THM] THEN
  MESON_TAC[TLS_GET_VECTOR_FLOOR]);;

let TLS_GET_LIST_REFINES = prove
 (`!n (p:byte list->(A#byte list)option) (p':byte list->(A#byte list)option) l.
     (!l'. tls_refines (p l') (p' l'))
     ==> tls_refines (tls_get_list n p l) (tls_get_list n p' l)`,
  REWRITE_TAC[tls_refines; FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `p:byte list->(A#byte list)option`;
                `p':byte list->(A#byte list)option`] TLS_GET_LIST_MONO) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FORALL_PAIR_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:byte list`]) THEN
  ASM_MESON_TAC[]);;

let TLS_GET_VECTOR_OF_REFINES = prove
 (`!k lo lo' hi (p:byte list->(A#byte list)option)
     (p':byte list->(A#byte list)option) l.
     lo' <= lo /\ (!l'. tls_refines (p l') (p' l'))
     ==> tls_refines (tls_get_vector_of k lo hi p l)
                     (tls_get_vector_of k lo' hi p' l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_get_vector_of] THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TLS_GET_VECTOR_REFINES]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TLS_GET_LIST_REFINES]; REWRITE_TAC[TLS_REFINES_REFL]]);;
let TLS_GET_EXTENSIONS_SHORT = prove
 (`!lo hi l. LENGTH l < 2 ==> tls_get_extensions lo hi l = NONE`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_get_extensions; tls_get_vector_of; tls_get_vector;
              tls_get_uint; tls_get_bytes] THEN
  ASM_SIMP_TAC[ARITH_RULE `LENGTH(l:byte list) < 2 ==> ~(2 <= LENGTH l)`;
               tls_bind]);;

let TLS_GET_KEY_SHARE_ENTRY_REFINES = prove
 (`!l. tls_refines (tls_get_key_share_entry l)
                   (tls_get_key_share_entry_lenient l)`,
  GEN_TAC THEN
  REWRITE_TAC[tls_get_key_share_entry; tls_get_key_share_entry_lenient] THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN CONJ_TAC THENL
   [MATCH_MP_TAC TLS_GET_VECTOR_REFINES THEN ARITH_TAC;
    REWRITE_TAC[TLS_REFINES_REFL]]);;

let TLS_GET_KEY_SHARE_CLIENT_REFINES = prove
 (`!l. tls_refines (tls_get_key_share_client l)
                   (tls_get_key_share_client_lenient l)`,
  GEN_TAC THEN
  REWRITE_TAC[tls_get_key_share_client; tls_get_key_share_client_lenient] THEN
  MATCH_MP_TAC TLS_GET_VECTOR_OF_REFINES THEN
  REWRITE_TAC[LE_REFL; TLS_GET_KEY_SHARE_ENTRY_REFINES]);;

let TLS_GET_EXTENSIONS_REFINES = prove
 (`!lo lo' hi l. lo' <= lo
        ==> tls_refines (tls_get_extensions lo hi l)
                        (tls_get_extensions lo' hi l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_get_extensions] THEN
  MATCH_MP_TAC TLS_GET_VECTOR_OF_REFINES THEN
  ASM_REWRITE_TAC[TLS_REFINES_REFL]);;

let TLS_GET_CLIENT_HELLO_REFINES = prove
 (`!l. tls_refines (tls_get_client_hello l) (tls_get_client_hello_lenient l)`,
  GEN_TAC THEN
  REWRITE_TAC[tls_get_client_hello; tls_get_client_hello_lenient] THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN CONJ_TAC THENL
   [MATCH_MP_TAC TLS_GET_VECTOR_REFINES THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[LENGTH; ARITH; TLS_REFINES_REFL]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[TLS_GET_EXTENSIONS_SHORT; tls_bind; tls_refines;
                 option_DISTINCT];
    MATCH_MP_TAC TLS_BIND_MONO THEN CONJ_TAC THENL
     [MATCH_MP_TAC TLS_GET_EXTENSIONS_REFINES THEN ARITH_TAC;
      REWRITE_TAC[TLS_REFINES_REFL]]]);;

let TLS_GET_CLIENT_HELLO_LENIENT = prove
 (`!l ch r. tls_get_client_hello l = SOME(ch,r)
            ==> tls_get_client_hello_lenient l = SOME(ch,r)`,
  MESON_TAC[TLS_GET_CLIENT_HELLO_REFINES; tls_refines]);;

let TLS_GET_KEY_SHARE_CLIENT_LENIENT = prove
 (`!l es r. tls_get_key_share_client l = SOME(es,r)
            ==> tls_get_key_share_client_lenient l = SOME(es,r)`,
  MESON_TAC[TLS_GET_KEY_SHARE_CLIENT_REFINES; tls_refines]);;

(* ------------------------------------------------------------------------- *)
(* The extensions of a ClientHello that the legality of the choices looks   *)
(* at, decoded as the RFC says (the library's decoders of these accept at    *)
(* most as much, except for the key_share, decoded as the library does: an   *)
(* extension that the decoder rejects makes the library fail or leaves a     *)
(* view of the hello on which the exit classes below apply).                 *)
(* ------------------------------------------------------------------------- *)

let tls_ch_versions = new_definition
 `tls_ch_versions ch =
    tls_opt_decode tls_get_supported_versions_client
                   (tls_ch_ext ch tls_ext_supported_versions)`;;
let tls_ch_groups = new_definition
 `tls_ch_groups ch =
    tls_opt_decode tls_get_named_group_list
                   (tls_ch_ext ch tls_ext_supported_groups)`;;
let tls_ch_sigalgs = new_definition
 `tls_ch_sigalgs ch =
    tls_opt_decode tls_get_signature_scheme_list
                   (tls_ch_ext ch tls_ext_signature_algorithms)`;;

(* The key shares of a ClientHello as the library reads them (the entries    *)
(* with an empty key_exchange are read too, and ignored later: X4); an       *)
(* absent extension is read as an empty list (REL_NOKS), which the HRR rule  *)
(* excludes (X6).                                                            *)

let tls_ch_shares = new_definition
 `tls_ch_shares ch =
    if tls_ch_ext ch tls_ext_key_share = NONE then SOME []
    else tls_opt_decode tls_get_key_share_client_lenient
                        (tls_ch_ext ch tls_ext_key_share)`;;

(* A decoded handshake message of the type t, body decoded by g, and the     *)
(* last and the first such message among a list of messages.                 *)

let tls_dec_typed_aux = define
 `tls_dec_typed_aux (t:byte) (g:byte list->(A#byte list)option) NONE = NONE /\
  tls_dec_typed_aux t g (SOME(u:byte,body)) =
    if u = t then tls_decode g body else NONE`;;

let tls_dec_typed = new_definition
 `tls_dec_typed (t:byte) (g:byte list->(A#byte list)option) (m:byte list) =
    tls_dec_typed_aux t g (tls_decode tls_get_handshake m)`;;

let tls_orelse = define
 `tls_orelse NONE (y:A option) = y /\ tls_orelse (SOME x) y = SOME x`;;

let tls_last_dec = define
 `tls_last_dec (f:byte list->A option) [] = NONE /\
  tls_last_dec f (CONS m ms) = tls_orelse (tls_last_dec f ms) (f m)`;;

let tls_first_dec = define
 `tls_first_dec (f:byte list->A option) [] = NONE /\
  tls_first_dec f (CONS m ms) = tls_orelse (f m) (tls_first_dec f ms)`;;

(* The ClientHello as the library takes it from the body of the message:     *)
(* with the decoder of the library (tls_get_client_hello_lenient), bytes     *)
(* after the ClientHello are dropped and the compression methods are not     *)
(* looked at (RFC 8446, 4.1.2 asks for exactly [0], and 4 for nothing after  *)
(* the message): the relaxation REL_CH_FRAME. The ClientHello that the       *)
(* legality predicates apply to has the compression methods [0].             *)

let tls_ch_repair = define
 `tls_ch_repair (ClientHello v r s c m e) = ClientHello v r s c [word 0] e`;;

let tls_ch_dec = define
 `tls_ch_dec NONE = NONE:tls_client_hello option /\
  tls_ch_dec (SOME (ch:tls_client_hello,j:byte list)) =
    SOME (tls_ch_repair ch)`;;

let tls_msg_ch_aux = define
 `tls_msg_ch_aux NONE = NONE:tls_client_hello option /\
  tls_msg_ch_aux (SOME(t:byte,body:byte list)) =
    if t = tls_msg_client_hello
    then tls_ch_dec (tls_get_client_hello_lenient body)
    else NONE`;;

let tls_msg_ch = new_definition
 `tls_msg_ch (m:byte list) = tls_msg_ch_aux (tls_decode tls_get_handshake m)`;;

(* ------------------------------------------------------------------------- *)
(* PART 4. The primitives (parameters, as in the crypto contracts), and the  *)
(* legality of the server's choices (RFC 8446, 4.1.3, 4.1.4, 4.2, 4.4.2,     *)
(* 4.4.3): the chosen cipher suite, group, signature scheme and certificate  *)
(* are offered by the client and supported by the configuration, and a       *)
(* HelloRetryRequest is sent iff the client sent no key share for the group. *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("tls_hashf",`:num->byte list->byte list`);;
new_type_abbrev("tls_sealf",
  `:num->byte list->byte list->byte list->byte list->byte list`);;
new_type_abbrev("tls_openf",
  `:num->byte list->byte list->byte list->byte list->(byte list)option`);;
new_type_abbrev("tls_pubf",`:num->num->byte list`);;
new_type_abbrev("tls_ptf",`:num->byte list->byte list`);;
new_type_abbrev("tls_dhf",`:num->num->byte list->byte list`);;

(* ptv g b: AWS-LC decodes the encoding b as a public key of the group of    *)
(* NID g (EVP_PKEY_set1_tls_encodedpoint succeeds: right length, on the      *)
(* curve). sig k ss c sg: sg is a signature of the content c by the private  *)
(* key k under the TLS signature scheme ss (defined from the signing         *)
(* contracts in part 7).                                                     *)

new_type_abbrev("tls_ptvf",`:num->byte list->bool`);;
new_type_abbrev("tls_sigf",`:num->int16->byte list->byte list->bool`);;

let tls_prims_INDUCT,tls_prims_RECURSION = define_type
 "tls_prims = TlsPrims tls_hashf tls_sealf tls_openf tls_pubf tls_ptf
                      tls_dhf tls_ptvf tls_sigf";;

let tls_p_H = define `tls_p_H (TlsPrims h sl op pu pt dh pv sg) = h`;;
let tls_p_SEAL = define `tls_p_SEAL (TlsPrims h sl op pu pt dh pv sg) = sl`;;
let tls_p_OPEN = define `tls_p_OPEN (TlsPrims h sl op pu pt dh pv sg) = op`;;
let tls_p_pub = define `tls_p_pub (TlsPrims h sl op pu pt dh pv sg) = pu`;;
let tls_p_pt = define `tls_p_pt (TlsPrims h sl op pu pt dh pv sg) = pt`;;
let tls_p_dh = define `tls_p_dh (TlsPrims h sl op pu pt dh pv sg) = dh`;;
let tls_p_ptv = define `tls_p_ptv (TlsPrims h sl op pu pt dh pv sg) = pv`;;
let tls_p_SIG = define `tls_p_SIG (TlsPrims h sl op pu pt dh pv sg) = sg`;;

(* The libcrypto NID of a group of TLS (named_group, RFC 8446, 4.2.7).       *)

let tls_group_nid = new_definition
 `tls_group_nid (g:int16) =
    if g = word 0x001d then 948 else if g = word 0x0017 then 415
    else if g = word 0x0018 then 715 else if g = word 0x0019 then 716
    else 0`;;

(* Accessors of ServerHello (and HelloRetryRequest).                         *)

let tls_sh_suite = define `tls_sh_suite (ServerHello v r s c m e) = c`;;
let tls_sh_version = define `tls_sh_version (ServerHello v r s c m e) = v`;;
let tls_sh_sid = define `tls_sh_sid (ServerHello v r s c m e) = s`;;
let tls_sh_comp = define `tls_sh_comp (ServerHello v r s c m e) = m`;;
let tls_sh_exts = define
 `tls_sh_exts (ServerHello v r s c m NONE) = [] /\
  tls_sh_exts (ServerHello v r s c m (SOME es)) = es`;;

let tls_sh_is_hrr = new_definition
 `tls_sh_is_hrr sh <=>
    tls_server_hello_random sh = tls_hello_retry_request_random`;;

(* The last and the first ClientHello and the last ServerHello or            *)
(* HelloRetryRequest among the messages ms, and the cipher suite of the      *)
(* latter (0 if none).                                                       *)

let tls_ms_ch = new_definition
 `tls_ms_ch ms = tls_last_dec tls_msg_ch ms`;;

let tls_ms_ch1 = new_definition
 `tls_ms_ch1 ms = tls_first_dec tls_msg_ch ms`;;

let tls_ms_sh = new_definition
 `tls_ms_sh ms =
    tls_last_dec
     (tls_dec_typed tls_msg_server_hello tls_get_server_hello) ms`;;

let tls_opt_suite = define
 `tls_opt_suite NONE = word 0:int16 /\
  tls_opt_suite (SOME sh) = tls_sh_suite sh`;;

let tls_ms_suite = new_definition
 `tls_ms_suite ms = tls_opt_suite (tls_ms_sh ms)`;;

(* The messages up to and including the ServerHello (after a              *)
(* HelloRetryRequest: CH1, HRR, CH2, SH), from which the handshake secrets   *)
(* are derived.                                                              *)

let tls_has_hrr = new_definition
 `tls_has_hrr (ms:(byte list)list) <=>
    2 <= LENGTH ms /\ tls_hello_retry_request (EL 1 ms)`;;

let tls_sh_prefix = new_definition
 `tls_sh_prefix (ms:(byte list)list) =
    SUB_LIST(0,if tls_has_hrr ms then 4 else 2) ms`;;

(* The choices (decidable: for the evaluation of the examples).              *)

let tls_opt_mem = define
 `tls_opt_mem (g:A) NONE = F /\ tls_opt_mem g (SOME l) = MEM g l`;;

let tls_mem_fst = define
 `tls_mem_fst (g:int16) ([]:(int16#byte list)list) = F /\
  tls_mem_fst g (CONS (h,x) r) = (h = g \/ tls_mem_fst g r)`;;

let tls_opt_has = define
 `tls_opt_has (g:int16) NONE = F /\
  tls_opt_has g (SOME (ks:(int16#byte list)list)) = tls_mem_fst g ks`;;

let tls_opt_ex = define
 `tls_opt_ex (q:int16->byte list->bool) NONE = F /\
  tls_opt_ex q (SOME (ks:(int16#byte list)list)) = EX (\(g,k). q g k) ks`;;

let tls_suite_legal = new_definition
 `tls_suite_legal cfg ch (c:int16) <=>
    MEM c (tls_ch_suites ch) /\ MEM c (tls_cfg_suites cfg) /\
    tls_suite_known c`;;

let tls_group_legal = new_definition
 `tls_group_legal cfg ch (g:int16) <=>
    tls_opt_mem g (tls_ch_groups ch) /\
    MEM g (tls_cfg_groups cfg) /\ ~(tls_group_nid g = 0)`;;

(* The client sent a key share for the group g (RFC 8446, 4.2.8).            *)

let tls_has_share = new_definition
 `tls_has_share ch (g:int16) <=> tls_opt_has g (tls_ch_shares ch)`;;

(* The client sent a key share for the group g that AWS-LC decodes: an entry *)
(* of the group g whose key_exchange is accepted as a public key of the      *)
(* group of NID tls_group_nid g (ptv of the primitives: the right length and *)
(* on the curve). The library ignores the entries that it does not decode    *)
(* (X4, X12).                                                                *)

let tls_has_valid_share = new_definition
 `tls_has_valid_share P ch (g:int16) <=>
    tls_opt_ex (\h k. h = g /\ tls_p_ptv P (tls_group_nid g) k)
               (tls_ch_shares ch)`;;

(* The signature schemes that RFC 8446, 4.2.3 allows in a CertificateVerify *)
(* (4.4.3: "RSA signatures MUST use an RSASSA-PSS algorithm" and "the SHA-1 *)
(* algorithm MUST NOT be used in any signatures of CertificateVerify         *)
(* messages"): ecdsa_secp256r1_sha256, ecdsa_secp384r1_sha384, ecdsa_       *)
(* secp521r1_sha512, rsa_pss_rsae_sha256, _sha384, _sha512, ed25519, ed448,  *)
(* rsa_pss_pss_sha256, _sha384, _sha512.                                     *)

let tls_cv_scheme_ok = new_definition
 `tls_cv_scheme_ok (ss:int16) <=>
    MEM ss [word 0x0403; word 0x0503; word 0x0603; word 0x0804; word 0x0805;
            word 0x0806; word 0x0807; word 0x0808; word 0x0809; word 0x080a;
            word 0x080b]`;;

(* The signature schemes that a key of the class (t,nid) can make: t is the  *)
(* key type of s2n (0 RSA, 1 ECDSA, 2 RSA-PSS), nid the libcrypto NID of the *)
(* curve of an ECDSA key (415 secp256r1, 715 secp384r1, 716 secp521r1). An   *)
(* RSA key makes the rsa_pss_rsae schemes, an RSA-PSS key the rsa_pss_pss    *)
(* ones, an ECDSA key the scheme of its curve (RFC 8446, 4.2.3, 4.4.3). The  *)
(* schemes of a certificate are the schemes of the policy that its key can   *)
(* make (s2n_cert_rel, part 8): items 1.6 and 2.3 of the second review.      *)

let tls_key_can_make = new_definition
 `tls_key_can_make (t:num) (nid:num) (sc:int16) <=>
    (t = 0 /\ (sc = word 0x0804 \/ sc = word 0x0805 \/ sc = word 0x0806)) \/
    (t = 2 /\ (sc = word 0x0809 \/ sc = word 0x080a \/ sc = word 0x080b)) \/
    (t = 1 /\ ((sc = word 0x0403 /\ nid = 415) \/
               (sc = word 0x0503 /\ nid = 715) \/
               (sc = word 0x0603 /\ nid = 716)))`;;

(* A configuration with certificates of different key classes (two chains    *)
(* whose lists of schemes differ). With such a configuration the library     *)
(* lets the server_name of the ClientHello decide the chain BEFORE the       *)
(* signature_algorithms do: a chain that matches the name is sent with a     *)
(* scheme that the client did not list, although another configured key      *)
(* could sign a scheme that it lists (finding 65, case N9 of the negative-   *)
(* conformance run of the third revision; RFC 8446, 4.4.2.2 and 4.4.3). The  *)
(* relaxation (a) of tls_cert_legal below: with such a configuration and a   *)
(* server_name extension in the ClientHello a scheme of the CHOSEN key is    *)
(* legal even if the client did not offer it, but only if the chosen key can *)
(* make no scheme that the client offered (the fourth revision, item 2.3 of  *)
(* the third review: the third revision allowed any scheme of any key, which *)
(* let a server sign an RSA key with rsa_pss_rsae_sha384 for a client that   *)
(* offered only rsa_pss_rsae_sha256). The model has no certificate names: it *)
(* does not say which chain matches the name, so the relaxation is wider     *)
(* than the image in that one respect.                                       *)

let tls_cfg_mixed = new_definition
 `tls_cfg_mixed cfg <=>
    EX (\c1. EX (\c2. ~(tls_cert_schemes c1 = tls_cert_schemes c2))
              (tls_cfg_certs cfg))
       (tls_cfg_certs cfg)`;;

(* The certificate (chain, schemes and key) and the signature scheme: a      *)
(* scheme of the key that is allowed in a CertificateVerify and that the     *)
(* client lists in signature_algorithms or, if no such scheme that the       *)
(* client lists can be made by a configured key, any such scheme of the key  *)
(* (RFC 8446, 4.4.3: the scheme MUST be one that the client offered "unless  *)
(* no valid certificate chain can be produced without unsupported            *)
(* algorithms"; the exception relaxes only the offer, not the list of 4.2.3).*)
(* A second exception: a mixed configuration with a server_name, for a key   *)
(* that can make no scheme that the client offered (above).                  *)

let tls_offered_usable = new_definition
 `tls_offered_usable cfg ch <=>
    EX (\cert. EX (\ss. tls_cv_scheme_ok ss /\
                        tls_opt_mem ss (tls_ch_sigalgs ch))
                  (tls_cert_schemes cert))
       (tls_cfg_certs cfg)`;;

let tls_cert_legal = new_definition
 `tls_cert_legal cfg ch (cert:tls_cert) (ss:int16) <=>
    MEM cert (tls_cfg_certs cfg) /\ MEM ss (tls_cert_schemes cert) /\
    tls_cv_scheme_ok ss /\
    (tls_opt_mem ss (tls_ch_sigalgs ch) \/ ~tls_offered_usable cfg ch \/
     (tls_cfg_mixed cfg /\ ~(tls_ch_ext ch tls_ext_server_name = NONE) /\
      ~EX (\ss'. tls_cv_scheme_ok ss' /\ tls_opt_mem ss' (tls_ch_sigalgs ch))
          (tls_cert_schemes cert)))`;;

(* A ClientHello that the server can serve: there is a legal choice.        *)

let tls_ch_servable = new_definition
 `tls_ch_servable cfg ch <=>
    EX (tls_suite_legal cfg ch) (tls_cfg_suites cfg) /\
    EX (tls_group_legal cfg ch) (tls_cfg_groups cfg) /\
    EX (\cert. EX (tls_cert_legal cfg ch cert) (tls_cert_schemes cert))
       (tls_cfg_certs cfg)`;;

(* The ClientHello is in the scope of the theorem: it offers TLS 1.3, no     *)
(* early data (0-RTT is out of scope; the library rejects the extension      *)
(* without a configuration for it, with S2N_ERR_UNSUPPORTED_EXTENSION), no   *)
(* quic_transport_parameters (type 57: the library, a TCP server, refuses    *)
(* it with S2N_ERR_UNSUPPORTED_EXTENSION, finding 64 / N8: part of the exit  *)
(* class X1 like early_data, although RFC 8446 asks a server to ignore       *)
(* extensions that it does not know) and no pre_shared_key (type 41). A      *)
(* ClientHello that offers a PSK is NOT CLAIMED, in the same class X1: a     *)
(* server that has no PSK may decline the offer and do a full handshake,     *)
(* which the library does when no tickets and no PSKs are configured (QEMU   *)
(* run, a probe script), but its code for the extension (the identities and  *)
(* the binders, a large piece of code with HMAC) is not covered, so the      *)
(* claims say nothing about a client that offers a PSK (a resumption or a    *)
(* dummy one). Earlier versions had the offer in scope, with the relaxation  *)
(* REL_PSK_LAST for its position (finding 61 / N5: the library checks that   *)
(* the extension is the last one only against the types of its own table):   *)
(* with the offer an exit its position does not matter any more. The other   *)
(* extensions that the library ignores (session_ticket, GREASE, padding,     *)
(* ...) stay in scope.                                                       *)

let tls_ch_in_scope = new_definition
 `tls_ch_in_scope ch <=>
    tls_opt_mem (word 0x0304:int16) (tls_ch_versions ch) /\
    tls_ch_ext ch tls_ext_early_data = NONE /\
    tls_ch_ext ch (word 57:int16) = NONE /\
    tls_ch_ext ch tls_ext_pre_shared_key = NONE`;;

(* ------------------------------------------------------------------------- *)
(* PART 5. The messages that the server may accept and send. Each predicate  *)
(* is about the handshake message m (type, 3-byte length, body) given the    *)
(* messages ms before it (the transcript, CH1, HRR, CH2, SH, ... in order),  *)
(* and the shared secret ss of the (EC)DHE once the ServerHello is sent.     *)
(* The predicates are decidable but for the private key x of the server's    *)
(* key share and the randomness of its signature (the existentials), so that *)
(* they can be evaluated on given messages (part 9). tls_opt_all q o is q x  *)
(* if o is SOME x and false if it is NONE.                                   *)
(* ------------------------------------------------------------------------- *)

let tls_distinct = new_definition
 `tls_distinct (l:A list) <=> PAIRWISE (\a b. ~(a = b)) l`;;

let tls_opt_all = define
 `tls_opt_all (q:A->bool) NONE = F /\ tls_opt_all q (SOME x) = q x`;;

let tls_sh_ext_decode = new_definition
 `tls_sh_ext_decode (g:byte list->(A#byte list)option)
                    (sh:tls_server_hello) (t:int16) =
    tls_opt_decode g (tls_find_ext t (tls_sh_exts sh))`;;

let tls_hrr_group = new_definition
 `tls_hrr_group sh =
    tls_sh_ext_decode tls_get_key_share_hello_retry_request sh
                      tls_ext_key_share`;;

(* The server_hello extensions: exactly the two of RFC 8446, 4.1.3 and      *)
(* 4.1.4 (no cookie, no pre_shared_key here), each once.                     *)

let tls_sh_exts_two = new_definition
 `tls_sh_exts_two (sh:tls_server_hello) <=>
    LENGTH (tls_sh_exts sh) = 2 /\ tls_distinct (MAP FST (tls_sh_exts sh)) /\
    tls_sh_ext_decode tls_get_supported_versions_server sh
                      tls_ext_supported_versions = SOME (word 0x0304)`;;

(* The extensions of a HelloRetryRequest (4.1.4): supported_versions, the    *)
(* key_share with the selected group (checked with the group) and          *)
(* optionally a cookie (4.2.2), each once. The library sends no cookie       *)
(* outside its test mode, but the RFC allows one (RFC 8448, 5 has one).      *)

let tls_hrr_cookie = new_definition
 `tls_hrr_cookie (sh:tls_server_hello) =
    tls_find_ext tls_ext_cookie (tls_sh_exts sh)`;;

let tls_hrr_exts_ok = new_definition
 `tls_hrr_exts_ok (sh:tls_server_hello) <=>
    tls_distinct (MAP FST (tls_sh_exts sh)) /\
    tls_sh_ext_decode tls_get_supported_versions_server sh
                      tls_ext_supported_versions = SOME (word 0x0304) /\
    (LENGTH (tls_sh_exts sh) = 2 \/
     LENGTH (tls_sh_exts sh) = 3 /\
     tls_opt_all (\c. T)
       (tls_sh_ext_decode tls_get_cookie sh tls_ext_cookie))`;;

(* The second ClientHello (4.1.2) after the HelloRetryRequest hrr of the     *)
(* group g, as the model accepts it (REL_CH2): a key share for the group g   *)
(* and the cookie of the HelloRetryRequest echoed (4.2.2) if it had one. RFC *)
(* 8446, 4.1.2 asks the client to send the first ClientHello again with a    *)
(* few changes; the library compares some of its fields with those of the    *)
(* first (version, compression methods, the supported extensions but a few)  *)
(* and not others (the random, the session id, the cipher suites: FINDINGS   *)
(* 36), and the RFC does not say that the server must reject a second        *)
(* ClientHello that is not such an update, so the model checks nothing else; *)
(* the choices after it are checked against it (the session id echoed is its *)
(* own, as the library does: a probe script B2).                             *)

let tls_ch2_ok = new_definition
 `tls_ch2_ok (hrr:tls_server_hello) (g:int16) (ch2:tls_client_hello) <=>
    tls_has_share ch2 g /\
    (tls_hrr_cookie hrr = NONE \/
     tls_ch_ext ch2 tls_ext_cookie = tls_hrr_cookie hrr)`;;

(* ClientHello received: syntax, scope, servable; the second one after a     *)
(* HelloRetryRequest as above (ms = [CH1; HRR]).                             *)

let tls_ch_after_hrr = define
 `tls_ch_after_hrr [] (ch:tls_client_hello) = F /\
  tls_ch_after_hrr [m1] ch = F /\
  tls_ch_after_hrr [m1;m2] ch =
    tls_opt_all
      (\hrr. tls_sh_is_hrr hrr /\
             tls_opt_all (\g. tls_ch2_ok hrr g ch) (tls_hrr_group hrr))
      (tls_dec_typed tls_msg_server_hello tls_get_server_hello m2) /\
  tls_ch_after_hrr (CONS m1 (CONS m2 (CONS m3 r))) ch = F`;;

let tls_srv_ch_ok = new_definition
 `tls_srv_ch_ok cfg (ms:(byte list)list) (ch:tls_client_hello) <=>
    tls_ch_in_scope ch /\ tls_ch_servable cfg ch /\
    (ms = [] \/ tls_ch_after_hrr ms ch)`;;

(* HelloRetryRequest sent (4.1.4): only for the first ClientHello (ms =      *)
(* [CH1]), which has a key_share extension (4.1.4 and 4.2: no extension that *)
(* the client did not offer, but the cookie), with a legal suite, a group    *)
(* that is legal and for which the client sent no key share, and the         *)
(* extensions of tls_hrr_exts_ok.                                            *)

let tls_srv_hrr_ok = define
 `tls_srv_hrr_ok cfg [] (hrr:tls_server_hello) = F /\
  tls_srv_hrr_ok cfg [m1] hrr =
    (tls_sh_is_hrr hrr /\ tls_server_hello_wf hrr /\
     tls_sh_version hrr = word 0x0303 /\ tls_sh_comp hrr = word 0 /\
     tls_hrr_exts_ok hrr /\
     tls_opt_all
      (\ch. ~(tls_ch_ext ch tls_ext_key_share = NONE) /\
            tls_sh_sid hrr = tls_ch_sid ch /\
            tls_suite_legal cfg ch (tls_sh_suite hrr) /\
            tls_opt_all (\g. tls_group_legal cfg ch g /\ ~tls_has_share ch g)
                        (tls_hrr_group hrr))
      (tls_msg_ch m1)) /\
  tls_srv_hrr_ok cfg (CONS m1 (CONS m2 r)) hrr = F`;;

(* ServerHello sent (4.1.3): echoes the session id (of the last              *)
(* ClientHello), a legal suite and group (those of the HelloRetryRequest if  *)
(* there was one), and a key_share entry of a key pair (g,x) whose public    *)
(* value is kx, with the shared secret ss of x and the client's share cx for *)
(* the group.                                                                *)

let tls_srv_sh_ok = new_definition
 `tls_srv_sh_ok P cfg ss (ms:(byte list)list) (sh:tls_server_hello) <=>
    ~tls_sh_is_hrr sh /\ tls_server_hello_wf sh /\
    tls_sh_version sh = word 0x0303 /\ tls_sh_comp sh = word 0 /\
    tls_sh_exts_two sh /\
    tls_opt_all
     (\ch. tls_sh_sid sh = tls_ch_sid ch /\
           tls_suite_legal cfg ch (tls_sh_suite sh) /\
           (!hrr. tls_ms_sh ms = SOME hrr
                  ==> tls_sh_suite sh = tls_sh_suite hrr) /\
           tls_opt_all
            (\(g,kx).
               tls_group_legal cfg ch g /\
               (!hrr. tls_ms_sh ms = SOME hrr
                      ==> tls_hrr_group hrr = SOME g) /\
               ?x. kx = tls_p_pub P (tls_group_nid g) x /\
                   tls_opt_all
                    (\ks. EX (\(h,cx). h = g /\
                                       ss = tls_p_dh P (tls_group_nid g) x
                                              (tls_p_pt P (tls_group_nid g)
                                                 cx)) ks)
                    (tls_ch_shares ch))
            (tls_sh_ext_decode tls_get_key_share_server sh tls_ext_key_share))
     (tls_ms_ch ms)`;;

(* EncryptedExtensions sent (4.3.1): each extension once, of a type that     *)
(* RFC 8446, 4.2 allows in EncryptedExtensions (or another RFC does), that   *)
(* the client offered (4.2: no unsolicited extensions), with a body that the *)
(* RFCs fix: server_name (RFC 6066, 3: empty), max_fragment_length (RFC 6066,*)
(* 4: the value that the client offered), supported_groups (4.2.7), ALPN     *)
(* (a protocol of the client's list: not checked, the v1 configuration has   *)
(* no ALPN) and record_size_limit (RFC 8449: two bytes, RFC 8448 has one).   *)
(* The whitelist is closed: the image's list of EncryptedExtensions has five *)
(* types (server_name, max_fragment_length, ALPN, QUIC parameters, early     *)
(* data), of which the configuration of version 1 leaves server_name.        *)

let tls_ee_ext_ok = new_definition
 `tls_ee_ext_ok (ch:tls_client_hello) (t:int16) (d:byte list) <=>
    ~(tls_ch_ext ch t = NONE) /\
    ((t = tls_ext_server_name /\ d = []) \/
     (t = tls_ext_max_fragment_length /\ tls_ch_ext ch t = SOME d /\
      LENGTH d = 1) \/
     t = tls_ext_supported_groups \/
     t = tls_ext_application_layer_protocol_negotiation \/
     (t = word 0x001c /\ LENGTH d = 2))`;;

let tls_srv_ee_ok = new_definition
 `tls_srv_ee_ok (cfg:tls_cfg) (ms:(byte list)list) (es:tls_exts) <=>
    tls_encrypted_extensions_wf es /\ tls_distinct (MAP FST es) /\
    tls_opt_all (\ch. ALL (\(t,d). tls_ee_ext_ok ch t d) es) (tls_ms_ch ms)`;;

(* Certificate sent (4.4.2): an empty context (no CertificateRequest was     *)
(* sent), a non-empty certificate_list ("MUST always be non-empty"), the     *)
(* chain of a configured certificate that can sign with a scheme that the    *)
(* client accepts, and entry extensions of the types allowed there           *)
(* (status_request, signed_certificate_timestamp) that the client offered.   *)

let tls_srv_cert_ok = new_definition
 `tls_srv_cert_ok cfg (ms:(byte list)list)
    (c:byte list,cs:(byte list#tls_exts)list) <=>
    tls_certificate_wf (c,cs) /\ c = [] /\ ~(cs = []) /\
    tls_opt_all
     (\ch. EX (\cert. EX (tls_cert_legal cfg ch cert) (tls_cert_schemes cert)
                      /\ MAP FST cs = tls_cert_chain cert) (tls_cfg_certs cfg)
           /\
           ALL (\(d,es). tls_distinct (MAP FST es) /\
                 ALL (\(t,x). (t = tls_ext_status_request \/
                               t = tls_ext_signed_certificate_timestamp) /\
                              ~(tls_ch_ext ch t = NONE)) es) cs)
     (tls_ms_ch ms)`;;

(* The certificate of the last Certificate message among ms.                 *)

let tls_ms_cert = new_definition
 `tls_ms_cert ms =
    tls_last_dec (tls_dec_typed tls_msg_certificate tls_get_certificate) ms`;;

let tls_opt_chain = define
 `tls_opt_chain NONE = []:(byte list)list /\
  tls_opt_chain (SOME (c:byte list,cs:(byte list#tls_exts)list)) =
    MAP FST cs`;;

(* CertificateVerify sent (4.4.3): a scheme that the key of the chain just   *)
(* sent can make, that RFC 8446 allows and the client accepts, and a valid   *)
(* signature, by the private key of that certificate, of the content (64     *)
(* spaces, context string, 0, Transcript-Hash(..Certificate)).               *)

let tls_srv_cv_ok = new_definition
 `tls_srv_cv_ok P cfg (ms:(byte list)list) (ss:int16,sg:byte list) <=>
    tls_certificate_verify_wf (ss,sg) /\
    tls_opt_all
     (\ch. EX (\cert. tls_opt_chain (tls_ms_cert ms) = tls_cert_chain cert /\
                      tls_cert_legal cfg ch cert ss /\
                      tls_p_SIG P (tls_cert_key cert) ss
                        (tls_cv_content (tls_p_H P) (tls_ms_suite ms) ms) sg)
              (tls_cfg_certs cfg))
     (tls_ms_ch ms)`;;

(* Finished (4.4.4): the verify_data of the server (sent) or the client      *)
(* (received), HMAC of the finished key of the handshake traffic secret over *)
(* the transcript hash up to the message before it.                          *)

let tls_srv_fin_ok = new_definition
 `tls_srv_fin_ok P ss (client:bool) (ms:(byte list)list) (vd:byte list) <=>
    let H = tls_p_H P and c = tls_ms_suite ms in
    vd = tls_verify_data H c
          ((if client then tls_c_hs_secret else tls_s_hs_secret)
             H c ss (tls_sh_prefix ms)) ms`;;

(* The client's Finished as the library takes it: the body is the verify_    *)
(* data and anything after it, as long as the length of the body is the      *)
(* length of the verify_data modulo 256 (the relaxation REL_FIN; RFC 8446, 4 *)
(* asks for exactly Hash.length bytes).                                      *)

let tls_srv_cfin_ok = new_definition
 `tls_srv_cfin_ok P ss (ms:(byte list)list) (body:byte list) <=>
    ?vd junk. body = APPEND vd junk /\
              LENGTH body MOD 256 = tls_suite_hl (tls_ms_suite ms) /\
              tls_srv_fin_ok P ss T ms vd`;;

(* The messages in one definition, by direction (T: received by the server). *)

let tls_srv_ok = new_definition
 `tls_srv_ok P cfg ss (ms:(byte list)list) (recv:bool) (m:byte list) <=>
    tls_opt_all
     (\(t,body).
        if recv then
          (t = tls_msg_client_hello /\
           tls_opt_all (tls_srv_ch_ok cfg ms) (tls_msg_ch m)) \/
          (t = tls_msg_finished /\ tls_srv_cfin_ok P ss ms body)
        else
          (t = tls_msg_server_hello /\
           tls_opt_all
            (\sh. tls_srv_hrr_ok cfg ms sh \/ tls_srv_sh_ok P cfg ss ms sh)
            (tls_decode tls_get_server_hello body)) \/
          (t = tls_msg_encrypted_extensions /\
           tls_opt_all (tls_srv_ee_ok cfg ms)
             (tls_decode tls_get_encrypted_extensions body)) \/
          (t = tls_msg_certificate /\
           tls_opt_all (tls_srv_cert_ok cfg ms)
             (tls_decode tls_get_certificate body)) \/
          (t = tls_msg_certificate_verify /\
           tls_opt_all (tls_srv_cv_ok P cfg ms)
             (tls_decode tls_get_certificate_verify body)) \/
          (t = tls_msg_finished /\
           tls_opt_all
             (tls_srv_fin_ok P ss F ms)
             (tls_decode (tls_get_finished (tls_suite_hl (tls_ms_suite ms)))
                         body)))
     (tls_decode tls_get_handshake m)`;;

(* ------------------------------------------------------------------------- *)
(* The classes of ClientHello on which the library sends something that RFC  *)
(* 8446 does not allow (class (b) of section 3.3 of the design): the theorem *)
(* says nothing after such a message (tls_srv_exit, part 6). ms are the      *)
(* messages before the ClientHello ch.                                       *)
(*  X1  not in scope: TLS 1.3 not offered, early data, QUIC parameters or a  *)
(*      pre_shared_key extension (an offer of a PSK);                        *)
(*  X2  signature_algorithms absent, empty or malformed (RFC 9.2 asks for an *)
(*      abort): the library signs with a scheme that the client did not      *)
(*      offer;                                                               *)
(*  X3  supported_groups absent, empty or malformed: the HelloRetryRequest   *)
(*      names a default curve;                                               *)
(*  X4  (first ClientHello) an entry for a group that the server could use,  *)
(*      and none that AWS-LC decodes (ptv of the primitives): the library    *)
(*      ignores the entries (RFC 4.2.8.2 asks for an abort) and sends an     *)
(*      HelloRetryRequest that may name a group for which the client sent an *)
(*      entry (the client aborts: 4.2.8);                                    *)
(*  X5  (second ClientHello, after the HelloRetryRequest m2 for the group g) *)
(*      no key_share extension (the library sends a ServerHello without one, *)
(*      then fails) or exactly one entry, for another group (the ServerHello *)
(*      is for that group, not g);                                           *)
(*  X6  (first ClientHello) no key_share extension: the library sends a     *)
(*      HelloRetryRequest with no key_share extension (4.1.4: "would not     *)
(*      result in any change").                                              *)
(*  X12 (second ClientHello, after the HelloRetryRequest m2 for the group g) *)
(*      the hello does not have both: g legal for it (tls_group_legal: in    *)
(*      its supported_groups and allowed by the policy, as the ServerHello   *)
(*      needs) and an entry for g that AWS-LC decodes (tls_has_valid_share:  *)
(*      ptv of the primitives, as in X4). So: no key_share extension, an     *)
(*      empty list, entries for other groups only, entries for g whose       *)
(*      points the library rejects (off the curve, of the wrong length or    *)
(*      empty), an extension that does not decode, or a hello whose          *)
(*      supported_groups lack g (or that the policy refuses) even if its     *)
(*      entry for g decodes. X12 contains X5, which stays as it is (it needs *)
(*      no primitives). With no entry that decodes the library keeps no      *)
(*      client key (the curve of the client is NULL, which the key share     *)
(*      selection of the TLS 1.3 machine allows), sends nothing wrong at     *)
(*      that point and fails later, at the ServerHello that it has to send   *)
(*      (a bad key share), where RFC 8446, 4.1.2 and 4.2.8 ask for an abort  *)
(*      with illegal_parameter: a client error that the image treats late.   *)
(*      For a g that the hello does not offer, the library keeps the entry   *)
(*      only if the slot of the curve of g is not NULL, which the            *)
(*      supported_groups of this hello record or the first hello left (the   *)
(*      invariant bounds the old slots only from above): nothing is derived  *)
(*      for it, and the model has no ServerHello for it either               *)
(*      (tls_srv_sh_ok needs g legal for the last hello). The key exchange   *)
(*      of the invariant (the client key is NULL exactly when the hello has  *)
(*      no share for the group chosen) fails after a hello whose only entry  *)
(*      for g is rejected, so nothing is claimed. The class is for the       *)
(*      second hello only (the first one, with no usable share, gets a       *)
(*      HelloRetryRequest: X4, X6); it is conservative where the library     *)
(*      fails at once (an empty list, two entries);                          *)
(*  X0  (a statement about the bytes read, not about a message) the next     *)
(*      record to read, after the complete records accepted, starts with a   *)
(*      byte that has the bit 7 set: the library reads it with the framing   *)
(*      of an SSL 2.0 record (the first byte of the record header, in every  *)
(*      state: probes Q6, Q8 of the oracle), which is a TLS 1.2 ClientHello  *)
(*      in the first state when the policy allows TLS 1.2 (second review,    *)
(*      1.5), waits for more bytes, or fails; see tls_x0 (part 7);           *)
(*  X7  a ClientHello (the first, or the second after a HelloRetryRequest)   *)
(*      followed in the same plaintext record by the beginning of another    *)
(*      handshake message (an incomplete one): the library moves those bytes *)
(*      to the buffer of the message that it is going to send, fails with    *)
(*      S2N_ERR_NULL and has sent them in a handshake record (probes R-144,  *)
(*      R-168 of the oracle: an echo of bytes of the client; not claimed);   *)
(*      see tls_x7 (part 7);                                                 *)
(*  X8  a change_cipher_spec record that follows an incomplete handshake     *)
(*      message (a fragment of a ClientHello, after a HelloRetryRequest or   *)
(*      in any other state in which the server waits for the client,         *)
(*      tls_srv_waits), plaintext with ANY byte or protected with the inner  *)
(*      type 20 and one byte: the library accepts the record (its handler    *)
(*      looks only at the first byte of handshake.io) and DROPS the fragment *)
(*      (handshake.io is empty at the end of the call, which is blocked on   *)
(*      read; the rest of the message then fails: probe ccs_discard, R-158   *)
(*      of the oracle), so the memory is not that of the view (RFC 8446, 5.1 *)
(*      forbids the interleaving); see tls_x8 (part 7);                      *)
(*  X9  a handshake record that holds, after the messages of the trace, a   *)
(*      complete message followed by at least one more byte (any bytes: a    *)
(*      coalesced record, RFC 8446, 5.1; a Finished and a byte, a            *)
(*      ClientHello and a second message): the library calls the handler of  *)
(*      the first message with the bytes after it still unread, and fails    *)
(*      on them (BAD_MESSAGE), so that nothing is claimed; see tls_x9        *)
(*      (part 7);                                                            *)
(*  X13 an alert record of two bytes whose description is close_notify (0),  *)
(*      at any level (the record read has type 21: a plaintext one, or a     *)
(*      protected one; the class does not ask that the ServerHello be sent,  *)
(*      which only makes it larger), in a state in which the server waits    *)
(*      for the client: the library accepts it in every state, marks the     *)
(*      connection closed for reading and returns 0, and the driver wipes    *)
(*      the record and goes on; the wire of the model (tls_wire_in) has only *)
(*      the alerts [level; 90] (user_canceled), and a close_notify during    *)
(*      the handshake (legal: RFC 8446, 6.1) has no step in the model, so    *)
(*      nothing is claimed; see tls_x13 (part 7).                            *)
(*  X14 the records accepted include 2^64 protected ones or more (tls_n_prot *)
(*      of the records of the view): the sequence number of the record layer *)
(*      of the library is a 64-bit counter and the number of the model is a  *)
(*      number; the image counts the bytes read modulo 2^64 (wire_bytes_in), *)
(*      so no invariant bounds the number of records read, and nothing is    *)
(*      claimed after that many records (a scope limit that costs nothing:   *)
(*      no run of the image reads them); see tls_x14 (part 7).               *)
(* ------------------------------------------------------------------------- *)

let tls_x4 = new_definition
 `tls_x4 P cfg ch <=>
    tls_opt_ex (\g k. tls_group_legal cfg ch g /\
                      ~tls_p_ptv P (tls_group_nid g) k) (tls_ch_shares ch) /\
    ~tls_opt_ex (\g k. tls_group_legal cfg ch g /\
                       tls_p_ptv P (tls_group_nid g) k) (tls_ch_shares ch)`;;

let tls_one_other_share = define
 `tls_one_other_share NONE (g:int16) = F /\
  tls_one_other_share (SOME []) g = F /\
  tls_one_other_share (SOME (CONS (g2,k) [])) g = ~(g2 = g) /\
  tls_one_other_share (SOME (CONS a (CONS b l))) g = F`;;

let tls_opt_nonempty = define
 `tls_opt_nonempty NONE = F /\
  tls_opt_nonempty (SOME (l:A list)) = ~(l = [])`;;

let tls_x5 = define
 `tls_x5 [] (ch:tls_client_hello) = F /\
  tls_x5 [m1] ch = F /\
  tls_x5 [m1;m2] ch =
    tls_opt_all
      (\hrr. tls_opt_all
              (\g. tls_ch_ext ch tls_ext_key_share = NONE \/
                   tls_one_other_share (tls_ch_shares ch) g)
              (tls_hrr_group hrr))
      (tls_dec_typed tls_msg_server_hello tls_get_server_hello m2) /\
  tls_x5 (CONS m1 (CONS m2 (CONS m3 r))) ch = F`;;

(* X12 (second ClientHello, after the HelloRetryRequest m2 for the group g): *)
(* the group g is not legal for the hello (tls_group_legal: in its           *)
(* supported_groups, allowed by the policy), or the key_share extension has  *)
(* no entry for g that AWS-LC decodes (tls_has_valid_share). The group is    *)
(* the one of the HelloRetryRequest (tls_hrr_group), as in X5. The class     *)
(* holds of the second ClientHello of the trace [m1; m2] only: the first one *)
(* is not in it (a missing or unusable share there means a                   *)
(* HelloRetryRequest; X4 and X6 are its classes). It contains X5, which      *)
(* stays as it is: it needs no primitives.                                   *)

let tls_x12 = define
 `tls_x12 P cfg [] (ch:tls_client_hello) = F /\
  tls_x12 P cfg [m1] ch = F /\
  tls_x12 P cfg [m1;m2] ch =
    tls_opt_all
      (\hrr. tls_opt_all
               (\g. ~(tls_group_legal cfg ch g /\ tls_has_valid_share P ch g))
               (tls_hrr_group hrr))
      (tls_dec_typed tls_msg_server_hello tls_get_server_hello m2) /\
  tls_x12 P cfg (CONS m1 (CONS m2 (CONS m3 r))) ch = F`;;

let tls_exit_ch = new_definition
 `tls_exit_ch P (cfg:tls_cfg) (ms:(byte list)list) (ch:tls_client_hello) <=>
    ~tls_ch_in_scope ch \/ tls_ch_sigalgs ch = NONE \/
    ~tls_opt_nonempty (tls_ch_groups ch) \/
    (ms = [] /\ (tls_ch_ext ch tls_ext_key_share = NONE \/
                 tls_x4 P cfg ch)) \/
    tls_x5 ms ch \/ tls_x12 P cfg ms ch`;;


let tls_exit_msg = new_definition
 `tls_exit_msg P (cfg:tls_cfg) (ms:(byte list)list) (m:byte list) <=>
    ?ch. tls_msg_ch m = SOME ch /\ tls_exit_ch P cfg ms ch`;;

(* ------------------------------------------------------------------------- *)
(* The class X12 (tls_x12): the second ClientHello after a HelloRetryRequest *)
(* for the group g has g not legal for it, or no entry for g that AWS-LC     *)
(* decodes. It holds exactly when that is the case (TLS_X12_CLAUSE),         *)
(* contains X5 (TLS_X12_X5), is a class of tls_exit_ch (TLS_X12_EXIT) and is *)
(* empty for every other trace than [CH1; HRR] (TLS_X12_SHAPE: the first     *)
(* ClientHello, which gets a HelloRetryRequest when it has no usable share,  *)
(* is not in it). A ClientHello of the second kind that is not in            *)
(* tls_exit_ch has g legal and an entry for g that AWS-LC decodes            *)
(* (TLS_NOT_EXIT_VALID_SHARE, with the entry in TLS_HAS_VALID_SHARE_MEM; for *)
(* the pending message m, with ~tls_exit_msg, TLS_NOT_EXIT_MSG_VALID_SHARE): *)
(* what the key exchange of the invariant needs to show that the client key  *)
(* is not NULL (a slot of the curve of g recorded by this hello, and an      *)
(* entry that the library keeps).                                            *)
(* ------------------------------------------------------------------------- *)

let TLS_EX_FST_MEM = prove
 (`!(l:(int16#byte list)list) (g:int16) (q:byte list->bool).
     EX (\(h,k). h = g /\ q k) l <=> ?k. MEM (g,k) l /\ q k`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; MEM] THEN
  X_GEN_TAC `g:int16` THEN X_GEN_TAC `q:byte list->bool` THEN
  X_CHOOSE_THEN `h1:int16` (X_CHOOSE_THEN `k1:byte list` SUBST_ALL_TAC)
    (ISPEC `h:int16#byte list` PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MESON_TAC[]);;

let TLS_HAS_VALID_SHARE_MEM = prove
 (`!P ch (g:int16).
     tls_has_valid_share P ch g <=>
     ?ks k. tls_ch_shares ch = SOME ks /\ MEM (g,k) ks /\
            tls_p_ptv P (tls_group_nid g) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_has_valid_share] THEN
  MP_TAC(ISPEC `tls_ch_shares ch` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_opt_ex; option_DISTINCT; OPTION_INJ] THEN
  REWRITE_TAC[TLS_EX_FST_MEM] THEN MESON_TAC[]);;

let TLS_HAS_VALID_SHARE_HAS = prove
 (`!P ch (g:int16). tls_has_valid_share P ch g ==> tls_has_share ch g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_HAS_VALID_SHARE_MEM; tls_has_share] THEN
  DISCH_THEN(X_CHOOSE_THEN `ks:(int16#byte list)list`
    (X_CHOOSE_THEN `k:byte list` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[tls_opt_has] THEN
  UNDISCH_TAC `MEM (g:int16,k:byte list) ks` THEN
  SPEC_TAC(`ks:(int16#byte list)list`,`l:(int16#byte list)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; tls_mem_fst] THEN
  X_CHOOSE_THEN `h1:int16` (X_CHOOSE_THEN `k1:byte list` SUBST_ALL_TAC)
    (ISPEC `h:int16#byte list` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[tls_mem_fst; PAIR_EQ] THEN ASM_MESON_TAC[]);;

let TLS_X12_NO_SHARE_CASES = prove
 (`!P ch (g:int16).
     (tls_ch_ext ch tls_ext_key_share = NONE \/
      tls_one_other_share (tls_ch_shares ch) g)
     ==> ~tls_has_valid_share P ch g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_has_valid_share] THEN
  ASM_CASES_TAC `tls_ch_ext ch tls_ext_key_share = NONE` THENL
   [ASM_REWRITE_TAC[tls_ch_shares; tls_opt_ex; EX] THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `tls_ch_shares ch` (cases "option")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tls_one_other_share; tls_opt_ex] THEN
    MP_TAC(ISPEC `a:(int16#byte list)list` (cases "list")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tls_one_other_share; EX] THEN
    MP_TAC(ISPEC `a1:(int16#byte list)list` (cases "list")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tls_one_other_share; EX] THEN
    X_CHOOSE_THEN `g2:int16` (X_CHOOSE_THEN `k:byte list` SUBST_ALL_TAC)
      (ISPEC `a0:int16#byte list` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[tls_one_other_share; EX] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[] THEN MESON_TAC[]]);;

let TLS_X12_MS_CASES = prove
 (`!ms:(byte list)list.
     ms = [] \/ (?m1. ms = [m1]) \/ (?m1 m2. ms = [m1;m2]) \/
     (?m1 m2 m3 r. ms = CONS m1 (CONS m2 (CONS m3 r)))`,
  GEN_TAC THEN
  MP_TAC(ISPEC `ms:(byte list)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `r1:(byte list)list`
      SUBST_ALL_TAC))) THENL [REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `r1:(byte list)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `m2:byte list` (X_CHOOSE_THEN `r2:(byte list)list`
      SUBST_ALL_TAC))) THENL [MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `r2:(byte list)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `m3:byte list` (X_CHOOSE_THEN `r3:(byte list)list`
      SUBST_ALL_TAC))) THENL [MESON_TAC[]; ALL_TAC] THEN
  MESON_TAC[]);;

let TLS_X12_X5 = prove
 (`!P cfg ms ch. tls_x5 ms ch ==> tls_x12 P cfg ms ch`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `ms:(byte list)list` TLS_X12_MS_CASES) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[tls_x5; tls_x12] THEN
  MP_TAC(ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello m2`
    (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_opt_all] THEN
  MP_TAC(ISPEC `tls_hrr_group a` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_opt_all] THEN
  MESON_TAC[TLS_X12_NO_SHARE_CASES]);;

let TLS_X12_EXIT = prove
 (`!P cfg ms ch. tls_x12 P cfg ms ch ==> tls_exit_ch P cfg ms ch`,
  REWRITE_TAC[tls_exit_ch] THEN MESON_TAC[]);;

let TLS_X12_SHAPE = prove
 (`!P cfg (ch:tls_client_hello).
     ~tls_x12 P cfg [] ch /\
     (!m1. ~tls_x12 P cfg [m1] ch) /\
     (!m1 m2 m3 r. ~tls_x12 P cfg (CONS m1 (CONS m2 (CONS m3 r))) ch)`,
  REWRITE_TAC[tls_x12]);;

let TLS_X12_CLAUSE = prove
 (`!P cfg m1 m2 ch (hrr:tls_server_hello) g.
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 = SOME hrr /\
     tls_hrr_group hrr = SOME g
     ==> (tls_x12 P cfg [m1;m2] ch <=>
          ~(tls_group_legal cfg ch g /\ tls_has_valid_share P ch g))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tls_x12; tls_opt_all]);;

let TLS_NOT_EXIT_VALID_SHARE = prove
 (`!P cfg m1 m2 ch (hrr:tls_server_hello) g.
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 = SOME hrr /\
     tls_hrr_group hrr = SOME g /\
     ~tls_exit_ch P cfg [m1;m2] ch
     ==> tls_group_legal cfg ch g /\ tls_has_valid_share P ch g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `m1:byte list`; `m2:byte list`;
                `ch:tls_client_hello`; `hrr:tls_server_hello`; `g:int16`]
               TLS_X12_CLAUSE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~tls_exit_ch P cfg [m1;m2] ch` THEN
  REWRITE_TAC[tls_exit_ch] THEN MESON_TAC[]);;

let TLS_NOT_EXIT_MSG_VALID_SHARE = prove
 (`!P cfg m1 m2 m ch (hrr:tls_server_hello) g.
     tls_msg_ch m = SOME ch /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 = SOME hrr /\
     tls_hrr_group hrr = SOME g /\
     ~tls_exit_msg P cfg [m1;m2] m
     ==> tls_group_legal cfg ch g /\ tls_has_valid_share P ch g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TLS_NOT_EXIT_VALID_SHARE THEN
  MAP_EVERY EXISTS_TAC [`m1:byte list`; `m2:byte list`;
                        `hrr:tls_server_hello`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~tls_exit_msg P cfg [m1;m2] m` THEN
  REWRITE_TAC[tls_exit_msg] THEN ASM_MESON_TAC[]);;
