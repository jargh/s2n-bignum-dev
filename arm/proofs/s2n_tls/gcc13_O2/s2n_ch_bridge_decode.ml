(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The decoders of the ClientHello chain against the RFC side (lemmas        *)
(* only, no machine code). The library decodes the body of a ClientHello     *)
(* with s2n_get_client_hello_gcc13_O2 (s2n_client_hello_parse_raw_spec.ml:   *)
(* the parse that s2n_parse_client_hello does) and the RFC side of the       *)
(* top-level theorem reads the same bytes with tls_msg_ch (the lenient       *)
(* decoder of the design, section 3.3, and the repair of the compression     *)
(* methods). Here: the library's decode of a body is the lenient decode of   *)
(* it (S2N_CHB_LENIENT, S2N_CHB_MSG_CH: tls_msg_ch of the message is the     *)
(* repaired hello), the accessors are not changed by the repair              *)
(* (S2N_CHB_REPAIR_ACCESSORS), the bytes of a decoded hello                  *)
(* (S2N_CHB_HELLO_BYTES_SOME and _NONE) and the places of its parts in the   *)
(* message in memory (the list of cipher suites, the block of extensions     *)
(* and the data of each extension), the list e of the cipher suites that     *)
(* s2n_set_cipher_as_server reads from the wire (S2N_CHB_SUITES_E: e k is    *)
(* the k-th suite of the hello), and the table of the 21 supported           *)
(* extensions that the library builds from the hello                         *)
(* (s2n_parsed_extensions_list_gcc13_O2) as                                  *)
(* s2n_extension_list_process_spec.ml reads it: for a supported type t the   *)
(* entry of its id has the data pointer, size, type and flag of the first    *)
(* extension of that type in the hello (S2N_CHB_TABLE_PRESENT), or is zero   *)
(* if there is none (S2N_CHB_TABLE_ABSENT), so that the data seen by the     *)
(* callbacks (ed) are the RFC's tls_ch_ext (S2N_CHB_ED_PRESENT,              *)
(* S2N_CHB_ED_ABSENT) and the extension is received (data pointer not        *)
(* NULL) exactly when the RFC says it is present (S2N_CHB_RECD_PRESENT).     *)
(* The last lemmas relate the decoders that the callbacks use                *)
(* (supported_groups, signature_algorithms, supported_versions, key_share)   *)
(* to the RFC-side views of the hello tls_ch_groups, tls_ch_sigalgs,         *)
(* tls_ch_versions and tls_ch_shares: when the RFC decode succeeds, the      *)
(* library's decode of the same data gives the same list; conversely (the    *)
(* _OF lemmas), when the library's decode of the data of the extension       *)
(* gives a list that is not empty the RFC-side view is that list (the        *)
(* library also accepts an empty list, for which the RFC-side view is        *)
(* NONE: the exit classes X2 and X3; a list of more than 128 signature       *)
(* schemes is an error of the library). The last part is about the           *)
(* extensions seen: after s2n_extension_list_process the bitmap              *)
(* extension_requests_received (the 3 bytes at conn + 83) has the bit of     *)
(* the id of each extension of the hello that the list processes as a        *)
(* request at a version at least its minimum (S2N_CHB_BITMAP_PRESENT), and   *)
(* a bit that is set was set before the call or the hello has the            *)
(* extension (S2N_CHB_BITMAP_ONLY), by induction over the calls of the       *)
(* list (S2N_CHB_STEP_RCV, S2N_CHB_CONN_RCV).                                *)
(* ========================================================================= *)

needs "common/tls13_server_policy.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_cipher_as_server_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_groups_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_supported_sig_scheme_list_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extensions_client_supported_versions_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 1. The decode of the library is the lenient decode of the design,    *)
(* and the message that holds the body.                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_chb_is_app name th =
  try fst(dest_const(repeat rator (concl th))) = name with _ -> false;;

let S2N_CHB_EXTLIST_REFINES = prove
 (`!l. ~(LENGTH l < 2)
       ==> tls_refines (s2n_get_extension_list_gcc13_O2 l)
                       (tls_get_extensions 0 (2 EXP 16 - 1) l)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[s2n_get_extension_list_gcc13_O2] THEN
  SPEC_TAC(`tls_get_extensions 0 (2 EXP 16 - 1) l`,
           `m:(tls_exts#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_bind; tls_refines] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CHB_LENIENT = prove
 (`!l. tls_refines (s2n_get_client_hello_gcc13_O2 l)
                   (tls_get_client_hello_lenient l)`,
  GEN_TAC THEN
  REWRITE_TAC[s2n_get_client_hello_gcc13_O2; tls_get_client_hello_lenient] THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_REFINES_REFL] THEN
  MATCH_MP_TAC TLS_BIND_MONO THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_CHB_EXTLIST_REFINES THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[TLS_REFINES_REFL]]);;

let S2N_CHB_LENIENT_SOME = prove
 (`!l h r. s2n_get_client_hello_gcc13_O2 l = SOME(h,r)
           ==> tls_get_client_hello_lenient l = SOME(h,r)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `l:byte list` S2N_CHB_LENIENT) THEN
  REWRITE_TAC[tls_refines] THEN
  DISCH_THEN(MP_TAC o SPEC `(h:tls_client_hello,r:byte list)`) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHB_MSG_CH = prove
 (`!m body h r.
     tls_decode tls_get_handshake m = SOME(word 1:byte,body) /\
     s2n_get_client_hello_gcc13_O2 body = SOME(h,r)
     ==> tls_msg_ch m = SOME(tls_ch_repair h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`body:byte list`; `h:tls_client_hello`; `r:byte list`]
         S2N_CHB_LENIENT_SOME) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[tls_msg_ch; tls_msg_ch_aux; tls_msg_client_hello;
                  tls_ch_dec]);;

let S2N_CHB_MSG_CH_HS = prove
 (`!body h r.
     tls_handshake_wf(word 1:byte,body) /\
     s2n_get_client_hello_gcc13_O2 body = SOME(h,r)
     ==> tls_msg_ch (tls_handshake(word 1:byte,body)) = SOME(tls_ch_repair h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CHB_MSG_CH THEN
  EXISTS_TAC `body:byte list` THEN EXISTS_TAC `r:byte list` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE) THEN
  DISCH_THEN(MP_TAC o SPECL [`tls_handshake(word 1:byte,body:byte list)`;
                             `(word 1:byte,body:byte list)`]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHB_REPAIR_ACCESSORS = prove
 (`!h. tls_ch_suites (tls_ch_repair h) = tls_ch_suites h /\
       tls_ch_sid (tls_ch_repair h) = tls_ch_sid h /\
       (!t. tls_ch_ext (tls_ch_repair h) t = tls_ch_ext h t) /\
       tls_ch_versions (tls_ch_repair h) = tls_ch_versions h /\
       tls_ch_groups (tls_ch_repair h) = tls_ch_groups h /\
       tls_ch_sigalgs (tls_ch_repair h) = tls_ch_sigalgs h /\
       tls_ch_shares (tls_ch_repair h) = tls_ch_shares h`,
  GEN_TAC THEN
  MP_TAC(ISPEC `h:tls_client_hello` (cases "tls_client_hello")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:int16`; `r:byte list`; `s:byte list`;
    `c:int16 list`; `m:byte list`; `e:tls_exts option`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!t. tls_ch_ext (ClientHello v r s c [word 0] e) t =
                    tls_ch_ext (ClientHello v r s c m e) t` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPEC `e:tls_exts option` (cases "option")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tls_ch_ext];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_ch_repair; tls_ch_suites; tls_ch_sid; tls_ch_versions;
                  tls_ch_groups; tls_ch_sigalgs; tls_ch_shares]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The bytes of a hello that the library decodes.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_DEC_U16 = REWRITE_RULE[tls_decodes] TLS_DECODES_GET_U16;;

let S2N_CHB_DEC_BYTES = REWRITE_RULE[tls_decodes]
  (SPEC `32` TLS_DECODES_GET_BYTES);;

let S2N_CHB_DEC_V1_32 = REWRITE_RULE[tls_decodes]
  (MATCH_MP (SPECL [`1`;`0`;`32`] TLS_DECODES_GET_VECTOR)
    (ARITH_RULE `32 < 256 EXP 1`));;

let S2N_CHB_DEC_V1_255 = REWRITE_RULE[tls_decodes]
  (MATCH_MP (SPECL [`1`;`0`;`2 EXP 8 - 1`] TLS_DECODES_GET_VECTOR)
    (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`));;

let S2N_CHB_DEC_CS = REWRITE_RULE[tls_decodes]
  (MATCH_MP (SPECL [`2`;`2`;`2 EXP 16 - 2`] TLS_DECODES_GET_U16_LIST)
    (ARITH_RULE `2 EXP 16 - 2 < 256 EXP 2`));;

let S2N_CHB_DEC_EXTS = REWRITE_RULE[tls_decodes]
  (MATCH_MP (SPECL [`0`;`2 EXP 16 - 1`] TLS_DECODES_GET_EXTENSIONS)
    (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`));;

let S2N_CHB_HELLO_BYTES_SOME = prove
 (`!l v r sid cs m es rest.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello v r sid cs m (SOME es),rest)
     ==> LENGTH r = 32 /\ LENGTH sid <= 32 /\ LENGTH m <= 255 /\
         tls_bounded 2 (2 EXP 16 - 2) (tls_list tls_u16 cs) /\
         s2n_extensions_distinct_gcc13_O2 es /\
         l = APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs))
               (APPEND (tls_vector 1 m)
                 (APPEND (tls_extensions es) rest)))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_get_client_hello_gcc13_O2; TLS_BIND_EQ_SOME;
              S2N_CHB_DEC_U16; S2N_CHB_DEC_BYTES; S2N_CHB_DEC_V1_32;
              S2N_CHB_DEC_V1_255; S2N_CHB_DEC_CS] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_cond(lhs(concl th)))) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "tls_client_hello";
                option_DISTINCT];
    ALL_TAC] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; option_INJ; PAIR_EQ;
              injectivity "tls_client_hello"] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
         is_var(lhs(concl th)) && is_var(rhs(concl th))
         then SUBST_ALL_TAC th else failwith "")) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                 then SUBST_ALL_TAC th else failwith "") THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     is_comb(lhs(concl th)) &&
     (try fst(dest_const(rator(lhs(concl th)))) =
          "s2n_get_extension_list_gcc13_O2" with _ -> false))) THEN
  ASM_REWRITE_TAC[s2n_get_extension_list_gcc13_O2; TLS_BIND_EQ_SOME;
                  S2N_CHB_DEC_EXTS] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_cond(lhs(concl th)))) THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
         is_var(lhs(concl th)) then SUBST_ALL_TAC th else failwith "")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_bounded; I_THM]) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  UNDISCH_TAC `0 <= LENGTH(m:byte list) /\ LENGTH m <= 2 EXP 8 - 1` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_CHB_HELLO_BYTES_NONE = prove
 (`!l v r sid cs m rest.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello v r sid cs m NONE,rest)
     ==> LENGTH r = 32 /\ LENGTH sid <= 32 /\ LENGTH m <= 255 /\
         tls_bounded 2 (2 EXP 16 - 2) (tls_list tls_u16 cs) /\
         LENGTH rest < 2 /\
         l = APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs))
               (APPEND (tls_vector 1 m) rest))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_get_client_hello_gcc13_O2; TLS_BIND_EQ_SOME;
              S2N_CHB_DEC_U16; S2N_CHB_DEC_BYTES; S2N_CHB_DEC_V1_32;
              S2N_CHB_DEC_V1_255; S2N_CHB_DEC_CS] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_cond(lhs(concl th)))) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "tls_client_hello"] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
           is_var(lhs(concl th)) then SUBST_ALL_TAC th else failwith "")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tls_bounded; I_THM]) THEN
    ASM_REWRITE_TAC[I_THM; tls_bounded] THEN
    UNDISCH_TAC `0 <= LENGTH(m:byte list) /\ LENGTH m <= 2 EXP 8 - 1` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[TLS_BIND_EQ_SOME; option_INJ; PAIR_EQ;
                injectivity "tls_client_hello"; option_DISTINCT] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_eq(lhs(concl th)))) THEN
    REWRITE_TAC[option_DISTINCT]]);;

(* ------------------------------------------------------------------------- *)
(* PART 3. The parts of the message in memory: the list of cipher suites,    *)
(* the block of extensions and the data of an extension.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_CHB_BYTELIST_MID = prove
 (`!(md:int64) p x y s.
     read (memory :> bytelist(md,LENGTH(APPEND p (APPEND x y)))) s =
     APPEND p (APPEND x y)
     ==> read (memory :> bytelist(word_add md (word(LENGTH p)),LENGTH x)) s =
         x`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[LENGTH_APPEND] THEN
  REWRITE_TAC[S2N_CHB_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_CHB_BYTELIST_APPEND] THEN
  SIMP_TAC[]);;

let S2N_CHB_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) a b. tls_list e (APPEND a b) =
                          APPEND (tls_list e a) (tls_list e b)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_CHB_ELEMENT_SPLIT = prove
 (`!(xs:A list) k. k < LENGTH xs
     ==> xs = APPEND (SUB_LIST(0,k) xs)
                     (CONS (EL k xs)
                           (SUB_LIST(k + 1,LENGTH xs - (k + 1)) xs))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LT] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:num` num_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[SUB_LIST_CLAUSES; APPEND; EL; HD; ADD_CLAUSES; ONE] THEN
    REWRITE_TAC[SUB_SUC; SUB_0; SUB_LIST_LENGTH];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; APPEND; EL; TL; CONS_11;
                ARITH_RULE `SUC n + 1 = SUC(n + 1)`; SUB_SUC] THEN
    ASM_MESON_TAC[]]);;

let S2N_CHB_LENGTH_LIST_U16 = prove
 (`!cs:int16 list. LENGTH(tls_list tls_u16 cs) = 2 * LENGTH cs`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16] THEN
  ARITH_TAC);;

let S2N_CHB_U16_INJ = prove
 (`!a b:int16. tls_u16 a = tls_u16 b ==> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_u16] THEN
  MP_TAC(ISPEC `a:int16` VAL_BOUND) THEN MP_TAC(ISPEC `b:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `val(a:int16)`; `val(b:int16)`] TLS_UINT_EQ) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_EQ] THEN ASM_MESON_TAC[]);;

let S2N_CHB_SUITES_BYTES = prove
 (`!(md:int64) v r sid cs tail s.
     LENGTH r = 32 /\
     read (memory :> bytelist(md,
       LENGTH(APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs)) tail)))))) s =
     APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs)) tail)))
     ==> read (memory :> bytelist(word_add md (word(37 + LENGTH sid)),
                                  2 * LENGTH cs)) s = tls_list tls_u16 cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`md:int64`;
    `APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
       (tls_uint 2 (LENGTH(tls_list tls_u16 cs)))))`;
    `tls_list tls_u16 cs`; `tail:byte list`; `s:armstate`]
    S2N_CHB_BYTELIST_MID) THEN
  SUBGOAL_THEN
   `APPEND (APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
       (tls_uint 2 (LENGTH(tls_list tls_u16 cs))))))
     (APPEND (tls_list tls_u16 cs) tail) =
    APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs)) tail)))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[tls_vector; APPEND_ASSOC]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT;
              LENGTH_TLS_VECTOR; S2N_CHB_LENGTH_LIST_U16] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 + 32 + (1 + LENGTH(sid:byte list)) + 2 =
                37 + LENGTH sid` (fun th -> REWRITE_TAC[th]) THEN
  ARITH_TAC);;

let S2N_CHB_LIST_ELEMENT_BYTES = prove
 (`!(a:int64) (cs:int16 list) k s.
     read (memory :> bytelist(a,2 * LENGTH cs)) s = tls_list tls_u16 cs /\
     k < LENGTH cs
     ==> read (memory :> bytelist(word_add a (word(2 * k)),2)) s =
         tls_u16 (EL k cs)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`cs:int16 list`; `k:num`] S2N_CHB_ELEMENT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `pre = SUB_LIST(0,k) (cs:int16 list)` THEN
  ABBREV_TAC `post = SUB_LIST(k + 1,LENGTH cs - (k + 1)) (cs:int16 list)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_list tls_u16 (cs:int16 list) =
    APPEND (tls_list tls_u16 pre)
           (APPEND (tls_u16 (EL k cs)) (tls_list tls_u16 post))`
    (LABEL_TAC "L") THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [ASSUME `cs = APPEND pre (CONS (EL k (cs:int16 list)) post)`] THEN
    REWRITE_TAC[S2N_CHB_TLS_LIST_APPEND; TLS_LIST_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(pre:int16 list) = k` ASSUME_TAC THENL
   [EXPAND_TAC "pre" THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 * LENGTH(cs:int16 list) = LENGTH(tls_list tls_u16 cs)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[S2N_CHB_LENGTH_LIST_U16]; ALL_TAC] THEN
  UNDISCH_TAC `read (memory :> bytelist (a,LENGTH (tls_list tls_u16
                 (cs:int16 list)))) s = tls_list tls_u16 cs` THEN
  USE_THEN "L" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CHB_BYTELIST_MID) THEN
  REWRITE_TAC[LENGTH_TLS_U16; S2N_CHB_LENGTH_LIST_U16] THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHB_SUITES_E = prove
 (`!(wire:int64) (cs:int16 list) (e:num->int16) (cnt:int32) s.
     read (memory :> bytelist(wire,2 * LENGTH cs)) s = tls_list tls_u16 cs /\
     val cnt = LENGTH cs /\
     s2n_sca_wire_gcc13_O2 wire cnt (word 2) e s
     ==> !k. k < LENGTH cs ==> e k = EL k cs`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CHB_U16_INJ THEN
  MP_TAC(SPECL [`wire:int64`; `cs:int16 list`; `k:num`; `s:armstate`]
    S2N_CHB_LIST_ELEMENT_BYTES) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> try
    fst(dest_const(rator(rator(rator(rator(rator(concl th))))))) =
    "s2n_sca_wire_gcc13_O2" with _ -> false)) THEN
  REWRITE_TAC[s2n_sca_wire_gcc13_O2] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `0 + k * 2 = 2 * k` (fun th -> REWRITE_TAC[th]) THENL
   [ARITH_TAC; ALL_TAC] THEN MESON_TAC[]);;

let S2N_CHB_EXT_BLOCK_BYTES = prove
 (`!(md:int64) v r sid cs m es rest s.
     LENGTH r = 32 /\
     read (memory :> bytelist(md,
       LENGTH(APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs))
               (APPEND (tls_vector 1 m)
                 (APPEND (tls_extensions es) rest)))))))) s =
     APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs))
               (APPEND (tls_vector 1 m)
                 (APPEND (tls_extensions es) rest)))))
     ==> read (memory :> bytelist(
            word_add md (word(40 + LENGTH sid + 2 * LENGTH cs + LENGTH m)),
            LENGTH(tls_list tls_extension es))) s =
         tls_list tls_extension es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`md:int64`;
    `APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
       (APPEND (tls_vector 2 (tls_list tls_u16 cs))
         (APPEND (tls_vector 1 m)
           (tls_uint 2 (LENGTH(tls_list tls_extension es)))))))`;
    `tls_list tls_extension es`; `rest:byte list`; `s:armstate`]
    S2N_CHB_BYTELIST_MID) THEN
  SUBGOAL_THEN
   `APPEND (APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
       (APPEND (tls_vector 2 (tls_list tls_u16 cs))
         (APPEND (tls_vector 1 m)
           (tls_uint 2 (LENGTH(tls_list tls_extension es))))))))
     (APPEND (tls_list tls_extension es) rest) =
    APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 sid)
              (APPEND (tls_vector 2 (tls_list tls_u16 cs))
               (APPEND (tls_vector 1 m)
                 (APPEND (tls_extensions es) rest)))))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[tls_extensions; tls_vector; APPEND_ASSOC]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT;
              LENGTH_TLS_VECTOR; S2N_CHB_LENGTH_LIST_U16] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 + 32 + (1 + LENGTH(sid:byte list)) +
                (2 + 2 * LENGTH(cs:int16 list)) +
                (1 + LENGTH(m:byte list)) + 2 =
                40 + LENGTH sid + 2 * LENGTH cs + LENGTH m`
   (fun th -> REWRITE_TAC[th]) THEN
  ARITH_TAC);;

let S2N_CHB_BLOCK_DECOMP = prove
 (`!(es:tls_exts) j t (d:byte list).
     j < LENGTH es /\ EL j es = (t,d)
     ==> ?post. tls_list tls_extension es =
          APPEND (APPEND (tls_list tls_extension (SUB_LIST(0,j) es))
                         (APPEND (tls_u16 t) (tls_uint 2 (LENGTH d))))
                 (APPEND d (tls_list tls_extension post))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`es:tls_exts`; `j:num`] S2N_CHB_ELEMENT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `pre = SUB_LIST(0,j) (es:tls_exts)` THEN
  ABBREV_TAC `post = SUB_LIST(j + 1,LENGTH es - (j + 1)) (es:tls_exts)` THEN
  DISCH_TAC THEN EXISTS_TAC `post:tls_exts` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [ASSUME `es = APPEND pre (CONS (t:int16,d:byte list) post)`] THEN
  REWRITE_TAC[S2N_CHB_TLS_LIST_APPEND; TLS_LIST_CLAUSES; tls_extension;
              tls_vector; APPEND_ASSOC]);;

let S2N_CHB_EXT_DATA_BYTES = prove
 (`!(base:int64) (es:tls_exts) j t (d:byte list) s.
     read (memory :> bytelist(base,LENGTH(tls_list tls_extension es))) s =
     tls_list tls_extension es /\
     j < LENGTH es /\ EL j es = (t,d)
     ==> read (memory :> bytelist(
            word_add base (word(LENGTH(tls_list tls_extension
                                         (SUB_LIST(0,j) es)) + 4)),
            LENGTH d)) s = d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`es:tls_exts`; `j:num`; `t:int16`; `d:byte list`]
    S2N_CHB_BLOCK_DECOMP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `post:tls_exts` (LABEL_TAC "L")) THEN
  UNDISCH_TAC `read (memory :> bytelist (base,LENGTH (tls_list tls_extension
                 (es:tls_exts)))) s = tls_list tls_extension es` THEN
  USE_THEN "L" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CHB_BYTELIST_MID) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT] THEN
  SUBGOAL_THEN `LENGTH(tls_list tls_extension (SUB_LIST(0,j) (es:tls_exts))) +
                (2 + 2) =
                LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4`
   (fun th -> REWRITE_TAC[th]) THEN ARITH_TAC);;

let S2N_CHB_EXT_LENGTHS = prove
 (`!(es:tls_exts) j t (d:byte list).
     j < LENGTH es /\ EL j es = (t,d)
     ==> LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4 + LENGTH d <=
         LENGTH(tls_list tls_extension es)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`es:tls_exts`; `j:num`; `t:int16`; `d:byte list`]
    S2N_CHB_BLOCK_DECOMP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `post:tls_exts` (LABEL_TAC "L")) THEN
  USE_THEN "L" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PART 4. The table of the extensions (the 704 bytes at the table of the    *)
(* hello, as the numbers that s2n_extension_list_process_spec.ml reads)      *)
(* for the extensions of the hello.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_INDEX_MEM = prove
 (`!(l:int16 list) t. MEM t l
     ==> s2n_extension_index_gcc13_O2 t l < LENGTH l /\
         EL (s2n_extension_index_gcc13_O2 t l) l = t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; s2n_extension_index_gcc13_O2] THEN
  X_GEN_TAC `t:int16` THEN ASM_CASES_TAC `t:int16 = h` THENL
   [ASM_REWRITE_TAC[LENGTH; EL; HD; LT_0] THEN DISCH_TAC THEN ARITH_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:int16`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LENGTH; EL; TL; LT_SUC] THEN SIMP_TAC[]]);;

let S2N_CHB_ID_MEM = prove
 (`!t. MEM t s2n_supported_extensions_gcc13_O2
       ==> s2n_extension_id_gcc13_O2 t < 21 /\
           EL (s2n_extension_id_gcc13_O2 t) s2n_supported_extensions_gcc13_O2 =
           t`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s2n_supported_extensions_gcc13_O2`; `t:int16`]
         S2N_CHB_INDEX_MEM) THEN
  ASM_REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHB_INDEX_NOT_MEM = prove
 (`!(l:int16 list) t. ~MEM t l
     ==> s2n_extension_index_gcc13_O2 t l = LENGTH l`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; s2n_extension_index_gcc13_O2; LENGTH; DE_MORGAN_THM] THEN
  X_GEN_TAC `t:int16` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:int16`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let S2N_CHB_ID_INJ = prove
 (`!t u. MEM t s2n_supported_extensions_gcc13_O2 /\
         s2n_extension_id_gcc13_O2 u = s2n_extension_id_gcc13_O2 t
         ==> u = t`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `MEM (u:int16) s2n_supported_extensions_gcc13_O2` THENL
   [MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN
    MP_TAC(SPEC `u:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    MP_TAC(SPECL [`s2n_supported_extensions_gcc13_O2`; `u:int16`]
           S2N_CHB_INDEX_NOT_MEM) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `s2n_extension_id_gcc13_O2 t`)) THEN
    REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
    REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
    ARITH_TAC]);;

let S2N_CHB_READ_BYTES8 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 1 = MIN 1 1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CHB_READ_BYTES16 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 2 <= n
     ==> read (memory :> bytes16(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_16; ARITH_RULE `16 = 8 * 2`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 2 = MIN 2 2` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CHB_READ_BYTES32 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 4 <= n
     ==> read (memory :> bytes32(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 4 = MIN 4 4` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CHB_READ_BYTES64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CHB_PDATA = prove
 (`!(list:int64) tab s k.
     read (memory :> bytes(list,704)) s = tab /\ k < 21
     ==> read (memory :> bytes64(word_add list (word(32 * k)))) s =
         s2n_elp_pdata_gcc13_O2 tab k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`list:int64`; `704`; `tab:num`; `32 * k`; `s:armstate`]
    S2N_CHB_READ_BYTES64) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_CHB_PSIZE = prove
 (`!(list:int64) tab s k.
     read (memory :> bytes(list,704)) s = tab /\ k < 21
     ==> read (memory :> bytes32(word_add list (word(32 * k + 8)))) s =
         s2n_elp_psize_gcc13_O2 tab k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`list:int64`; `704`; `tab:num`; `32 * k + 8`; `s:armstate`]
    S2N_CHB_READ_BYTES32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_psize_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_CHB_PTYPE = prove
 (`!(list:int64) tab s k.
     read (memory :> bytes(list,704)) s = tab /\ k < 21
     ==> read (memory :> bytes16(word_add list (word(32 * k + 24)))) s =
         s2n_elp_ptype_gcc13_O2 tab k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`list:int64`; `704`; `tab:num`; `32 * k + 24`; `s:armstate`]
    S2N_CHB_READ_BYTES16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_ptype_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_CHB_PPROC = prove
 (`!(list:int64) tab s k.
     read (memory :> bytes(list,704)) s = tab /\ k < 21
     ==> read (memory :> bytes8(word_add list (word(32 * k + 28)))) s =
         s2n_elp_pproc_gcc13_O2 tab k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`list:int64`; `704`; `tab:num`; `32 * k + 28`; `s:armstate`]
    S2N_CHB_READ_BYTES8) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_pproc_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_CHB_FIND_EXT_NONE = prove
 (`!t (es:tls_exts). tls_find_ext t es = NONE
     ==> !j. j < LENGTH es ==> ~(FST(EL j es) = t)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LT] THEN
  SPEC_TAC(`h:int16#byte list`,`h:int16#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int16`; `b:byte list`] THEN
  REWRITE_TAC[tls_find_ext] THEN
  ASM_CASES_TAC `a:int16 = t` THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN
  MP_TAC(ISPEC `j:num` num_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[EL; HD; TL; FST] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o UNDISCH o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

let S2N_CHB_FIND_EXT_SOME = prove
 (`!t (es:tls_exts) d. tls_find_ext t es = SOME d
     ==> ?j. j < LENGTH es /\ EL j es = (t,d)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; tls_find_ext; option_DISTINCT] THEN
  SPEC_TAC(`h:int16#byte list`,`h:int16#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int16`; `b:byte list`] THEN
  REWRITE_TAC[tls_find_ext] THEN
  ASM_CASES_TAC `a:int16 = t` THEN ASM_REWRITE_TAC[option_INJ] THENL
   [X_GEN_TAC `d:byte list` THEN DISCH_THEN SUBST_ALL_TAC THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[EL; HD; LT_0];
    X_GEN_TAC `d:byte list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:byte list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[EL; TL; LT_SUC]]);;

let S2N_CHB_TABLE_PRESENT = prove
 (`!list base es s tab t d j.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     j < LENGTH es /\ EL j es = (t:int16,d:byte list) /\
     MEM t s2n_supported_extensions_gcc13_O2
     ==> s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) =
           word_add base
            (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4)) /\
         s2n_elp_psize_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) =
           word(LENGTH d) /\
         s2n_elp_ptype_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) = t /\
         s2n_elp_pproc_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[s2n_parsed_extensions_list_gcc13_O2] o
    check (s2n_chb_is_app "s2n_parsed_extensions_list_gcc13_O2")) THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[FST] THEN
  REWRITE_TAC[s2n_parsed_extension_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun th ->
    MP_TAC(SPECL [`list:int64`; `tab:num`; `s:armstate`;
                  `s2n_extension_id_gcc13_O2 t`] th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC])
   [S2N_CHB_PDATA; S2N_CHB_PSIZE; S2N_CHB_PTYPE; S2N_CHB_PPROC] THEN
  ASM_MESON_TAC[]);;

let S2N_CHB_TABLE_ABSENT = prove
 (`!list base es s tab t.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     MEM t s2n_supported_extensions_gcc13_O2 /\
     tls_find_ext t es = NONE
     ==> s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) = word 0 /\
         s2n_elp_psize_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) = word 0 /\
         s2n_elp_ptype_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) = word 0 /\
         s2n_elp_pproc_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`] S2N_CHB_FIND_EXT_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add list
          (word(32 * s2n_extension_id_gcc13_O2 t)),32)) s = 0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[s2n_parsed_extensions_list_gcc13_O2] o
      check (s2n_chb_is_app "s2n_parsed_extensions_list_gcc13_O2")) THEN
    DISCH_THEN(MP_TAC o SPEC `s2n_extension_id_gcc13_O2 t`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`t:int16`; `FST(EL j (es:tls_exts))`] S2N_CHB_ID_INJ) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (th,off) ->
    MP_TAC(SPECL [`word_add list
                    (word(32 * s2n_extension_id_gcc13_O2 t)):int64`;
                  `32`; `0`; off; `s:armstate`] th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC])
   [S2N_CHB_READ_BYTES64,`0`; S2N_CHB_READ_BYTES32,`8`;
    S2N_CHB_READ_BYTES16,`24`; S2N_CHB_READ_BYTES8,`28`] THEN
  MAP_EVERY (fun th ->
    MP_TAC(SPECL [`list:int64`; `tab:num`; `s:armstate`;
                  `s2n_extension_id_gcc13_O2 t`] th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC])
   [S2N_CHB_PDATA; S2N_CHB_PSIZE; S2N_CHB_PTYPE; S2N_CHB_PPROC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
     DIV_0; WORD_ADD_0; ADD_CLAUSES; MULT_CLAUSES; EXP; DIV_1]) THEN
  ASM_MESON_TAC[]);;

let S2N_CHB_ED_PRESENT = prove
 (`!list base es s tab t d j ed.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     read (memory :> bytelist(base,LENGTH(tls_list tls_extension es))) s =
     tls_list tls_extension es /\
     LENGTH(tls_list tls_extension es) < 2 EXP 16 /\
     j < LENGTH es /\ EL j es = (t:int16,d:byte list) /\
     MEM t s2n_supported_extensions_gcc13_O2 /\
     read (memory :> bytelist(
        s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t),
        val(s2n_elp_psize_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t)))) s = ed
     ==> ed = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
                `tab:num`; `t:int16`; `d:byte list`; `j:num`]
         S2N_CHB_TABLE_PRESENT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`base:int64`; `es:tls_exts`; `j:num`; `t:int16`;
                `d:byte list`; `s:armstate`] S2N_CHB_EXT_DATA_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`es:tls_exts`; `j:num`; `t:int16`; `d:byte list`]
    S2N_CHB_EXT_LENGTHS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist(
        s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t),
        val(s2n_elp_psize_gcc13_O2 tab
              (s2n_extension_id_gcc13_O2 t)))) s = ed` THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `LENGTH(d:byte list) MOD 2 EXP 32 = LENGTH d`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ARITH_RULE `2 EXP 16 <= 2 EXP 32`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[]]);;

let S2N_CHB_ED_ABSENT = prove
 (`!list base es s tab t ed.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     MEM t s2n_supported_extensions_gcc13_O2 /\
     tls_find_ext t es = NONE /\
     read (memory :> bytelist(
        s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t),
        val(s2n_elp_psize_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t)))) s = ed
     ==> ed = []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
                `tab:num`; `t:int16`] S2N_CHB_TABLE_ABSENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist(
        s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t),
        val(s2n_elp_psize_gcc13_O2 tab
              (s2n_extension_id_gcc13_O2 t)))) s = ed` THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist] THEN
  MESON_TAC[LENGTH_EQ_NIL]);;

let S2N_CHB_RECD_PRESENT = prove
 (`!list base es s tab t d j.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     val base + LENGTH(tls_list tls_extension es) < 2 EXP 64 /\
     j < LENGTH es /\ EL j es = (t:int16,d:byte list) /\
     MEM t s2n_supported_extensions_gcc13_O2
     ==> ~(s2n_elp_pdata_gcc13_O2 tab (s2n_extension_id_gcc13_O2 t) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
                `tab:num`; `t:int16`; `d:byte list`; `j:num`]
         S2N_CHB_TABLE_PRESENT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  MP_TAC(SPECL [`es:tls_exts`; `j:num`; `t:int16`; `d:byte list`]
    S2N_CHB_EXT_LENGTHS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ABBREV_TAC `k = LENGTH(tls_list tls_extension
                        (SUB_LIST(0,j) (es:tls_exts))) + 4` THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `(val(base:int64) + k) MOD 2 EXP 64 = val base + k`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "k" THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PART 5. The decoders of the callbacks against the RFC views of the        *)
(* hello.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_GROUPS = prove
 (`!ch gs. tls_ch_groups ch = SOME gs
     ==> ?d. tls_ch_ext ch tls_ext_supported_groups = SOME d /\
             s2n_get_supported_groups_gcc13_O2 d = SOME(gs,[]) /\
             ~(gs = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ch_groups] THEN
  MP_TAC(ISPEC `tls_ch_ext ch tls_ext_supported_groups` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_opt_decode; option_DISTINCT] THEN
  REWRITE_TAC[TLS_DECODE_EQ_SOME] THEN DISCH_TAC THEN
  EXISTS_TAC `a:byte list` THEN
  MP_TAC(SPECL [`a:byte list`; `gs:int16 list`; `[]:byte list`]
    S2N_GET_SUPPORTED_GROUPS_GCC13_O2_RFC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:byte list`; `gs:int16 list`; `[]:byte list`]
    (REWRITE_RULE[tls_decodes] TLS_DECODES_GET_NAMED_GROUP_LIST)) THEN
  ASM_REWRITE_TAC[tls_named_group_list_wf; tls_bounded] THEN
  STRIP_TAC THEN
  DISCH_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TLS_LIST_CLAUSES; LENGTH]) THEN ASM_ARITH_TAC);;

let S2N_CHB_SIGALGS = prove
 (`!ch ss. tls_ch_sigalgs ch = SOME ss
     ==> ?d. tls_ch_ext ch tls_ext_signature_algorithms = SOME d /\
             tls_get_signature_scheme_list d = SOME(ss,[]) /\
             s2n_get_sig_scheme_list_gcc13_O2 d =
               (if LENGTH ss <= 128 then SOME(SOME ss,[]) else NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ch_sigalgs] THEN
  MP_TAC(ISPEC `tls_ch_ext ch tls_ext_signature_algorithms`
         (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_opt_decode; option_DISTINCT] THEN
  REWRITE_TAC[TLS_DECODE_EQ_SOME] THEN DISCH_TAC THEN
  EXISTS_TAC `a:byte list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_GET_SIG_SCHEME_LIST_GCC13_O2_RFC THEN ASM_REWRITE_TAC[]);;

let S2N_CHB_VERSIONS = prove
 (`!ch vs. tls_ch_versions ch = SOME vs
     ==> ?d. tls_ch_ext ch tls_ext_supported_versions = SOME d /\
             s2n_get_supported_versions_gcc13_O2 d = SOME(vs,[]) /\
             ~(vs = []) /\ LENGTH vs <= 127`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ch_versions] THEN
  MP_TAC(ISPEC `tls_ch_ext ch tls_ext_supported_versions`
         (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_opt_decode; option_DISTINCT] THEN
  REWRITE_TAC[TLS_DECODE_EQ_SOME] THEN DISCH_TAC THEN
  EXISTS_TAC `a:byte list` THEN
  MP_TAC(SPECL [`a:byte list`; `vs:int16 list`; `[]:byte list`]
    (REWRITE_RULE[tls_decodes] TLS_DECODES_GET_SUPPORTED_VERSIONS_CLIENT)) THEN
  ASM_REWRITE_TAC[tls_supported_versions_client_wf;
                  tls_supported_versions_client; APPEND_NIL] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:byte list`; `vs:int16 list`; `[]:byte list`]
    (REWRITE_RULE[tls_decodes]
      (MATCH_MP (SPECL [`1`; `0`; `254`] TLS_DECODES_GET_U16_LIST)
                (ARITH_RULE `254 < 256 EXP 1`)))) THEN
  ASM_REWRITE_TAC[s2n_get_supported_versions_gcc13_O2; APPEND_NIL] THEN
  UNDISCH_TAC `tls_bounded 2 254 (tls_list tls_u16 vs)` THEN
  REWRITE_TAC[tls_bounded; S2N_CHB_LENGTH_LIST_U16] THEN
  STRIP_TAC THEN DISCH_THEN(fun th -> MP_TAC(snd(EQ_IMP_RULE th))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_CHB_KS_ENTRY_EQ = prove
 (`tls_get_key_share_entry_lenient = s2n_get_key_share_gcc13_O2`,
  REWRITE_TAC[FUN_EQ_THM; s2n_get_key_share_gcc13_O2;
              tls_get_key_share_entry_lenient]);;

let S2N_CHB_KS_DEC_EQ = prove
 (`tls_get_key_share_client_lenient = s2n_get_key_shares_gcc13_O2`,
  REWRITE_TAC[tls_get_key_share_client_lenient; s2n_get_key_shares_gcc13_O2;
              S2N_CHB_KS_ENTRY_EQ]);;

let S2N_CHB_SHARES = prove
 (`!ch ks. tls_ch_shares ch = SOME ks
     ==> (tls_ch_ext ch tls_ext_key_share = NONE /\ ks = []) \/
         (?d. tls_ch_ext ch tls_ext_key_share = SOME d /\
              s2n_get_key_shares_gcc13_O2 d = SOME(ks,[]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ch_shares] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[option_INJ] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `tls_ch_ext ch tls_ext_key_share` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
  ASM_REWRITE_TAC[option_DISTINCT; tls_opt_decode; TLS_DECODE_EQ_SOME;
                  S2N_CHB_KS_DEC_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 6. The other direction: when the library's decode of the data of     *)
(* an extension succeeds (with a list that is not empty, for the lists       *)
(* whose RFC form has a floor), the RFC-side view of the hello is that       *)
(* list.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_GROUPS_OF = prove
 (`!ch d gs. tls_ch_ext ch tls_ext_supported_groups = SOME d /\
             s2n_get_supported_groups_gcc13_O2 d = SOME(gs,[]) /\
             ~(gs = [])
     ==> tls_ch_groups ch = SOME gs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ch_groups] THEN
  ASM_REWRITE_TAC[tls_opt_decode; TLS_DECODE_EQ_SOME] THEN
  SUBGOAL_THEN `1 <= LENGTH(gs:int16 list)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
    ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_get_supported_groups_gcc13_O2 d = SOME(gs,[])` THEN
  REWRITE_TAC[s2n_get_supported_groups_gcc13_O2;
    REWRITE_RULE[tls_decodes] (SPEC `0` (MATCH_MP TLS_DECODES_GET_U16_LIST
      (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)));
    REWRITE_RULE[tls_decodes] TLS_DECODES_GET_NAMED_GROUP_LIST] THEN
  REWRITE_TAC[tls_named_group_list_wf; tls_named_group_list; tls_bounded;
              S2N_CHB_LENGTH_LIST_U16] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_CHB_SIGALGS_OF = prove
 (`!ch d ss. tls_ch_ext ch tls_ext_signature_algorithms = SOME d /\
             s2n_get_sig_scheme_list_gcc13_O2 d = SOME(SOME ss,[]) /\
             ~(ss = [])
     ==> tls_ch_sigalgs ch = SOME ss`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ch_sigalgs] THEN
  ASM_REWRITE_TAC[tls_opt_decode; TLS_DECODE_EQ_SOME] THEN
  SUBGOAL_THEN `1 <= LENGTH(ss:int16 list)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
    ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_get_sig_scheme_list_gcc13_O2 d = SOME(SOME ss,[])` THEN
  REWRITE_TAC[S2N_GET_SIG_SCHEME_LIST_GCC13_O2_STORED;
    REWRITE_RULE[tls_decodes] TLS_DECODES_GET_SIGNATURE_SCHEME_LIST] THEN
  REWRITE_TAC[tls_signature_scheme_list_wf; tls_bounded;
              S2N_CHB_LENGTH_LIST_U16] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_CHB_VERSIONS_OF = prove
 (`!ch d vs. tls_ch_ext ch tls_ext_supported_versions = SOME d /\
             s2n_get_supported_versions_gcc13_O2 d = SOME(vs,[]) /\
             ~(vs = [])
     ==> tls_ch_versions ch = SOME vs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ch_versions] THEN
  ASM_REWRITE_TAC[tls_opt_decode; TLS_DECODE_EQ_SOME] THEN
  SUBGOAL_THEN `1 <= LENGTH(vs:int16 list)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
    ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_get_supported_versions_gcc13_O2 d = SOME(vs,[])` THEN
  REWRITE_TAC[s2n_get_supported_versions_gcc13_O2;
    REWRITE_RULE[tls_decodes] (SPEC `0` (MATCH_MP TLS_DECODES_GET_U16_LIST
      (ARITH_RULE `254 < 256 EXP 1`)));
    tls_get_supported_versions_client;
    REWRITE_RULE[tls_decodes] (SPEC `2` (MATCH_MP TLS_DECODES_GET_U16_LIST
      (ARITH_RULE `254 < 256 EXP 1`)))] THEN
  REWRITE_TAC[tls_bounded; S2N_CHB_LENGTH_LIST_U16] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_CHB_SHARES_OF = prove
 (`!ch d ks. tls_ch_ext ch tls_ext_key_share = SOME d /\
             s2n_get_key_shares_gcc13_O2 d = SOME(ks,[])
     ==> tls_ch_shares ch = SOME ks`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ch_shares] THEN
  ASM_REWRITE_TAC[option_DISTINCT; tls_opt_decode; TLS_DECODE_EQ_SOME;
                  S2N_CHB_KS_DEC_EQ]);;

(* ------------------------------------------------------------------------- *)
(* PART 7. The extensions seen: the bitmap of the requests received          *)
(* (extension_requests_received, the 3 bytes at conn + 83) after             *)
(* s2n_extension_list_process. The bytes that a call of                      *)
(* s2n_extension_process writes (s2n_elp_put) leave the bytes outside the    *)
(* region unchanged and the same bytes in it are the bytes written (copies   *)
(* of the lemmas of s2n_extension_list_process_proof.ml), the bit that       *)
(* s2n_extension_send_mark sets, one step of the list and the whole list.    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_ELP_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_CHB_ELP_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CHB_ELP_PUT_PARTS = prove
 (`!x k l v.
     s2n_elp_put_gcc13_O2 x k l v MOD 2 EXP (8 * k) = x MOD 2 EXP (8 * k) /\
     s2n_elp_put_gcc13_O2 x k l v DIV 2 EXP (8 * (k + l)) =
     x DIV 2 EXP (8 * (k + l)) /\
     s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) k l =
     v MOD 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `x MOD A < A /\ v MOD B < B` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  ABBREV_TAC `q = x DIV (A * B)` THEN ABBREV_TAC `r = x MOD A` THEN
  ABBREV_TAC `w = v MOD B` THEN
  SUBGOAL_THEN `r + A * w + (A * B) * q = r + A * (w + B * q)`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT];
    SUBGOAL_THEN `r + A * (w + B * q) = (r + A * w) + (A * B) * q`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; MULT_EQ_0] THEN
    REWRITE_TAC[ARITH_RULE `a + b = b <=> a = 0`] THEN
    MATCH_MP_TAC DIV_LT THEN
    MATCH_MP_TAC(ARITH_RULE
     `r < A /\ A * (w + 1) <= A * B ==> r + A * w < A * B`) THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT; ADD_CLAUSES] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT]]);;

let S2N_CHB_ELP_BYTES_PUT = prove
 (`(!x k l v p m.
      p + m <= k
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
          s2n_elp_bytes_gcc13_O2 x p m) /\
   (!x k l v p m.
      k + l <= p
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
          s2n_elp_bytes_gcc13_O2 x p m) /\
   (!x k l v.
      s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) k l =
      v MOD 2 EXP (8 * l))`,
  REWRITE_TAC[S2N_CHB_ELP_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_CHB_ELP_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_CHB_ELP_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_CHB_ELP_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_CHB_ELP_PUT_PARTS]]);;

(* S2N_CHB_ODD_MOD: the bit b of a number modulo 2 EXP k, for b < k, is      *)
(* that of the number.                                                       *)
let S2N_CHB_ODD_MOD = prove
 (`!x b k. b < k
           ==> (ODD((x MOD 2 EXP k) DIV 2 EXP b) <=> ODD(x DIV 2 EXP b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP k = 2 EXP b * 2 EXP (k - b)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[GSYM DIV_MOD; EXP_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `y = x DIV 2 EXP b` THEN
  REWRITE_TAC[ODD_MOD] THEN
  MP_TAC(SPECL [`y:num`; `2`; `k - b`; `1`] MOD_MOD_EXP_MIN) THEN
  REWRITE_TAC[EXP_1; ARITH_EQ] THEN
  SUBGOAL_THEN `MIN (k - b) 1 = 1` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_1] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let S2N_CHB_ADD_POW_DIV = prove
 (`!bits i b. ~ODD(bits DIV 2 EXP i) /\ i < b
              ==> (bits + 2 EXP i) DIV 2 EXP b = bits DIV 2 EXP b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP b = 2 EXP i * (2 * 2 EXP (b - i - 1))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 EXP); GSYM EXP_ADD] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  SUBGOAL_THEN `(bits + 2 EXP i) DIV 2 EXP i = bits DIV 2 EXP i + 1`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`1`; `bits:num`; `2 EXP i`]
       (el 3 (CONJUNCTS DIV_MULT_ADD))) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ; MULT_CLAUSES]; ALL_TAC] THEN
  ABBREV_TAC `q = bits DIV 2 EXP i` THEN
  ABBREV_TAC `m = 2 EXP (b - i - 1)` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    rator(rand(concl th)) = `ODD:num->bool`)) THEN
  REWRITE_TAC[NOT_ODD; EVEN_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[DIV_DIV] THEN
  SUBGOAL_THEN `(2 * r + 1) DIV (2 * m) = ((2 * r + 1) DIV 2) DIV m /\
                (2 * r) DIV (2 * m) = ((2 * r) DIV 2) DIV m`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[DIV_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(2 * r + 1) DIV 2 = r /\ (2 * r) DIV 2 = r`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THENL
   [EXISTS_TAC `1` THEN ARITH_TAC; EXISTS_TAC `0` THEN ARITH_TAC]);;

(* S2N_CHB_MARK_PARITY: the bit b of the bitmap after                        *)
(* s2n_extension_send_mark of the bit i is set iff it was set or b = i.      *)
let S2N_CHB_MARK_PARITY = prove
 (`!bits i b. ODD(s2n_extension_send_mark_gcc13_O2 bits i DIV 2 EXP b) <=>
              ODD(bits DIV 2 EXP b) \/ b = i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_extension_send_mark_gcc13_O2] THEN
  ASM_CASES_TAC `ODD(bits DIV 2 EXP i)` THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `b:num = i` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `b:num < i` THENL
     [SUBGOAL_THEN `2 EXP i = 2 EXP b * 2 EXP (i - b)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(b:num = i)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[el 3 (CONJUNCTS DIV_MULT_ADD); EXP_EQ_0; ARITH_EQ] THEN
      REWRITE_TAC[ODD_ADD; ODD_EXP; ARITH_ODD] THEN
      SUBGOAL_THEN `~(i - b:num = 0)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ASM_CASES_TAC `b:num = i` THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`1`; `bits:num`; `2 EXP i`]
                     (el 3 (CONJUNCTS DIV_MULT_ADD))) THEN
        REWRITE_TAC[EXP_EQ_0; ARITH_EQ; MULT_CLAUSES] THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[ODD_ADD; ARITH_ODD] THEN
        FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPECL [`bits:num`; `i:num`; `b:num`] S2N_CHB_ADD_POW_DIV) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[]]]]);;

let S2N_CHB_WITH_TABLE_RCV = prove
 (`!ins c t. s2n_elp_bytes_gcc13_O2 (s2n_elp_with_table_gcc13_O2 ins c t)
              s2n_connection__extension_requests_received 3 =
             s2n_elp_bytes_gcc13_O2 c
              s2n_connection__extension_requests_received 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_with_table_gcc13_O2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(CONJUNCT1 S2N_CHB_ELP_BYTES_PUT) THEN ARITH_TAC);;

let S2N_CHB_RCV_TWO_PUTS = prove
 (`!w x y. s2n_elp_bytes_gcc13_O2
             (s2n_elp_put_gcc13_O2
               (s2n_elp_put_gcc13_O2 w
                 s2n_connection__extension_requests_received 3 x)
               s2n_connection__extension_responses_received 3 y)
             s2n_connection__extension_requests_received 3 =
           x MOD 2 EXP 24`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`s2n_elp_put_gcc13_O2 w 83 3 x`; `86`; `3`; `y:num`;
                `83`; `3`]
         (CONJUNCT1 S2N_CHB_ELP_BYTES_PUT)) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_CHB_ELP_BYTES_PUT)] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* S2N_CHB_STEP_RCV: one call of the list (s2n_elp_type_conn_gcc13_O2 and    *)
(* the table put): the bit b of the requests received is set after it iff    *)
(* it was set before or b is the id of the type, the entry was not           *)
(* processed, the extension was received, the version is at least the        *)
(* minimum and the type is a request.                                        *)
let S2N_CHB_STEP_RCV = prove
 (`!ins (iana:int16) (resp:byte) (minv:int16) wo wl cw' mw' proc recd c t b.
     (wo + wl <= 80 \/ 89 <= wo) /\ b < 24
     ==> (ODD(s2n_elp_bytes_gcc13_O2
               (s2n_elp_with_table_gcc13_O2 ins
                 (s2n_elp_type_conn_gcc13_O2 iana resp minv wo wl cw' mw'
                   proc recd c) t)
               s2n_connection__extension_requests_received 3 DIV 2 EXP b) <=>
          ODD(s2n_elp_bytes_gcc13_O2 c
               s2n_connection__extension_requests_received 3 DIV 2 EXP b) \/
          (b = s2n_extension_id_gcc13_O2 iana /\ ~proc /\ recd /\
           ~(val(s2n_elp_av_gcc13_O2 c) < val minv) /\ ~bit 0 resp))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "REG") ASSUME_TAC) THEN
  REWRITE_TAC[S2N_CHB_WITH_TABLE_RCV; s2n_elp_type_conn_gcc13_O2] THEN
  ASM_CASES_TAC `proc:bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `recd:bool` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `val(s2n_elp_av_gcc13_O2 c) < val(minv:int16)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[S2N_CHB_RCV_TWO_PUTS] THEN
    MP_TAC(SPECL [`(if bit 0 (resp:byte)
                    then s2n_elp_bytes_gcc13_O2 c
                          s2n_connection__extension_requests_received 3
                    else s2n_extension_send_mark_gcc13_O2
                          (s2n_elp_bytes_gcc13_O2 c
                            s2n_connection__extension_requests_received 3)
                          (s2n_extension_id_gcc13_O2 iana))`; `b:num`; `24`]
           S2N_CHB_ODD_MOD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `bit 0 (resp:byte)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[S2N_CHB_MARK_PARITY] THEN CONV_TAC TAUT;
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl mw')
                    s2n_connection__extension_requests_received 3 =
                  s2n_elp_bytes_gcc13_O2 c
                    s2n_connection__extension_requests_received 3`
    SUBST1_TAC THENL
     [USE_THEN "REG" DISJ_CASES_TAC THENL
       [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_CHB_ELP_BYTES_PUT)) THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC(CONJUNCT1 S2N_CHB_ELP_BYTES_PUT) THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[]]);;

(* S2N_CHB_CONN_RCV: the same for the connection after the first n calls     *)
(* (s2n_elp_conn_gcc13_O2): the bit b is set iff it was set at the start     *)
(* or one of the calls sets it.                                              *)
let S2N_CHB_CONN_RCV = prove
 (`!ins iana resp minv wo wl cw' mw' cc pt n b.
     (!i. i < n ==> wo i + wl i <= 80 \/ 89 <= wo i) /\ b < 24
     ==> (ODD(s2n_elp_bytes_gcc13_O2
                (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc
                  pt n)
                s2n_connection__extension_requests_received 3 DIV 2 EXP b) <=>
          ODD(s2n_elp_bytes_gcc13_O2 cc
                s2n_connection__extension_requests_received 3 DIV 2 EXP b) \/
          ?j. j < n /\ b = s2n_extension_id_gcc13_O2 (iana j) /\
              ~bit 0 (s2n_elp_pproc_gcc13_O2
                        (s2n_elp_table_gcc13_O2 iana pt j) b) /\
              ~(s2n_elp_pdata_gcc13_O2
                  (s2n_elp_table_gcc13_O2 iana pt j) b = word 0) /\
              ~(val(s2n_elp_av_gcc13_O2
                      (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw'
                        cc pt j)) < val(minv j)) /\
              ~bit 0 (resp j))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `b:num` THEN
    REWRITE_TAC[s2n_elp_conn_gcc13_O2; LT] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  X_GEN_TAC `b:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "REG") (LABEL_TAC "B24")) THEN
  SUBGOAL_THEN `!i. i < n ==> wo i + wl i <= 80 \/ 89 <= wo i`
   (LABEL_TAC "REGN") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "REG" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "IH" (MP_TAC o SPEC `b:num`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "REGN" ACCEPT_TAC; USE_THEN "B24" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "IHB") THEN
  REWRITE_TAC[s2n_elp_conn_gcc13_O2; s2n_elp_call_conn_gcc13_O2] THEN
  MP_TAC(SPECL [`ins:bool`; `(iana:num->int16) n`; `(resp:num->byte) n`;
    `(minv:num->int16) n`; `(wo:num->num) n`; `(wl:num->num) n`;
    `(cw':num->num) n`; `(mw':num->num) n`;
    `bit 0 (s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt n)
             (s2n_extension_id_gcc13_O2 ((iana:num->int16) n)))`;
    `~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt n)
        (s2n_extension_id_gcc13_O2 ((iana:num->int16) n)) = word 0)`;
    `s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt n`;
    `s2n_elp_table_gcc13_O2 iana pt (SUC n)`; `b:num`]
    S2N_CHB_STEP_RCV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "REG" (fun reg ->
        ACCEPT_TAC(MP (SPEC `n:num` reg) (ARITH_RULE `n < SUC n`)));
      USE_THEN "B24" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "IHB" (fun ihb -> REWRITE_TAC[ihb]) THEN
  REWRITE_TAC[LT] THEN
  EQ_TAC THENL
   [DISCH_THEN(DISJ_CASES_THEN2
      (DISJ_CASES_THEN2
        (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
        (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))
      STRIP_ASSUME_TAC) THENL
     [DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(DISJ_CASES_THEN2
      (fun th -> DISJ1_TAC THEN DISJ1_TAC THEN ACCEPT_TAC th)
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> try
        lhs(concl th) = `j:num` with Failure _ -> false)) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> try
        lhs(concl th) = `b:num` with Failure _ -> false)) THEN
      DISJ2_TAC THEN ASM_REWRITE_TAC[];
      DISJ1_TAC THEN DISJ2_TAC THEN EXISTS_TAC `j:num` THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_CHB_MARK_BYTES = prove
 (`!t e p m. (p + m <= 32 * e + 28 \/ 32 * e + 29 <= p)
             ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e) p m =
                 s2n_elp_bytes_gcc13_O2 t p m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_mark_gcc13_O2] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 S2N_CHB_ELP_BYTES_PUT) THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_CHB_ELP_BYTES_PUT)) THEN
    ASM_ARITH_TAC]);;

let S2N_CHB_TABLE_PDATA = prove
 (`!iana pt j e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt j) e =
     s2n_elp_pdata_gcc13_O2 pt e`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[s2n_elp_table_gcc13_O2] THEN
  FIRST_X_ASSUM(fun ih -> REWRITE_TAC[GSYM(SPEC `e:num` ih)]) THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_CHB_MARK_BYTES THEN
  DISJ_CASES_TAC(ARITH_RULE
   `e <= s2n_extension_id_gcc13_O2 ((iana:num->int16) j) \/
    s2n_extension_id_gcc13_O2 (iana j) < e`) THENL
   [DISJ1_TAC THEN ASM_ARITH_TAC; DISJ2_TAC THEN ASM_ARITH_TAC]);;

let S2N_CHB_TABLE_PPROC = prove
 (`!iana pt j e.
     (!i. i < j ==> ~(s2n_extension_id_gcc13_O2 (iana i) = e))
     ==> s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt j) e =
         s2n_elp_pproc_gcc13_O2 pt e`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_elp_table_gcc13_O2]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "HYP") THEN
  REWRITE_TAC[s2n_elp_table_gcc13_O2] THEN
  USE_THEN "IH" (MP_TAC o SPEC `e:num`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "HYP" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun ih -> REWRITE_TAC[GSYM ih]) THEN
  REWRITE_TAC[s2n_elp_pproc_gcc13_O2] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_CHB_MARK_BYTES THEN
  USE_THEN "HYP" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `s2n_extension_id_gcc13_O2 ((iana:num->int16) j) < e` THENL
   [DISJ2_TAC THEN ASM_ARITH_TAC; DISJ1_TAC THEN ASM_ARITH_TAC]);;

(* S2N_CHB_REQUESTS_BIT: a received request of the call j, not processed     *)
(* before (the ids of the earlier calls differ), at a version at least its   *)
(* minimum, has its bit set after the n calls.                               *)
let S2N_CHB_REQUESTS_BIT = prove
 (`!ins iana resp minv wo wl cw' mw' cc pt n j.
     j < n /\ (!i. i < n ==> wo i + wl i <= 80 \/ 89 <= wo i) /\
     s2n_extension_id_gcc13_O2 (iana j) < 24 /\
     (!i. i < j ==> ~(s2n_extension_id_gcc13_O2 (iana i) =
                      s2n_extension_id_gcc13_O2 (iana j))) /\
     ~bit 0 (resp j) /\
     ~bit 0 (s2n_elp_pproc_gcc13_O2 pt
              (s2n_extension_id_gcc13_O2 (iana j))) /\
     ~(s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 (iana j)) =
       word 0) /\
     ~(val(s2n_elp_av_gcc13_O2
             (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt
               j)) < val(minv j))
     ==> ODD(s2n_elp_bytes_gcc13_O2
               (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc
                 pt n)
               s2n_connection__extension_requests_received 3 DIV
             2 EXP s2n_extension_id_gcc13_O2 (iana j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["JN";"REG";"ID24";"DIST";"RESP";"PROC";"RECD";"VER"]
         (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`ins:bool`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `wo:num->num`; `wl:num->num`; `cw':num->num`;
    `mw':num->num`; `cc:num`; `pt:num`; `n:num`;
    `s2n_extension_id_gcc13_O2 ((iana:num->int16) j)`] S2N_CHB_CONN_RCV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "REG" ACCEPT_TAC; USE_THEN "ID24" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISJ2_TAC THEN EXISTS_TAC `j:num` THEN
  REWRITE_TAC[S2N_CHB_TABLE_PDATA] THEN
  MP_TAC(SPECL [`iana:num->int16`; `pt:num`; `j:num`;
    `s2n_extension_id_gcc13_O2 ((iana:num->int16) j)`]
        S2N_CHB_TABLE_PPROC) THEN
  ANTS_TAC THENL [USE_THEN "DIST" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* S2N_CHB_REQUESTS_ONLY: a bit that is set after the n calls was set at     *)
(* the start or the extension of its id was received.                        *)
let S2N_CHB_REQUESTS_ONLY = prove
 (`!ins iana resp minv wo wl cw' mw' cc pt n b.
     (!i. i < n ==> wo i + wl i <= 80 \/ 89 <= wo i) /\ b < 24 /\
     ODD(s2n_elp_bytes_gcc13_O2
           (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt n)
           s2n_connection__extension_requests_received 3 DIV 2 EXP b)
     ==> ODD(s2n_elp_bytes_gcc13_O2 cc
               s2n_connection__extension_requests_received 3 DIV 2 EXP b) \/
         (~(s2n_elp_pdata_gcc13_O2 pt b = word 0) /\
          ?j. j < n /\ b = s2n_extension_id_gcc13_O2 (iana j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["REG";"B24";"ODD"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`ins:bool`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `wo:num->num`; `wl:num->num`; `cw':num->num`;
    `mw':num->num`; `cc:num`; `pt:num`; `n:num`; `b:num`]
    S2N_CHB_CONN_RCV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "REG" ACCEPT_TAC; USE_THEN "B24" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "ODD" (fun odd -> DISCH_THEN(fun iff ->
    MP_TAC(EQ_MP iff odd))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      free_in `s2n_elp_pdata_gcc13_O2` (concl th))) THEN
    REWRITE_TAC[S2N_CHB_TABLE_PDATA];
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]]);;

(* S2N_CHB_BITMAP_PRESENT: for the table of a parsed hello: an extension     *)
(* of the hello that is one of the calls, a request and at a version at      *)
(* least its minimum, has its bit set in the requests received after         *)
(* s2n_extension_list_process (the end of the list: ccp).                    *)
let S2N_CHB_BITMAP_PRESENT = prove
 (`!list base (es:tls_exts) s tab t d ins iana resp minv wo wl cw' mw' cc n j.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     val base + LENGTH(tls_list tls_extension es) < 2 EXP 64 /\
     tls_find_ext t es = SOME d /\
     MEM (t:int16) s2n_supported_extensions_gcc13_O2 /\
     j < n /\ (iana:num->int16) j = t /\
     (!i. i < n ==> wo i + wl i <= 80 \/ 89 <= wo i) /\
     (!i. i < j ==> ~(s2n_extension_id_gcc13_O2 (iana i) =
                      s2n_extension_id_gcc13_O2 t)) /\
     ~bit 0 ((resp:num->byte) j) /\
     ~(val(s2n_elp_av_gcc13_O2
             (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc tab
               j)) < val((minv:num->int16) j))
     ==> ODD(s2n_elp_bytes_gcc13_O2
               (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc
                 tab n)
               s2n_connection__extension_requests_received 3 DIV
             2 EXP s2n_extension_id_gcc13_O2 t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["PARSED";"TAB";"BASE";"FIND";"SUP";"JN";"IANA";"REG";"DIST";"RESP";
          "VER"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`; `d:byte list`]
         S2N_CHB_FIND_EXT_SOME) THEN
  USE_THEN "FIND" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
    `tab:num`; `t:int16`; `d:byte list`; `k:num`] S2N_CHB_TABLE_PRESENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST[FIRST_ASSUM ACCEPT_TAC; USE_THEN "PARSED" ACCEPT_TAC;
          USE_THEN "TAB" ACCEPT_TAC; USE_THEN "SUP" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "PRES" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
    `tab:num`; `t:int16`; `d:byte list`; `k:num`] S2N_CHB_RECD_PRESENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST[FIRST_ASSUM ACCEPT_TAC; USE_THEN "PARSED" ACCEPT_TAC;
          USE_THEN "TAB" ACCEPT_TAC; USE_THEN "SUP" ACCEPT_TAC;
          USE_THEN "BASE" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "RECD") THEN
  MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN
  USE_THEN "SUP" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "ID21" o CONJUNCT1) THEN
  MP_TAC(SPECL [`ins:bool`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `wo:num->num`; `wl:num->num`; `cw':num->num`;
    `mw':num->num`; `cc:num`; `tab:num`; `n:num`; `j:num`]
    S2N_CHB_REQUESTS_BIT) THEN
  USE_THEN "IANA" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "JN" ACCEPT_TAC; USE_THEN "REG" ACCEPT_TAC;
      USE_THEN "ID21" MP_TAC THEN ARITH_TAC;
      USE_THEN "DIST" ACCEPT_TAC; USE_THEN "RESP" ACCEPT_TAC;
      USE_THEN "PRES" (fun th -> REWRITE_TAC[th; BIT_WORD_0]);
      USE_THEN "RECD" ACCEPT_TAC; USE_THEN "VER" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* S2N_CHB_BITMAP_ONLY: a bit of the requests received that is set after     *)
(* the process was set before it or the hello has the extension.             *)
let S2N_CHB_BITMAP_ONLY = prove
 (`!list base (es:tls_exts) s tab t ins iana resp minv wo wl cw' mw' cc n.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = tab /\
     MEM (t:int16) s2n_supported_extensions_gcc13_O2 /\
     (!i. i < n ==> wo i + wl i <= 80 \/ 89 <= wo i) /\
     ODD(s2n_elp_bytes_gcc13_O2
           (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc tab n)
           s2n_connection__extension_requests_received 3 DIV
         2 EXP s2n_extension_id_gcc13_O2 t)
     ==> ODD(s2n_elp_bytes_gcc13_O2 cc
               s2n_connection__extension_requests_received 3 DIV
             2 EXP s2n_extension_id_gcc13_O2 t) \/
         ~(tls_find_ext t es = NONE)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["PARSED";"TAB";"SUP";"REG";"ODD"] (CONJUNCTS th))) THEN
  MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN
  USE_THEN "SUP" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "ID21" o CONJUNCT1) THEN
  MP_TAC(SPECL [`ins:bool`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `wo:num->num`; `wl:num->num`; `cw':num->num`;
    `mw':num->num`; `cc:num`; `tab:num`; `n:num`;
    `s2n_extension_id_gcc13_O2 (t:int16)`] S2N_CHB_REQUESTS_ONLY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "REG" ACCEPT_TAC;
      USE_THEN "ID21" MP_TAC THEN ARITH_TAC;
      USE_THEN "ODD" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
    (CONJUNCTS_THEN2 (LABEL_TAC "PD") (K ALL_TAC))) THEN
  DISJ2_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
    `tab:num`; `t:int16`] S2N_CHB_TABLE_ABSENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST[FIRST_ASSUM ACCEPT_TAC; USE_THEN "PARSED" ACCEPT_TAC;
          USE_THEN "TAB" ACCEPT_TAC; USE_THEN "SUP" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  USE_THEN "PD" (fun pd ->
      DISCH_THEN(fun th -> MP_TAC(MP (NOT_ELIM pd) th))) THEN
  REWRITE_TAC[]);;
