(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The functions of TLS 1.3 built on a hash function: HMAC (RFC 2104),       *)
(* HKDF-Extract and HKDF-Expand (RFC 5869, 2), and HKDF-Expand-Label,        *)
(* Derive-Secret (RFC 8446, 7.1) and Transcript-Hash (RFC 8446, 4.4.1). The  *)
(* hash function is a parameter H, any function from byte lists to byte      *)
(* lists, with its block size B in bytes (for HMAC) and the length HL of its *)
(* outputs in bytes (HashLen in RFC 5869, Hash.length in RFC 8446) where the *)
(* RFCs use it. Nothing is assumed about H in the definitions; the lemmas    *)
(* about the lengths of the results assume that all the outputs of H have    *)
(* HL bytes. Byte strings are byte lists, as in common/tls13.ml, whose       *)
(* encoders give the HkdfLabel structure, and the names start with tls_ as   *)
(* there. Known-answer tests of the HkdfLabel are in                         *)
(* common/tls13_hkdf_kats.ml.                                                *)
(* ========================================================================= *)

needs "common/tls13.ml";;

(* ------------------------------------------------------------------------- *)
(* The bytes of a string, for the labels of RFC 8446, which are ASCII        *)
(* strings. A HOL Light string is a list of characters, and the character    *)
(* ASCII b7 b6 b5 b4 b3 b2 b1 b0 is the one whose code has the bits b7 to    *)
(* b0, the most significant first.                                           *)
(* ------------------------------------------------------------------------- *)

let tls_ascii_char = define
 `tls_ascii_char (ASCII b7 b6 b5 b4 b3 b2 b1 b0):byte =
    word(bitval b0 + 2 * bitval b1 + 4 * bitval b2 + 8 * bitval b3 +
         16 * bitval b4 + 32 * bitval b5 + 64 * bitval b6 +
         128 * bitval b7)`;;

let tls_ascii = new_definition
 `tls_ascii (s:string) = MAP tls_ascii_char s`;;

let LENGTH_TLS_ASCII = prove
 (`!s. LENGTH(tls_ascii s) = LENGTH s`,
  REWRITE_TAC[tls_ascii; LENGTH_MAP]);;

(* ------------------------------------------------------------------------- *)
(* HMAC (RFC 2104, 2 and 3) of a text with a key k:                          *)
(*                                                                           *)
(*   H(K XOR opad, H(K XOR ipad, text))                                      *)
(*                                                                           *)
(* where a comma is concatenation, K is k, or H(k) if k is longer than B     *)
(* bytes, followed by zero bytes up to B bytes (tls_hmac_key), and K XOR     *)
(* ipad and K XOR opad are K with each byte XORed with 0x36 and with 0x5c.   *)
(* ------------------------------------------------------------------------- *)

let tls_hmac_key = new_definition
 `tls_hmac_key (H:byte list->byte list) B (k:byte list) =
    if LENGTH k <= B then APPEND k (REPLICATE (B - LENGTH k) (word 0))
    else APPEND (H k) (REPLICATE (B - LENGTH(H k)) (word 0))`;;

let tls_hmac = new_definition
 `tls_hmac (H:byte list->byte list) B (k:byte list) (text:byte list) =
    H(APPEND (MAP (word_xor (word 0x5c)) (tls_hmac_key H B k))
             (H(APPEND (MAP (word_xor (word 0x36)) (tls_hmac_key H B k))
                       text)))`;;

(* ------------------------------------------------------------------------- *)
(* HKDF (RFC 5869, 2). HKDF-Extract(salt, IKM) is HMAC-Hash(salt, IKM),      *)
(* where a salt that is not provided is HashLen zero bytes (which as a key   *)
(* of HMAC is the same as an empty salt if HashLen <= B, TLS_HMAC_ZEROS).    *)
(* HKDF-Expand(PRK, info, L) is the first L bytes of T(1) | ... | T(N),      *)
(* where | is concatenation, N = ceil(L / HashLen), T(0) is empty and T(i)   *)
(* is HMAC-Hash(PRK, T(i-1) | info | i) with i in one byte (tls_hkdf_t, and  *)
(* tls_hkdf_ts for T(1) | ... | T(n)). The output length L must be at most   *)
(* 255 * HashLen (tls_hkdf_expand_wf), so that i fits in its byte. (The RFC  *)
(* also asks for a PRK of at least HashLen bytes, which the definition does  *)
(* not need.)                                                                *)
(* ------------------------------------------------------------------------- *)

let tls_hkdf_extract = new_definition
 `tls_hkdf_extract (H:byte list->byte list) B (salt:byte list)
                   (ikm:byte list) =
    tls_hmac H B salt ikm`;;

let tls_hkdf_t = new_recursive_definition num_RECURSION
 `tls_hkdf_t (H:byte list->byte list) B (prk:byte list) (info:byte list) 0 =
    [] /\
  tls_hkdf_t H B prk info (SUC i) =
    tls_hmac H B prk
     (APPEND (tls_hkdf_t H B prk info i) (APPEND info [word(SUC i)]))`;;

let tls_hkdf_ts = new_recursive_definition num_RECURSION
 `tls_hkdf_ts (H:byte list->byte list) B (prk:byte list) (info:byte list) 0 =
    [] /\
  tls_hkdf_ts H B prk info (SUC n) =
    APPEND (tls_hkdf_ts H B prk info n) (tls_hkdf_t H B prk info (SUC n))`;;

let tls_hkdf_expand = new_definition
 `tls_hkdf_expand (H:byte list->byte list) B HL (prk:byte list)
                  (info:byte list) L =
    SUB_LIST(0,L) (tls_hkdf_ts H B prk info ((L + HL - 1) DIV HL))`;;

let tls_hkdf_expand_wf = new_definition
 `tls_hkdf_expand_wf HL L <=> L <= 255 * HL`;;

(* ------------------------------------------------------------------------- *)
(* Transcript-Hash (RFC 8446, 4.4.1) of a list of handshake messages, each   *)
(* with its header (the type and the length): the hash of their              *)
(* concatenation, except that when the server responds to the first          *)
(* ClientHello with a HelloRetryRequest, that is, when the second message is *)
(* the encoding of a well-formed ServerHello whose random is that of a       *)
(* HelloRetryRequest, the first message is replaced by the handshake message *)
(* of type message_hash whose body is the hash of the first message          *)
(* (tls_message_hash, written message_hash || 00 00 Hash.length ||           *)
(* Hash(ClientHello1) in the RFC; see TLS_MESSAGE_HASH_BYTES below).         *)
(* ------------------------------------------------------------------------- *)

let tls_server_hello_random = define
 `tls_server_hello_random (ServerHello v r s c m e) = r`;;

let tls_hello_retry_request = new_definition
 `tls_hello_retry_request (m:byte list) <=>
    ?sh. tls_server_hello_random sh = tls_hello_retry_request_random /\
         tls_server_hello_wf sh /\
         tls_handshake_wf (tls_msg_server_hello,tls_server_hello sh) /\
         m = tls_handshake (tls_msg_server_hello,tls_server_hello sh)`;;

let tls_message_hash = new_definition
 `tls_message_hash (H:byte list->byte list) (m:byte list) =
    tls_handshake (tls_msg_message_hash,H m)`;;

let tls_transcript = new_definition
 `tls_transcript (H:byte list->byte list) (ms:(byte list)list) =
    if 2 <= LENGTH ms /\ tls_hello_retry_request (EL 1 ms)
    then APPEND (tls_message_hash H (HD ms)) (ITLIST APPEND (TL ms) [])
    else ITLIST APPEND ms []`;;

let tls_transcript_hash = new_definition
 `tls_transcript_hash (H:byte list->byte list) (ms:(byte list)list) =
    H(tls_transcript H ms)`;;

(* ------------------------------------------------------------------------- *)
(* HKDF-Expand-Label(Secret, Label, Context, Length) (RFC 8446, 7.1) is      *)
(* HKDF-Expand(Secret, HkdfLabel, Length), where the HkdfLabel               *)
(* (tls_hkdf_label) is the structure of the Length in two bytes, the label   *)
(* "tls13 " + Label as a vector of 7 to 255 bytes, and the Context as a      *)
(* vector of at most 255 bytes, each vector with its length in one byte.     *)
(* Derive-Secret(Secret, Label, Messages) is HKDF-Expand-Label(Secret,       *)
(* Label, Transcript-Hash(Messages), Hash.length). The conditions for the    *)
(* syntax of the HkdfLabel and for HKDF-Expand are tls_hkdf_label_wf and     *)
(* tls_hkdf_expand_label_wf. The labels of the RFC are tls_ascii "derived",  *)
(* tls_ascii "c hs traffic" and so on, and an empty Context ("") is [].      *)
(* ------------------------------------------------------------------------- *)

let tls_hkdf_label = new_definition
 `tls_hkdf_label (label:byte list) (context:byte list) len =
    ITLIST APPEND
     [tls_uint 2 len; tls_vector 1 (APPEND (tls_ascii "tls13 ") label);
      tls_vector 1 context] []`;;

let tls_hkdf_label_wf = new_definition
 `tls_hkdf_label_wf (label:byte list) (context:byte list) len <=>
    len < 2 EXP 16 /\
    tls_bounded 7 255 (APPEND (tls_ascii "tls13 ") label) /\
    tls_bounded 0 255 context`;;

let tls_hkdf_expand_label = new_definition
 `tls_hkdf_expand_label (H:byte list->byte list) B HL (secret:byte list)
                        (label:byte list) (context:byte list) len =
    tls_hkdf_expand H B HL secret (tls_hkdf_label label context len) len`;;

let tls_hkdf_expand_label_wf = new_definition
 `tls_hkdf_expand_label_wf HL (label:byte list) (context:byte list) len <=>
    tls_hkdf_label_wf label context len /\ tls_hkdf_expand_wf HL len`;;

let tls_derive_secret = new_definition
 `tls_derive_secret (H:byte list->byte list) B HL (secret:byte list)
                    (label:byte list) (ms:(byte list)list) =
    tls_hkdf_expand_label H B HL secret label (tls_transcript_hash H ms) HL`;;

(* ------------------------------------------------------------------------- *)
(* The lengths of the results, for a hash function whose outputs all have HL *)
(* bytes (and the length of the key K of HMAC, B bytes if HL <= B).          *)
(* ------------------------------------------------------------------------- *)

let LENGTH_TLS_HMAC_KEY = prove
 (`!H HL B. (!m. LENGTH(H m) = HL) /\ HL <= B
            ==> !k. LENGTH(tls_hmac_key H B k) = B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_hmac_key] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN
  ASM_ARITH_TAC);;

let LENGTH_TLS_HMAC = prove
 (`!H HL. (!m. LENGTH(H m) = HL)
          ==> !B k text. LENGTH(tls_hmac H B k text) = HL`,
  SIMP_TAC[tls_hmac]);;

let LENGTH_TLS_HKDF_EXTRACT = prove
 (`!H HL. (!m. LENGTH(H m) = HL)
          ==> !B salt ikm. LENGTH(tls_hkdf_extract H B salt ikm) = HL`,
  SIMP_TAC[tls_hkdf_extract; tls_hmac]);;

let LENGTH_TLS_HKDF_TS = prove
 (`!H HL. (!m. LENGTH(H m) = HL)
          ==> !B prk info n. LENGTH(tls_hkdf_ts H B prk info n) = n * HL`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num`; `prk:byte list`; `info:byte list`] THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[tls_hkdf_ts; tls_hkdf_t; tls_hmac; LENGTH; LENGTH_APPEND;
                  MULT_CLAUSES]);;

let LENGTH_TLS_HKDF_EXPAND = prove
 (`!H HL. (!m. LENGTH(H m) = HL)
          ==> !B prk info L.
                L <= 255 * HL
                ==> LENGTH(tls_hkdf_expand H B HL prk info L) = L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP LENGTH_TLS_HKDF_TS) THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_hkdf_expand; LENGTH_SUB_LIST; SUB_0] THEN
  REWRITE_TAC[ARITH_RULE `MIN a b = a <=> a <= b`] THEN
  ASM_CASES_TAC `HL = 0` THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`L + HL - 1`; `HL:num`] DIVISION) THEN ASM_ARITH_TAC);;

let LENGTH_TLS_HKDF_EXPAND_LABEL = prove
 (`!H HL. (!m. LENGTH(H m) = HL)
          ==> !B secret label context len.
                len <= 255 * HL
                ==> LENGTH(tls_hkdf_expand_label H B HL secret label
                                                 context len) = len`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP LENGTH_TLS_HKDF_EXPAND) THEN
  ASM_SIMP_TAC[tls_hkdf_expand_label]);;

let LENGTH_TLS_TRANSCRIPT_HASH = prove
 (`!H HL. (!m. LENGTH(H m) = HL)
          ==> !ms. LENGTH(tls_transcript_hash H ms) = HL`,
  SIMP_TAC[tls_transcript_hash]);;

let LENGTH_TLS_DERIVE_SECRET = prove
 (`!H HL. (!m. LENGTH(H m) = HL)
          ==> !B secret label ms.
                LENGTH(tls_derive_secret H B HL secret label ms) = HL`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP LENGTH_TLS_HKDF_EXPAND_LABEL) THEN
  ASM_SIMP_TAC[tls_derive_secret; ARITH_RULE `HL <= 255 * HL`]);;

(* ------------------------------------------------------------------------- *)
(* A key of zero bytes of HMAC, such as a salt of HashLen zero bytes for     *)
(* HKDF-Extract, is the same as an empty key if it has at most B bytes.      *)
(* ------------------------------------------------------------------------- *)

let TLS_HMAC_ZEROS = prove
 (`!H B n text.
        n <= B
        ==> tls_hmac H B (REPLICATE n (word 0)) text = tls_hmac H B [] text`,
  let lemma = prove
   (`!m n x:A. APPEND (REPLICATE m x) (REPLICATE n x) = REPLICATE (m + n) x`,
    INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; APPEND; ADD_CLAUSES]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tls_hmac_key H B (REPLICATE n (word 0)) = tls_hmac_key H B []`
   (fun th -> REWRITE_TAC[tls_hmac; th]) THEN
  ASM_REWRITE_TAC[tls_hmac_key; LENGTH_REPLICATE; LENGTH; LE_0; APPEND;
                  lemma; SUB_0] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The HkdfLabel as an explicit list of bytes: the Length in two bytes, the  *)
(* length of the label, the bytes of "tls13 ", the Label, the length of the  *)
(* Context and the Context (with the lengths modulo 2 EXP 16 or 256, which   *)
(* is exact when tls_hkdf_label_wf holds), and its length.                   *)
(* ------------------------------------------------------------------------- *)

let TLS_HKDF_LABEL_BYTES = prove
 (`!label context len.
        tls_hkdf_label label context len =
        APPEND [word(len DIV 256); word len; word(LENGTH label + 6);
                word 0x74; word 0x6c; word 0x73; word 0x31; word 0x33;
                word 0x20]
               (APPEND label (CONS (word(LENGTH context)) context))`,
  let lemma = prove
   (`!n. word(n MOD 256):byte = word n`,
    GEN_TAC THEN ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
    REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MOD_MOD_REFL]) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_hkdf_label; tls_vector; tls_uint; ITLIST; APPEND_NIL] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              GSYM APPEND_ASSOC; APPEND; lemma; LENGTH_APPEND;
              LENGTH_TLS_ASCII; LENGTH] THEN
  REWRITE_TAC[tls_ascii; MAP; tls_ascii_char; BITVAL_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[APPEND; ADD_SYM]);;

let LENGTH_TLS_HKDF_LABEL = prove
 (`!label context len.
        LENGTH(tls_hkdf_label label context len) =
        LENGTH label + LENGTH context + 10`,
  REWRITE_TAC[TLS_HKDF_LABEL_BYTES; LENGTH_APPEND; LENGTH] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The synthetic message_hash message for a hash of fewer than 256 bytes, as *)
(* written in RFC 8446, 4.4.1, and the HelloRetryRequests as the messages    *)
(* that decode as handshake messages of type server_hello whose bodies       *)
(* decode as ServerHellos with the random of a HelloRetryRequest.            *)
(* ------------------------------------------------------------------------- *)

let TLS_MESSAGE_HASH_BYTES = prove
 (`!H m. LENGTH(H m) < 256
         ==> tls_message_hash H m =
             CONS (word 254) (CONS (word 0)
              (CONS (word 0) (CONS (word(LENGTH(H m))) (H m))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_message_hash; tls_handshake; tls_msg_message_hash] THEN
  REWRITE_TAC[tls_vector; tls_uint; num_CONV `3`; num_CONV `2`;
              num_CONV `1`; bytelist_of_num; REVERSE; APPEND; CONS_11] THEN
  ASM_SIMP_TAC[DIV_LT; MOD_LT; ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;

let TLS_HELLO_RETRY_REQUEST_DECODE = prove
 (`!m. tls_hello_retry_request m <=>
       ?body sh.
         tls_decode tls_get_handshake m = SOME(tls_msg_server_hello,body) /\
         tls_decode tls_get_server_hello body = SOME sh /\
         tls_server_hello_random sh = tls_hello_retry_request_random`,
  REWRITE_TAC[tls_hello_retry_request; TLS_DECODE_SERVER_HELLO;
              MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Conversions: TLS_ASCII_CONV evaluates tls_ascii "..." to an explicit list *)
(* of bytes, and TLS_HKDF_LABEL_CONV evaluates tls_hkdf_label label context  *)
(* len for a numeral len and a label and context that are explicit lists of  *)
(* bytes or tls_ascii "...", to an explicit list of bytes word k with        *)
(* numerals k < 256.                                                         *)
(* ------------------------------------------------------------------------- *)

let TLS_ASCII_CONV =
  let nth,cth = CONJ_PAIR(prove
   (`tls_ascii [] = [] /\
     !c s. tls_ascii (CONS c s) = CONS (tls_ascii_char c) (tls_ascii s)`,
    REWRITE_TAC[tls_ascii; MAP])) in
  let char_conv =
    GEN_REWRITE_CONV I [tls_ascii_char] THENC
    RAND_CONV(REWRITE_CONV[BITVAL_CLAUSES] THENC NUM_REDUCE_CONV) in
  let rec conv tm =
    (GEN_REWRITE_CONV I [nth] ORELSEC
     (GEN_REWRITE_CONV I [cth] THENC LAND_CONV char_conv THENC
      RAND_CONV conv)) tm in
  fun tm ->
    match tm with
      Comb(Const("tls_ascii",_),s) when can dest_list s -> conv tm
    | _ -> failwith "TLS_ASCII_CONV";;

let TLS_HKDF_LABEL_CONV =
  let app0,app1 = CONJ_PAIR APPEND in
  let rec append_conv tm =
    (GEN_REWRITE_CONV I [app0] ORELSEC
     (GEN_REWRITE_CONV I [app1] THENC RAND_CONV append_conv)) tm in
  let arg_conv = TRY_CONV TLS_ASCII_CONV in
  let eval_conv =
    GEN_REWRITE_CONV I [TLS_HKDF_LABEL_BYTES] THENC
    ONCE_DEPTH_CONV LENGTH_CONV THENC NUM_REDUCE_CONV THENC
    RAND_CONV append_conv THENC append_conv THENC WORD_REDUCE_CONV in
  fun tm ->
    match tm with
      Comb(Comb(Comb(Const("tls_hkdf_label",_),_),_),n) when is_numeral n ->
        let th = (RATOR_CONV(RATOR_CONV(RAND_CONV arg_conv)) THENC
                  RATOR_CONV(RAND_CONV arg_conv)) tm in
        let _,args = strip_comb(rand(concl th)) in
        if forall (can dest_list) (butlast args)
        then CONV_RULE(RAND_CONV eval_conv) th
        else failwith "TLS_HKDF_LABEL_CONV"
    | _ -> failwith "TLS_HKDF_LABEL_CONV";;
