(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* SHA-256 (FIPS 180-4) on byte lists, as the hash function H of the HMAC,   *)
(* HKDF and key schedule definitions of common/tls13_hkdf.ml (with block     *)
(* size B = 64 and output length HL = 32), together with conversions that    *)
(* evaluate it, and those definitions with H = tls_sha256, on explicit data. *)
(* The definition follows the standard's text (the padding of 5.1.1, the     *)
(* parsing of 5.2.1, the message schedule, the functions and the compression *)
(* of 6.2.2 and 4.1.2); the words are 32-bit words (int32) and the byte      *)
(* order is big-endian, as in the standard. Nothing in the proofs depends on *)
(* this file: it is used to check the definitions of the TLS 1.3 key         *)
(* schedule against the known answers of RFC 8448, which have to be          *)
(* computed (common/tls13_sha256_kats.ml). TLS_SHA256_CONV evaluates        *)
(* tls_sha256 of an explicit list of bytes, and TLS_HKDF_SHA256_CONV also    *)
(* the functions of common/tls13_hkdf.ml with H = tls_sha256, B = 64 and     *)
(* HL = 32, in about a second for each block of 64 bytes hashed (the         *)
(* compression of a block repeated in another hash is not computed again);   *)
(* they are Compute.CBV_CONV of the compsets tls_sha256_cs and               *)
(* tls_hkdf_sha256_cs, to which further rules can be added.                  *)
(* ========================================================================= *)

needs "common/tls13_hkdf.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants K_0, ..., K_63 (4.2.2) and the initial hash value H(0)      *)
(* (5.3.3), and the six functions of 4.1.2: Ch and Maj, the "big" Sigma and  *)
(* the "small" sigma, where ROTR is word_ror and SHR is word_ushr.           *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("sha256_state",
  `:int32#int32#int32#int32#int32#int32#int32#int32`);;

let tls_sha256_k = new_definition
 `tls_sha256_k = [word 0x428a2f98; word 0x71374491; word 0xb5c0fbcf;
      word 0xe9b5dba5; word 0x3956c25b; word 0x59f111f1; word 0x923f82a4;
      word 0xab1c5ed5; word 0xd807aa98; word 0x12835b01; word 0x243185be;
      word 0x550c7dc3; word 0x72be5d74; word 0x80deb1fe; word 0x9bdc06a7;
      word 0xc19bf174; word 0xe49b69c1; word 0xefbe4786; word 0x0fc19dc6;
      word 0x240ca1cc; word 0x2de92c6f; word 0x4a7484aa; word 0x5cb0a9dc;
      word 0x76f988da; word 0x983e5152; word 0xa831c66d; word 0xb00327c8;
      word 0xbf597fc7; word 0xc6e00bf3; word 0xd5a79147; word 0x06ca6351;
      word 0x14292967; word 0x27b70a85; word 0x2e1b2138; word 0x4d2c6dfc;
      word 0x53380d13; word 0x650a7354; word 0x766a0abb; word 0x81c2c92e;
      word 0x92722c85; word 0xa2bfe8a1; word 0xa81a664b; word 0xc24b8b70;
      word 0xc76c51a3; word 0xd192e819; word 0xd6990624; word 0xf40e3585;
      word 0x106aa070; word 0x19a4c116; word 0x1e376c08; word 0x2748774c;
      word 0x34b0bcb5; word 0x391c0cb3; word 0x4ed8aa4a; word 0x5b9cca4f;
      word 0x682e6ff3; word 0x748f82ee; word 0x78a5636f; word 0x84c87814;
      word 0x8cc70208; word 0x90befffa; word 0xa4506ceb; word 0xbef9a3f7;
      word 0xc67178f2]:int32 list`;;

let tls_sha256_h0 = new_definition
 `tls_sha256_h0 =
    (word 0x6a09e667, word 0xbb67ae85, word 0x3c6ef372, word 0xa54ff53a,
     word 0x510e527f, word 0x9b05688c, word 0x1f83d9ab, word 0x5be0cd19)
    :sha256_state`;;

let tls_sha256_ch = new_definition
 `tls_sha256_ch (x:int32) y z =
    word_xor (word_and x y) (word_and (word_not x) z)`;;

let tls_sha256_maj = new_definition
 `tls_sha256_maj (x:int32) y z =
    word_xor (word_xor (word_and x y) (word_and x z)) (word_and y z)`;;

let tls_sha256_bsig0 = new_definition
 `tls_sha256_bsig0 (x:int32) =
    word_xor (word_xor (word_ror x 2) (word_ror x 13)) (word_ror x 22)`;;

let tls_sha256_bsig1 = new_definition
 `tls_sha256_bsig1 (x:int32) =
    word_xor (word_xor (word_ror x 6) (word_ror x 11)) (word_ror x 25)`;;

let tls_sha256_ssig0 = new_definition
 `tls_sha256_ssig0 (x:int32) =
    word_xor (word_xor (word_ror x 7) (word_ror x 18)) (word_ushr x 3)`;;

let tls_sha256_ssig1 = new_definition
 `tls_sha256_ssig1 (x:int32) =
    word_xor (word_xor (word_ror x 17) (word_ror x 19)) (word_ushr x 10)`;;

(* ------------------------------------------------------------------------- *)
(* The message schedule (6.2.2, step 1): from the 16 words M_0, ..., M_15 of *)
(* a block, W_t = M_t for t < 16 and W_t = sigma1(W_{t-2}) + W_{t-7} +       *)
(* sigma0(W_{t-15}) + W_{t-16} for 16 <= t < 64. The list ws of the words    *)
(* W_0, ..., W_{t-1} so far is kept with the newest word first, so that      *)
(* W_{t-2}, W_{t-7}, W_{t-15} and W_{t-16} are its elements 1, 6, 14 and 15; *)
(* tls_sha256_ext n ws adds n more words, and tls_sha256_w gives the 64      *)
(* words of a block, oldest first.                                           *)
(* ------------------------------------------------------------------------- *)

let tls_sha256_ext = define
 `tls_sha256_ext 0 (ws:int32 list) = ws /\
  tls_sha256_ext (SUC n) ws =
    tls_sha256_ext n
     (CONS (word_add (word_add (tls_sha256_ssig1 (EL 1 ws)) (EL 6 ws))
                     (word_add (tls_sha256_ssig0 (EL 14 ws))
                               (EL 15 ws))) ws)`;;

let tls_sha256_w = new_definition
 `tls_sha256_w (blk:int32 list) =
    REVERSE (tls_sha256_ext 48 (REVERSE blk))`;;

(* ------------------------------------------------------------------------- *)
(* The compression function (6.2.2, steps 2 to 4): the working variables     *)
(* a, ..., h start as the hash value, 64 rounds with the constants K_t and   *)
(* the words W_t update them (tls_sha256_round, T1 and T2 as in the          *)
(* standard), and the new hash value is their sum with the old one.          *)
(* ------------------------------------------------------------------------- *)

let tls_sha256_round = define
 `tls_sha256_round (k:int32,w:int32) (a:int32,b:int32,c:int32,d:int32,
                                       e:int32,f:int32,g:int32,h:int32) =
    let t1 = word_add (word_add (word_add h (tls_sha256_bsig1 e))
                                (word_add (tls_sha256_ch e f g) k)) w in
    let t2 = word_add (tls_sha256_bsig0 a) (tls_sha256_maj a b c) in
    (word_add t1 t2, a, b, c, word_add d t1, e, f, g)`;;

let tls_sha256_rounds = define
 `tls_sha256_rounds [] [] (st:sha256_state) = st /\
  tls_sha256_rounds (CONS k ks) (CONS w ws) st =
    tls_sha256_rounds ks ws (tls_sha256_round (k,w) st)`;;

let tls_sha256_add = define
 `tls_sha256_add (a:int32,b:int32,c:int32,d:int32,e:int32,f:int32,g:int32,
                  h:int32) (a',b',c',d',e',f',g',h') =
    (word_add a a', word_add b b', word_add c c', word_add d d',
     word_add e e', word_add f f', word_add g g', word_add h h')`;;

let tls_sha256_compress = new_definition
 `tls_sha256_compress (hs:sha256_state) (blk:int32 list) =
    tls_sha256_add hs
     (tls_sha256_rounds tls_sha256_k (tls_sha256_w blk) hs)`;;

(* ------------------------------------------------------------------------- *)
(* The hash of a message (5.1.1, 5.2.1 and 6.2.2): the padded message is the *)
(* message, a byte 0x80, the number of zero bytes that make the length a     *)
(* multiple of 64 once the length of the message in bits in 8 bytes is added *)
(* after them, and that length; it is parsed in words (4 bytes each, big-    *)
(* endian), and each block of 16 words compresses the hash value in turn,    *)
(* starting from H(0); the digest is the 8 words of the last hash value in   *)
(* big-endian order. (tls_sha256_run n hs ws runs n blocks of ws.)           *)
(* ------------------------------------------------------------------------- *)

let tls_sha256_pad = new_definition
 `tls_sha256_pad (m:byte list) =
    APPEND m (CONS (word 0x80)
      (APPEND (REPLICATE ((119 - (LENGTH m MOD 64)) MOD 64) (word 0))
              (tls_uint 8 (8 * LENGTH m))))`;;

let tls_sha256_words = define
 `tls_sha256_words [] = []:int32 list /\
  tls_sha256_words (CONS (a:byte) (CONS b (CONS c (CONS d r)))) =
    CONS (word (16777216 * val a + 65536 * val b + 256 * val c + val d))
         (tls_sha256_words r)`;;

let tls_sha256_run = define
 `tls_sha256_run 0 (hs:sha256_state) (ws:int32 list) = hs /\
  tls_sha256_run (SUC n) hs ws =
    tls_sha256_run n (tls_sha256_compress hs (SUB_LIST(0,16) ws))
                     (SUB_LIST(16,LENGTH ws - 16) ws)`;;

let tls_sha256_digest = define
 `tls_sha256_digest (a:int32,b:int32,c:int32,d:int32,e:int32,f:int32,g:int32,
                     h:int32) =
    ITLIST APPEND
     [tls_uint 4 (val a); tls_uint 4 (val b); tls_uint 4 (val c);
      tls_uint 4 (val d); tls_uint 4 (val e); tls_uint 4 (val f);
      tls_uint 4 (val g); tls_uint 4 (val h)] []`;;

let tls_sha256_hash_padded = new_definition
 `tls_sha256_hash_padded (p:byte list) =
    tls_sha256_digest
      (tls_sha256_run (LENGTH p DIV 64) tls_sha256_h0 (tls_sha256_words p))`;;

let tls_sha256 = new_definition
 `tls_sha256 (m:byte list) = tls_sha256_hash_padded (tls_sha256_pad m)`;;

(* ------------------------------------------------------------------------- *)
(* Every digest has 32 bytes, so that the lengths lemmas of                  *)
(* common/tls13_hkdf.ml apply with H = tls_sha256, HL = 32 (and B = 64).     *)
(* ------------------------------------------------------------------------- *)

let LENGTH_TLS_SHA256 = prove
 (`!m. LENGTH(tls_sha256 m) = 32`,
  REWRITE_TAC[tls_sha256; tls_sha256_hash_padded] THEN
  GEN_TAC THEN
  SPEC_TAC(`tls_sha256_run (LENGTH (tls_sha256_pad m) DIV 64) tls_sha256_h0
              (tls_sha256_words (tls_sha256_pad m))`,`st:sha256_state`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; tls_sha256_digest; ITLIST; LENGTH_APPEND;
              LENGTH_TLS_UINT; LENGTH; APPEND_NIL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ========================================================================= *)
(* EVALUATION. The definitions above are evaluated by the call-by-value      *)
(* evaluator of HOL Light (Compute, see compute.ml), with conversions for    *)
(* the operations that its rewriting does not do by itself; every step is a  *)
(* HOL Light inference. The conversions below are for 32-bit words, since    *)
(* the library's conversions are slow on them (about 2.3 ms for a bitwise    *)
(* operation and 3.7 ms for a rotation, of which a block of SHA-256 has      *)
(* about 1000 and 600), and for the functions defined by recursion on        *)
(* numerals (which Compute does not match against the numerals' binary       *)
(* representation).                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Bitwise XOR and AND of 32-bit words, four binary digits at a time. The    *)
(* two numeral functions below are defined by the digit recursion of HOL     *)
(* Light's WORD_XOR_CONV and WORD_AND_CONV (the proofs are adapted from      *)
(* Library/words.ml): on the numerals, f m n = BIT0 (f m' n') for m = BIT0   *)
(* m' and n = BIT0 n', and so on, and f _0 n and f m _0 are n and m (XOR)    *)
(* or _0 (AND). For the 16 x 16 combinations of the four lowest digits, the  *)
(* step lemmas are composed once into a table; a conversion then takes eight *)
(* steps, each an instance of a table entry, for 32 bits (about 0.1 ms).     *)
(* ------------------------------------------------------------------------- *)

let tls_and_pth = prove
   (`?f. ((!n. f _0 n = _0) /\ (!m. f m _0 = _0)) /\
         ((!m n. f (BIT0 m) (BIT0 n) = BIT0(f m n)) /\
          (!m n. f (BIT0 m) (BIT1 n) = BIT0(f m n)) /\
          (!m n. f (BIT1 m) (BIT0 n) = BIT0(f m n)) /\
          (!m n. f (BIT1 m) (BIT1 n) = BIT1(f m n))) /\
         (!m n. word_and (word(NUMERAL m):N word) (word(NUMERAL n)) =
                word(NUMERAL(f m n)))`,
    MP_TAC(prove_general_recursive_function_exists
     `?f. !m n. f m n =
                if m = 0 then 0 else if n = 0 then 0
                else (if m MOD 2 = 1 /\ n MOD 2 = 1 then 1 else 0) +
                     2 * f (m DIV 2) (n DIV 2)`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:num->num->num` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(!n. f 0 n = 0) /\ (!m. f m 0 = 0) /\
      (!m n. f (2 * m) (2 * n) = 2 * f m n) /\
      (!m n. f (2 * m + 1) (2 * n) = 2 * f m n) /\
      (!m n. f (2 * m) (2 * n + 1) = 2 * f m n) /\
      (!m n. f (2 * m + 1) (2 * n + 1) = 2 * f m n + 1)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      REWRITE_TAC[ARITH_RULE `(2 * n) DIV 2 = n /\ (2 * n + 1) DIV 2 = n`;
                  ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD;
                 MOD_MULT; ADD_EQ_0; MULT_EQ_0] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `1 + 2 * n = 2 * n + 1`] THEN
      REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
      REWRITE_TAC[ARITH_RULE `0 = 2 * n <=> n = 0`] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      ASM_REWRITE_TAC[COND_ID];
      FIRST_X_ASSUM(K ALL_TAC) THEN STRIP_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[NUMERAL]; ALL_TAC] THEN CONJ_TAC THENL
     [REWRITE_TAC[BIT0; BIT1] THEN ASM_REWRITE_TAC[GSYM MULT_2; ADD1];
      REWRITE_TAC[NUMERAL]] THEN
    REWRITE_TAC[WORD_EQ_BITS; BIT_WORD_AND; BIT_WORD] THEN
    SIMP_TAC[TAUT `(p /\ q <=> p /\ r) <=> (p ==> (q <=> r))`] THEN
    MATCH_MP_TAC BINARY_INDUCT THEN ASM_REWRITE_TAC[DIV_0; ODD] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC BINARY_INDUCT THEN ASM_REWRITE_TAC[DIV_0; ODD] THEN
    X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN CONJ_TAC THEN
    INDUCT_TAC THEN REWRITE_TAC[EXP; DIV_1; ODD_MULT; ARITH; ODD_ADD] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM DIV_DIV] THEN
    REWRITE_TAC[ARITH_RULE `(2 * n) DIV 2 = n /\ (2 * n + 1) DIV 2 = n`;
                MOD_MULT; ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let tls_xor_pth = prove
   (`?f. ((!n. f _0 n = n) /\ (!m. f m _0 = m)) /\
         ((!m n. f (BIT0 m) (BIT0 n) = BIT0(f m n)) /\
          (!m n. f (BIT0 m) (BIT1 n) = BIT1(f m n)) /\
          (!m n. f (BIT1 m) (BIT0 n) = BIT1(f m n)) /\
          (!m n. f (BIT1 m) (BIT1 n) = BIT0(f m n))) /\
         (!m n. word_xor (word(NUMERAL m):N word) (word(NUMERAL n)) =
                word(NUMERAL(f m n)))`,
    MP_TAC(prove_general_recursive_function_exists
     `?f. !m n. f m n =
                if m = 0 then n else if n = 0 then m
                else (if m MOD 2 = 1 <=> n MOD 2 = 1 then 0 else 1) +
                     2 * f (m DIV 2) (n DIV 2)`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:num->num->num` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(!n. f 0 n = n) /\ (!m. f m 0 = m) /\
      (!m n. f (2 * m) (2 * n) = 2 * f m n) /\
      (!m n. f (2 * m + 1) (2 * n) = 2 * f m n + 1) /\
      (!m n. f (2 * m) (2 * n + 1) = 2 * f m n + 1) /\
      (!m n. f (2 * m + 1) (2 * n + 1) = 2 * f m n)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      REWRITE_TAC[ARITH_RULE `(2 * n) DIV 2 = n /\ (2 * n + 1) DIV 2 = n`;
                  ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD;
                 MOD_MULT; ADD_EQ_0; MULT_EQ_0] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `1 + 2 * n = 2 * n + 1`] THEN
      REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(AP_THM_TAC THEN AP_TERM_TAC) THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      ASM_REWRITE_TAC[COND_ID] THEN MESON_TAC[];
      FIRST_X_ASSUM(K ALL_TAC) THEN STRIP_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[NUMERAL]; ALL_TAC] THEN CONJ_TAC THENL
     [REWRITE_TAC[BIT0; BIT1] THEN ASM_REWRITE_TAC[GSYM MULT_2; ADD1];
      REWRITE_TAC[NUMERAL]] THEN
    REWRITE_TAC[WORD_EQ_BITS; BIT_WORD_XOR; BIT_WORD] THEN
    SIMP_TAC[TAUT `(p /\ q <=> p /\ r) <=> (p ==> (q <=> r))`] THEN
    MATCH_MP_TAC BINARY_INDUCT THEN ASM_REWRITE_TAC[DIV_0; ODD] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC BINARY_INDUCT THEN ASM_REWRITE_TAC[DIV_0; ODD] THEN
    X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN CONJ_TAC THEN
    INDUCT_TAC THEN REWRITE_TAC[EXP; DIV_1; ODD_MULT; ARITH; ODD_ADD] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM DIV_DIV] THEN
    REWRITE_TAC[ARITH_RULE `(2 * n) DIV 2 = n /\ (2 * n + 1) DIV 2 = n`;
                MOD_MULT; ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* The numeral functions, specialized to 32 bits (a new constant needs its   *)
(* type variables in its type), as the base cases, the four digit steps and  *)
(* the link to the word operation.                                           *)

let tls_bitop_setup cname pth =
  let cth = new_specification [cname] (INST_TYPE [`:32`,`:N`] pth) in
  match CONJUNCTS cth with
    [bl; br; s00; s01; s10; s11; tr] -> (bl,br,[s00;s01;s10;s11],tr)
  | _ -> failwith "tls_bitop_setup";;

let tls_xor_setup = tls_bitop_setup "tls_num_xor" tls_xor_pth;;
let tls_and_setup = tls_bitop_setup "tls_num_and" tls_and_pth;;

let tls_int32_ty = `:int32`;;
let tls_is_w32 tm = (try type_of tm = tls_int32_ty with Failure _ -> false);;
let tls_two32 = num_of_string "4294967296";;
let tls_num32 = num_of_string "32";;
let tls_qth = prove(`BIT0 _0 = _0`,REWRITE_TAC[ARITH_ZERO]);;

(* tls_bitop_conv name setup is a conversion for the word operation "name"   *)
(* on 32-bit words that are numerals (below 2 EXP 32): the result is a       *)
(* numeral too, with no leading zero digit.                                  *)

let tls_bitop_conv =
  let mv = `m:num` and nv = `n:num` in
  let zero = `_0` and bit0 = `BIT0` in
  fun opname (bl,br,steps,tr) ->
    let bl' = SPEC_ALL bl and br' = SPEC_ALL br and tr' = SPEC_ALL tr in
    (* the digit steps, indexed by 2 * the digit of m + the digit of n *)
    let stp = Array.of_list (map SPEC_ALL steps) in
    let dig b = if b then 1 else 0 in
    (* the lemma for the four lowest digits ads of m and bds of n *)
    let rec nib ads bds =
      match ads,bds with
        [a],[b] ->
          let th = stp.(2 * dig a + dig b) in (th,[rator(rand(concl th))])
      | a::ar,b::br_ ->
          let (thr,cr) = nib ar br_ in
          let lh = lhs(concl thr) in
          let st = INST [rand(rator lh),mv; rand lh,nv] stp.(2*dig a+dig b) in
          let c = rator(rand(concl st)) in
          (TRANS st (AP_TERM c thr),c::cr)
      | _ -> failwith "tls_bitop_conv: nib" in
    let digs k = map (fun i -> (k / (1 lsl i)) land 1 = 1) [0;1;2;3] in
    let tab = Array.init 256
      (fun k -> nib (digs (k land 15)) (digs (k lsr 4))) in
    (* the digit c applied to th, dropping a leading zero digit *)
    let wrap c th =
      let th' = AP_TERM c th in
      if c = bit0 && rand(rand(concl th')) = zero then TRANS th' tls_qth
      else th' in
    let peel t =
      match t with
        Comb(Const("BIT0",_),t') -> Some(false,t')
      | Comb(Const("BIT1",_),t') -> Some(true,t')
      | _ -> None in
    let peel4 t =
      match peel t with
        Some(a0,t1) ->
          (match peel t1 with
             Some(a1,t2) ->
               (match peel t2 with
                  Some(a2,t3) ->
                    (match peel t3 with
                       Some(a3,t4) ->
                         Some(dig a0 + 2 * dig a1 + 4 * dig a2 + 8 * dig a3,t4)
                     | None -> None)
                | None -> None)
           | None -> None)
      | None -> None in
    let rec fconv m n =
      match m,n with
        Const("_0",_),_ -> INST [n,nv] bl'
      | _,Const("_0",_) -> INST [m,mv] br'
      | _ ->
        (match peel4 m,peel4 n with
           Some(a,m'),Some(b,n') ->
             let (tl,cs) = tab.(a + 16 * b) in
             TRANS (INST [m',mv; n',nv] tl) (itlist wrap cs (fconv m' n'))
         | _ ->
           (match peel m,peel n with
              Some(a,m'),Some(b,n') ->
                let st = INST [m',mv; n',nv] stp.(2 * dig a + dig b) in
                TRANS st (wrap (rator(rand(concl st))) (fconv m' n'))
            | _ -> failwith "tls_bitop_conv")) in
    fun tm ->
      match tm with
        Comb(Comb(Const(nm,_),Comb(Const("word",_),mt)),
             Comb(Const("word",_),nt))
          when nm = opname && tls_is_w32 tm && is_numeral mt &&
               is_numeral nt && dest_numeral mt </ tls_two32 &&
               dest_numeral nt </ tls_two32 ->
          let mi = rand mt and ni = rand nt in
          let th_tr = INST [mi,mv; ni,nv] tr' in
          let w = rand(concl th_tr) in
          TRANS th_tr (AP_TERM (rator w) (AP_TERM (rator(rand w))
                                           (fconv mi ni)))
      | _ -> failwith "tls_bitop_conv";;

let TLS_WORD32_XOR_CONV = tls_bitop_conv "word_xor" tls_xor_setup;;
let TLS_WORD32_AND_CONV = tls_bitop_conv "word_and" tls_and_setup;;

(* ------------------------------------------------------------------------- *)
(* Rotations and logical shifts of 32-bit words by a numeral k, from the     *)
(* lemmas below with the quotient d and the remainder r of the word m by     *)
(* 2 EXP k (found by computation, and checked by the lemma's hypotheses      *)
(* m = d * p + r and r < p, with p = 2 EXP k and q = 2 EXP (32 - k)).        *)
(* ------------------------------------------------------------------------- *)

let TLS_ROR32_VAL = prove
 (`!m k. m < 4294967296 /\ k <= 32
         ==> word_ror (word m:int32) k =
             word (2 EXP (32 - k) * m MOD 2 EXP k + m DIV 2 EXP k)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[VAL_WORD_ROR; DIMINDEX_32; VAL_WORD; MOD_LT;
               ARITH_RULE `2 EXP 32 = 4294967296`]);;

let TLS_USHR32_VAL = prove
 (`!m k. m < 4294967296
         ==> word_ushr (word m:int32) k = word (m DIV 2 EXP k)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[VAL_WORD_USHR; DIMINDEX_32; VAL_WORD; MOD_LT;
               ARITH_RULE `2 EXP 32 = 4294967296`]);;

let TLS_ROR32_NUM = prove
 (`!m k j p q d r.
        m < 4294967296 /\ k + j = 32 /\ 2 EXP k = p /\ 2 EXP j = q /\
        m = d * p + r /\ r < p
        ==> word_ror (word m:int32) k = word (d + q * r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `k:num`] TLS_ROR32_VAL) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `32 - k = j` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m DIV p = d /\ m MOD p = r` MP_TAC THENL
   [MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TLS_USHR32_NUM = prove
 (`!m k p d r.
        m < 4294967296 /\ 2 EXP k = p /\ m = d * p + r /\ r < p
        ==> word_ushr (word m:int32) k = word d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `k:num`] TLS_USHR32_VAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[]);;

let tls_ror_lemma = SPEC_ALL TLS_ROR32_NUM;;
let tls_ushr_lemma = SPEC_ALL TLS_USHR32_NUM;;
let tls_pow2_thms =
  Array.init 33 (fun j -> NUM_EXP_CONV(mk_binop `(EXP):num->num->num` `2`
                                                (mk_small_numeral j)));;
let tls_m_v = `m:num` and tls_k_v = `k:num` and tls_j_v = `j:num`
and tls_p_v = `p:num` and tls_q_v = `q:num` and tls_d_v = `d:num`
and tls_r_v = `r:num`;;
let tls_lt_tm = `(<):num->num->bool` and tls_mul_tm = `( * ):num->num->num`
and tls_add_tm = `(+):num->num->num` and tls_two32_tm = `4294967296`;;

(* The common part: the data (p, d, r) of m and k, and the proofs of the     *)
(* hypotheses m < 2 EXP 32, 2 EXP k = p, m = d * p + r and r < p.            *)

let tls_div_facts mt kt =
  let k = Num.int_of_num (dest_numeral kt) in
  let p = power_num (num_of_string "2") (num_of_string (string_of_int k)) in
  let (d,r) = (quo_num (dest_numeral mt) p,mod_num (dest_numeral mt) p) in
  let (pt,dt,rt) = (mk_numeral p,mk_numeral d,mk_numeral r) in
  (k,pt,dt,rt,
   EQT_ELIM(NUM_LT_CONV(mk_binop tls_lt_tm mt tls_two32_tm)),
   tls_pow2_thms.(k),
   SYM((LAND_CONV NUM_MULT_CONV THENC NUM_ADD_CONV)
        (mk_binop tls_add_tm (mk_binop tls_mul_tm dt pt) rt)),
   EQT_ELIM(NUM_LT_CONV(mk_binop tls_lt_tm rt pt)));;

let TLS_WORD32_ROR_CONV tm =
  match tm with
    Comb(Comb(Const("word_ror",_),Comb(Const("word",_),mt)),kt)
      when tls_is_w32 tm && is_numeral mt && is_numeral kt &&
           dest_numeral mt </ tls_two32 &&
           dest_numeral kt <=/ tls_num32 ->
      let (k,pt,dt,rt,h1,h3,h5,h6) = tls_div_facts mt kt in
      let jt = mk_small_numeral (32 - k) in
      let qt = rand(concl tls_pow2_thms.(32 - k)) in
      let th0 = INST [mt,tls_m_v; kt,tls_k_v; jt,tls_j_v; pt,tls_p_v;
                      qt,tls_q_v; dt,tls_d_v; rt,tls_r_v] tls_ror_lemma in
      let h2 = NUM_ADD_CONV(mk_binop tls_add_tm kt jt) in
      CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_MULT_CONV THENC
                                    NUM_ADD_CONV)))
               (MP th0 (end_itlist CONJ [h1;h2;h3;tls_pow2_thms.(32 - k);
                                         h5;h6]))
  | _ -> failwith "TLS_WORD32_ROR_CONV";;

let TLS_WORD32_USHR_CONV tm =
  match tm with
    Comb(Comb(Const("word_ushr",_),Comb(Const("word",_),mt)),kt)
      when tls_is_w32 tm && is_numeral mt && is_numeral kt &&
           dest_numeral mt </ tls_two32 &&
           dest_numeral kt <=/ tls_num32 ->
      let (_,pt,dt,rt,h1,h3,h5,h6) = tls_div_facts mt kt in
      MP (INST [mt,tls_m_v; kt,tls_k_v; pt,tls_p_v; dt,tls_d_v; rt,tls_r_v]
               tls_ushr_lemma)
         (end_itlist CONJ [h1;h3;h5;h6])
  | _ -> failwith "TLS_WORD32_USHR_CONV";;

(* ------------------------------------------------------------------------- *)
(* Functions defined by recursion on a numeral. A rewrite rule with SUC n in *)
(* its left side does not match a numeral, and a conversion that gives the   *)
(* rule's instance makes Compute evaluate its whole result again, in         *)
(* particular a long list that the function's other arguments hold, at every *)
(* step. When the numeral is the first argument, the conversion for the      *)
(* function applied to just that argument (arity 1) rewrites the numeral to  *)
(* the form SUC m, which the rule then matches, and the arguments after it   *)
(* are not touched.                                                          *)
(* ------------------------------------------------------------------------- *)

let tls_suc_arg_conv tm =
  match tm with
    Comb(f,n) when is_numeral n && dest_numeral n >/ num_0 ->
      AP_TERM f (num_CONV n)
  | _ -> failwith "tls_suc_arg_conv";;

(* When the numeral is not the first argument (tls_hkdf_t and tls_hkdf_ts of *)
(* common/tls13_hkdf.ml, whose other arguments are short), tls_numrec_conv   *)
(* zero_clause suc_clause i is the conversion that gives the instance of     *)
(* the clauses of a function (the last-but-i argument being the numeral).    *)

let tls_numrec_conv zero_th suc_th pos_from_right =
  let (f0,_) = strip_comb(lhs(snd(strip_forall(concl zero_th)))) in
  let fname = fst(dest_const f0) in
  let rec rewrite_arg i th_arg tm =
    match tm with
      Comb(l,r) -> if i = 0 then AP_TERM l th_arg
                   else AP_THM (rewrite_arg (i-1) th_arg l) r
    | _ -> failwith "tls_numrec_conv" in
  let zero_conv = REWR_CONV zero_th and suc_conv = REWR_CONV suc_th in
  fun tm ->
    let (f,args) = strip_comb tm in
    let n = length args in
    match f with
      Const(nm,_) when nm = fname && n > pos_from_right ->
        let a = List.nth args (n - 1 - pos_from_right) in
        if not (is_numeral a) then failwith "tls_numrec_conv"
        else if dest_numeral a =/ num_0 then zero_conv tm
        else
          let th_eq = rewrite_arg pos_from_right (num_CONV a) tm in
          TRANS th_eq (suc_conv (rand(concl th_eq)))
    | _ -> failwith "tls_numrec_conv";;

(* ------------------------------------------------------------------------- *)
(* Linear conversions for the operations on long lists (Compute takes time   *)
(* quadratic in their length, with a high constant, by its rewriting): the   *)
(* concatenation of explicit lists, the sublist of an explicit list at       *)
(* numerals, and the words of a list of bytes (tls_sha256_words); the        *)
(* steps of each are the instances of the clauses of the definitions, which  *)
(* are composed from the end of the lists (the last one first).             *)
(* ------------------------------------------------------------------------- *)

let tls_append_conv =
  let (pn,pc) = (fun (a,b) -> (SPEC_ALL a,SPEC_ALL b)) (CONJ_PAIR APPEND) in
  let aty = `:A` and h_v = `h:A` and t_v = `t:A list` and l_v = `l:A list` in
  fun tm ->
    match tm with
      Comb(Comb(Const("APPEND",_),l1),l2) when is_list l1 ->
        let tyin = [hd(snd(dest_type(type_of l1))),aty] in
        let pn' = INST_TYPE tyin pn and pc' = INST_TYPE tyin pc
        and h_v' = inst tyin h_v and t_v' = inst tyin t_v
        and l_v' = inst tyin l_v in
        let rec elems l acc =
          if is_cons l then
            let (h,t) = dest_cons l in elems t ((h,t)::acc)
          else acc in
        itlist (fun (h,t) th ->
                  let st = INST [h,h_v'; t,t_v'; l2,l_v'] pc' in
                  TRANS st (AP_TERM (rator(rhs(concl st))) th))
               (rev (elems l1 []))
               (INST [l2,l_v'] pn')
    | _ -> failwith "tls_append_conv";;

let tls_sub_list_conv =
  let cl = CONJUNCTS(SPEC_ALL SUB_LIST_CLAUSES) in
  let conv_n0 = REWR_CONV (el 0 cl) and conv_nil = REWR_CONV (el 1 cl)
  and conv_skip = REWR_CONV (el 2 cl) and conv_take = REWR_CONV (el 3 cl) in
  let arg_m th = RATOR_CONV(RAND_CONV(RATOR_CONV(RAND_CONV(K th)))) in
  let arg_n th = RATOR_CONV(RAND_CONV(RAND_CONV(K th))) in
  let rec conv tm =
    match tm with
      Comb(Comb(Const("SUB_LIST",_),Comb(Comb(Const(",",_),mt),nt)),l)
        when is_numeral mt && is_numeral nt ->
        if dest_numeral nt =/ num_0 then conv_n0 tm
        else if is_cons l then
          if dest_numeral mt >/ num_0 then
            (arg_m (num_CONV mt) THENC conv_skip THENC conv) tm
          else
            (arg_n (num_CONV nt) THENC conv_take THENC RAND_CONV conv) tm
        else if (try fst(dest_const l) = "NIL" with Failure _ -> false)
        then conv_nil tm
        else failwith "tls_sub_list_conv"
    | _ -> failwith "tls_sub_list_conv" in
  conv;;

let tls_words_conv =
  let nth = CONJUNCT1 tls_sha256_words and cth = CONJUNCT2 tls_sha256_words in
  let a_v = `a:byte` and b_v = `b:byte` and c_v = `c:byte` and d_v = `d:byte`
  and r_v = `r:byte list` in
  let arith = (DEPTH_CONV WORD_VAL_CONV) THENC NUM_REDUCE_CONV in
  fun tm ->
    match tm with
      Comb(Const("tls_sha256_words",_),l) when is_list l ->
        let rec groups l acc =
          if is_cons l then
            let (a,t1) = dest_cons l in
            let (b,t2) = dest_cons t1 in
            let (c,t3) = dest_cons t2 in
            let (d,t4) = dest_cons t3 in
            groups t4 ((a,b,c,d,t4)::acc)
          else acc in
        itlist (fun (a,b,c,d,r) th ->
                  let st = INST [a,a_v; b,b_v; c,c_v; d,d_v; r,r_v] cth in
                  let st' =
                    CONV_RULE(RAND_CONV(LAND_CONV(RAND_CONV arith))) st in
                  TRANS st' (AP_TERM (rator(rhs(concl st'))) th))
               (rev (groups l [])) nth
    | _ -> failwith "tls_words_conv";;

(* ------------------------------------------------------------------------- *)
(* The evaluator for SHA-256: the compset (a table of rewrite rules and      *)
(* conversions for Compute) with the definitions of this file, those of the  *)
(* list functions, and the conversions of the numbers and the words. The     *)
(* compression function is a conversion with a cache of its results (the     *)
(* blocks of a message that are the same as those of another one, such as    *)
(* the key blocks of HMAC for the same key, are not computed twice).        *)
(* ------------------------------------------------------------------------- *)

let tls_compress_cache : (string,thm) Hashtbl.t = Hashtbl.create 1000;;

(* The key of a call of the compression function on explicit data: the       *)
(* numerals in it, in order.                                                 *)

let tls_compress_key tm =
  let rec nums t acc =
    match t with
      Comb(Const("NUMERAL",_),_) -> Num.string_of_num(dest_numeral t) :: acc
    | Comb(s,u) -> nums s (nums u acc)
    | _ -> acc in
  String.concat "," (nums tm []);;

let tls_is_explicit_data tm =
  let rec chk t =
    match t with
      Comb(s,u) -> chk s && chk u
    | Const(("tls_sha256_compress"|"word"|"NUMERAL"|"BIT0"|"BIT1"|"_0"|
             ","|"CONS"|"NIL"),_) -> true
    | _ -> false in
  chk tm;;

let tls_is_word_tuple8 t =
  let isw t = (match t with
                 Comb(Const("word",_),x) -> is_numeral x
               | _ -> false) in
  let rec chk t n =
    if n = 1 then isw t
    else match t with
           Comb(Comb(Const(",",_),w),r) -> isw w && chk r (n-1)
         | _ -> false in
  chk t 8;;

let tls_compress_conv inner tm =
  match tm with
    Comb(Comb(Const("tls_sha256_compress",_),_),_)
      when tls_is_explicit_data tm ->
      let key = tls_compress_key tm in
      (try Hashtbl.find tls_compress_cache key
       with Not_found ->
         let th = (REWR_CONV tls_sha256_compress THENC inner) tm in
         if tls_is_word_tuple8 (rand(concl th))
         then Hashtbl.add tls_compress_cache key th;
         th)
  | _ -> failwith "tls_compress_conv";;

(* The conversions for the words: the fast ones above for int32 (the         *)
(* library's WORD_RED_CONV for the others, such as the bytes of HMAC's key   *)
(* padding).                                                                 *)

let tls_word_conv tm =
  match tm with
    Comb(Comb(Const("word_xor",_),_),_) -> TLS_WORD32_XOR_CONV tm
  | Comb(Comb(Const("word_and",_),_),_) -> TLS_WORD32_AND_CONV tm
  | Comb(Comb(Const("word_ror",_),_),_) -> TLS_WORD32_ROR_CONV tm
  | Comb(Comb(Const("word_ushr",_),_),_) -> TLS_WORD32_USHR_CONV tm
  | _ -> failwith "tls_word_conv";;

let tls_word_or_lib_conv = tls_word_conv ORELSEC WORD_RED_CONV;;

let tls_sha256_compset () =
  let cs = Compute.bool_compset() in
  Compute.set_skip cs `COND:bool->A->A->A` (Some 1);
  Compute.add_thms
   [tls_sha256_k; tls_sha256_h0; tls_sha256_ch; tls_sha256_maj;
    tls_sha256_bsig0; tls_sha256_bsig1; tls_sha256_ssig0; tls_sha256_ssig1;
    tls_sha256_ext; tls_sha256_words; tls_sha256_w; tls_sha256_round;
    tls_sha256_rounds; tls_sha256_add; tls_sha256_pad; tls_sha256_run;
    tls_sha256_digest; tls_sha256_hash_padded; tls_sha256;
    MAP; ITLIST; APPEND; HD; TL; REPLICATE; tls_uint; LET_END_DEF]
   cs;
  (* words *)
  List.iter (fun t -> Compute.add_conv (t,2,tls_word_or_lib_conv) cs)
   [`word_xor:int32->int32->int32`; `word_and:int32->int32->int32`;
    `word_ror:int32->num->int32`; `word_ushr:int32->num->int32`;
    `word_xor:byte->byte->byte`];
  List.iter (fun t -> Compute.add_conv (t,2,WORD_RED_CONV) cs)
   [`word_add:int32->int32->int32`];
  List.iter (fun t -> Compute.add_conv (t,1,WORD_RED_CONV) cs)
   [`word_not:int32->int32`; `val:byte->num`; `val:int32->num`];
  (* numbers *)
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  (* lists *)
  List.iter (fun t -> Compute.add_conv (t,1,LENGTH_CONV) cs)
   [`LENGTH:byte list->num`; `LENGTH:int32 list->num`;
    `LENGTH:(byte list)list->num`];
  List.iter (fun t -> Compute.add_conv (t,1,REVERSE_CONV) cs)
   [`REVERSE:byte list->byte list`; `REVERSE:int32 list->int32 list`];
  List.iter (fun t -> Compute.add_conv (t,2,EL_CONV) cs)
   [`EL:num->int32 list->int32`; `EL:num->byte list->byte`;
    `EL:num->(byte list)list->byte list`];
  Compute.add_conv (`bytelist_of_num`,2,BYTELIST_OF_NUM_CONV) cs;
  (* numeral recursion *)
  List.iter (fun t -> Compute.add_conv (t,1,tls_suc_arg_conv) cs)
   [`REPLICATE:num->byte->byte list`; `tls_sha256_ext`; `tls_sha256_run`];
  List.iter (fun t -> Compute.add_conv (t,2,tls_sub_list_conv) cs)
   [`SUB_LIST:num#num->byte list->byte list`;
    `SUB_LIST:num#num->int32 list->int32 list`];
  List.iter (fun t -> Compute.add_conv (t,2,tls_append_conv) cs)
   [`APPEND:byte list->byte list->byte list`;
    `APPEND:int32 list->int32 list->int32 list`];
  Compute.add_conv (`tls_sha256_words`,1,tls_words_conv) cs;
  (* the compression function, with its cache *)
  Compute.add_conv (`tls_sha256_compress`,2,
                    tls_compress_conv (Compute.CBV_CONV cs)) cs;
  cs;;

let tls_sha256_cs = tls_sha256_compset ();;

(* TLS_SHA256_CONV evaluates terms such as tls_sha256 [word 0x61; ...] of    *)
(* explicit byte lists (and the parts of its definition).                    *)

let TLS_SHA256_CONV = Compute.CBV_CONV tls_sha256_cs;;

(* ------------------------------------------------------------------------- *)
(* The HMAC, HKDF and key schedule functions of common/tls13_hkdf.ml with    *)
(* H = tls_sha256: the same, with the rules for those definitions, the       *)
(* strings of labels (TLS_ASCII_CONV) and HkdfLabel structures               *)
(* (TLS_HKDF_LABEL_CONV), and the encoders of the TLS 1.3 messages (of the   *)
(* message_hash message of the transcript hash). In the clause of tls_hkdf_t *)
(* for SUC i, the counter byte is word(i + 1), which evaluates (the SUC i    *)
(* would stay as it is, with no rule for SUC). The transcript of a handshake *)
(* in which the second message is not known to be a HelloRetryRequest or not *)
(* (tls_hello_retry_request, which is a property and not a computation) is   *)
(* not evaluated: its value on the message at hand, as a theorem about the   *)
(* explicit bytes, has to be added to the compset                            *)
(* (Compute.add_thms [th] tls_hkdf_sha256_cs).                               *)
(* ------------------------------------------------------------------------- *)

let TLS_HKDF_T_SUC = prove
 (`!H B prk info i.
     tls_hkdf_t H B prk info (SUC i) =
     tls_hmac H B prk
      (APPEND (tls_hkdf_t H B prk info i) (APPEND info [word(i + 1)]))`,
  REWRITE_TAC[tls_hkdf_t] THEN REWRITE_TAC[ADD1]);;

let tls_hkdf_sha256_compset () =
  let cs = tls_sha256_compset () in
  let (tz,_) = CONJ_PAIR tls_hkdf_t and (uz,us) = CONJ_PAIR tls_hkdf_ts in
  Compute.add_thms (TLS_ENCODINGS @ TLS_MSG_TYPES @
    [tls_hmac_key; tls_hmac; tls_hkdf_extract; tz; TLS_HKDF_T_SUC;
     tls_hkdf_ts; tls_hkdf_expand; tls_hkdf_expand_label; tls_derive_secret;
     tls_transcript_hash; tls_transcript; tls_message_hash]) cs;
  Compute.add_conv (`tls_ascii`,1,TLS_ASCII_CONV) cs;
  Compute.add_conv (`tls_hkdf_label`,3,TLS_HKDF_LABEL_CONV) cs;
  Compute.add_conv (`tls_hkdf_t`,5,tls_numrec_conv tz TLS_HKDF_T_SUC 0) cs;
  Compute.add_conv (`tls_hkdf_ts`,5,tls_numrec_conv uz us 0) cs;
  cs;;

let tls_hkdf_sha256_cs = tls_hkdf_sha256_compset ();;

let TLS_HKDF_SHA256_CONV = Compute.CBV_CONV tls_hkdf_sha256_cs;;
