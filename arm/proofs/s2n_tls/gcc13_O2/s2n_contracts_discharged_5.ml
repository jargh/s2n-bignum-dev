(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contract hypotheses of committed specs discharged for concrete callees    *)
(* (5): the recv callbacks of five ClientHello extension types for the recv  *)
(* contract s2n_extension_recv_recv_contract_gcc13_O2 of                     *)
(* s2n_extension_recv_spec.ml (whose stack window is now 512 bytes, without  *)
(* the address 0). The region (wa,wl) of each is the span of the connection  *)
(* that the callback writes; the bytes in it that the callback does not      *)
(* write keep their values, and the new contents cw' are built with          *)
(* s2n_elp_put_gcc13_O2 (s2n_extension_list_process_spec.ml) from the        *)
(* contents cw. The data that the callbacks read outside the connection (the *)
(* configuration, the security policy and its preferences, the GOT slots and *)
(* tables of the library) are taken from the environment (ea,el): they must  *)
(* be contained in it and fixed by its contents ev, and the connection must  *)
(* be disjoint from it and from the image and the writable data of the       *)
(* library (as s2n_extension_list_process_spec.ml has it).                   *)
(*                                                                           *)
(* - s2n_client_supported_versions_recv (supported_versions): the region is  *)
(*   the 1697 bytes from the client protocol version (161) to                *)
(*   reader_alert_out (1857). For a protocol version                         *)
(*   (s2n_connection_get_protocol_version) at most TLS 1.2 the extension is  *)
(*   ignored: success, the region unchanged. Otherwise the error             *)
(*   s2n_cd5_sv_error_gcc13_O2 of the spec (no configuration, no security    *)
(*   policy, no data, data not decoded, no known version, no version         *)
(*   supported) leaves the client and actual versions 0 and the alert        *)
(*   protocol_version queued (s2n_cd5_sv_reset_gcc13_O2), and else the two   *)
(*   versions chosen are stored, with the error PROTOCOL_VERSION_UNSUPPORTED *)
(*   in a second ClientHello unless both are TLS 1.3. The configuration, the *)
(*   security policy and the GOT slot and byte of                            *)
(*   s2n_unknown_protocol_version are in the environment.                    *)
(*                                                                           *)
(* - s2n_client_supported_groups_recv (supported_groups): the region is the  *)
(*   304 bytes of kex_params from the chosen curve (600) to the end of the   *)
(*   hybrid groups recorded (904). A malformed vector is ignored (success,   *)
(*   the region unchanged); no configuration or ECC preferences give         *)
(*   S2N_ERR_NULL and no security policy S2N_ERR_INVALID_ECC_PREFERENCES     *)
(*   (the region unchanged); otherwise the curves and hybrid groups recorded *)
(*   and the choice of s2n_client_supported_groups_recv_spec.ml              *)
(*   (s2n_cd5_sg_new_gcc13_O2). The configuration, the policy, its ECC and   *)
(*   KEM preferences, their arrays, the curves, the hybrid groups and their  *)
(*   KEMs are in the environment, with the conditions of the spec on them.   *)
(*                                                                           *)
(* - s2n_client_signature_algorithms_recv (signature_algorithms): the region *)
(*   is the 257 bytes of the peer's list of signature schemes. Fewer than 2  *)
(*   bytes (S2N_ERR_STUFFER_OUT_OF_DATA) and more than 128 schemes           *)
(*   (S2N_ERR_TOO_MANY_SIGNATURE_SCHEMES) are errors, and a vector ignored   *)
(*   is a success, all with the list unchanged; a list stored gives          *)
(*   s2n_sig_scheme_list_bytes_gcc13_O2.                                     *)
(*                                                                           *)
(* - s2n_client_alpn_recv (application_layer_protocol_negotiation): the      *)
(*   region is the 256 bytes of application_protocol. No list of the server  *)
(*   (no connection's list and no configuration) gives S2N_ERR_NULL; an      *)
(*   empty server's list, a client's list ignored and no protocol in common  *)
(*   are successes, fewer than 2 bytes (S2N_ERR_STUFFER_OUT_OF_DATA) and a   *)
(*   name that cannot be read (S2N_ERR_BAD_MESSAGE) errors, all with the     *)
(*   field unchanged; a protocol chosen gives s2n_alpn_protocol_gcc13_O2.    *)
(*   The contract of memcmp (with its GOT slot), the configuration and the   *)
(*   bytes of the server's list are in the environment.                      *)
(*                                                                           *)
(* - s2n_client_max_frag_len_recv (max_fragment_length): the region is the   *)
(*   25 bytes from max_outgoing_fragment_length (2064) to                    *)
(*   negotiated_mfl_code (2088). With bit 4 of the first word of the         *)
(*   configuration clear the extension is ignored; no byte is the error      *)
(*   S2N_ERR_STUFFER_OUT_OF_DATA; a byte above 4 is ignored (all with the    *)
(*   region unchanged); otherwise the code and its length from the table     *)
(*   mfl_code_to_length are stored. The connection's output buffer must not  *)
(*   be allocated (as in the spec); the first word of the configuration, the *)
(*   table and its GOT slot are in the environment.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_versions_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_groups_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_signature_algorithms_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_alpn_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_max_frag_len_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_supported_versions_recv"; "s2n_client_supported_groups_recv";
   "s2n_client_signature_algorithms_recv"; "s2n_client_alpn_recv";
   "s2n_client_max_frag_len_recv"; "s2n_connection__client_protocol_version";
   "s2n_connection__reader_alert_out"; "s2n_sg_curve"; "s2n_sg_curves";
   "s2n_sg_kem_groups";
   "s2n_connection__handshake_params__peer_sig_scheme_list";
   "s2n_connection__application_protocol";
   "s2n_connection__application_protocols_overridden";
   "s2n_connection__application_protocols_overridden__size";
   "s2n_config__application_protocols";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_connection__out__blob__data"; "s2n_config__accept_mfl";
   "got_s2n_unknown_protocol_version"; "data_s2n_unknown_protocol_version";
   "got_s2n_ecc_curve_x25519"; "data_s2n_ecc_curve_x25519"; "got_memcmp";
   "got_mfl_code_to_length"; "data_mfl_code_to_length";
   "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas: fields of a region with known contents, the bytes of      *)
(* numbers built with s2n_elp_put_gcc13_O2, regions from their pieces, words *)
(* as bytes, and the value of an option.                                     *)
(* ------------------------------------------------------------------------- *)

(* The value of an option                                                    *)

let S2N_CD5_THE = new_recursive_definition option_RECURSION
 `s2n_cd5_the_gcc13_O2 (SOME (x:A)) = x`;;

(* Fields of a region with known contents (as S2N_CD3_READ_BYTES8 of         *)

(* s2n_contracts_discharged_3.ml)                                            *)

let S2N_CD5_READ_BYTES8 = prove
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

let S2N_CD5_READ_BYTES16 = prove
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

let S2N_CD5_READ_BYTES32 = prove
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

let S2N_CD5_READ_BYTES64 = prove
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

(* The bytes of numbers (copies of the lemmas of                             *)

(* s2n_extension_list_process_proof.ml)                                      *)

let S2N_CD5_BYTES_BOUND = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 2 EXP (8 * l)`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_CD5_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_elp_bytes_gcc13_O2 y p (k + m) =
     s2n_elp_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_elp_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_CD5_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_elp_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1; MOD_LT]);;

let S2N_CD5_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_CD5_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CD5_PUT_PARTS = prove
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

let S2N_CD5_BYTES_PUT = prove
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
  REWRITE_TAC[S2N_CD5_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_CD5_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_CD5_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_CD5_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_CD5_PUT_PARTS]]);;

let S2N_CD5_PUT_BOUND = prove
 (`!x k l v n.
     x < 2 EXP (8 * n) /\ k + l <= n
     ==> s2n_elp_put_gcc13_O2 x k l v < 2 EXP (8 * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP (8 * n) = 2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l)))`
  (fun th -> SUBST1_TAC th THEN
             UNDISCH_TAC `x < 2 EXP (8 * n)` THEN SUBST1_TAC th) THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `x:num`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `s2n_elp_put_gcc13_O2 x k l v`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_CD5_PUT_PARTS] THEN
  MESON_TAC[]);;

(* A piece of a region with known contents, and a region from two pieces,    *)

(* at the offset b from the base a (the region at a + b + p, as the bytes    *)

(* of y from p)                                                              *)

let S2N_CD5_READ_PIECE = prove
 (`!(a:int64) b n X k m s.
     read (memory :> bytes(word_add a (word b),n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word(b + k)),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CD5_READ_SPLIT = prove
 (`!(a:int64) b y p k m s.
     read (memory :> bytes(word_add a (word(b + p)),k)) s =
     s2n_elp_bytes_gcc13_O2 y p k /\
     read (memory :> bytes(word_add a (word((b + p) + k)),m)) s =
     s2n_elp_bytes_gcc13_O2 y (p + k) m
     ==> read (memory :> bytes(word_add a (word(b + p)),k + m)) s =
         s2n_elp_bytes_gcc13_O2 y p (k + m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_CD5_BYTES_SPLIT]);;

let S2N_CD5_READ_WHOLE = prove
 (`!(a:int64) b n y s.
     y < 2 EXP (8 * n) /\
     read (memory :> bytes(word_add a (word(b + 0)),n)) s =
     s2n_elp_bytes_gcc13_O2 y 0 n
     ==> read (memory :> bytes(word_add a (word b),n)) s = y`,
  SIMP_TAC[ADD_CLAUSES; S2N_CD5_BYTES_ALL]);;

let S2N_CD5_READ_WORDS = prove
 (`(!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s. read (memory :> bytes32 a) s =
                  word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s. read (memory :> bytes16 a) s =
                  word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s. read (memory :> bytes8 a) s =
                  word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

let S2N_CD5_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CD5_UNWIND1 = prove
 (`!P (a:A). (!x. SOME a = SOME x ==> P x) <=> P a`,
  REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_CD5_SOME = prove
 (`!x:(A)option. ~(x = NONE) <=> ?y. x = SOME y`,
  MESON_TAC[cases "option"; option_DISTINCT]);;

(* Words read as bytes, and the bytes of a number as a word                  *)

let S2N_CD5_WORD_BYTES = prove
 (`(!(a:int64) s x. read (memory :> bytes64 a) s = x
                   ==> read (memory :> bytes(a,8)) s = val x) /\
   (!(a:int64) s x. read (memory :> bytes32 a) s = x
                   ==> read (memory :> bytes(a,4)) s = val x) /\
   (!(a:int64) s x. read (memory :> bytes16 a) s = x
                   ==> read (memory :> bytes(a,2)) s = val x) /\
   (!(a:int64) s x. read (memory :> bytes8 a) s = x
                   ==> read (memory :> bytes(a,1)) s = val x)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; BYTES32_WBYTES;
              BYTES16_WBYTES; BYTES8_WBYTES; VAL_READ_WBYTES; DIMINDEX_64;
              DIMINDEX_32; DIMINDEX_16; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CD5_VAL_MOD = prove
 (`(!w:int64. val w MOD 2 EXP (8 * 8) = val w) /\
   (!w:int32. val w MOD 2 EXP (8 * 4) = val w) /\
   (!w:int16. val w MOD 2 EXP (8 * 2) = val w) /\
   (!w:byte. val w MOD 2 EXP (8 * 1) = val w)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  W(MP_TAC o PART_MATCH lhand VAL_BOUND o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_32; DIMINDEX_16; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_CD5_VAL_WORD_BYTES = prove
 (`(!x p. val(word(s2n_elp_bytes_gcc13_O2 x p 8):int64) =
          s2n_elp_bytes_gcc13_O2 x p 8) /\
   (!x p. val(word(s2n_elp_bytes_gcc13_O2 x p 4):int32) =
          s2n_elp_bytes_gcc13_O2 x p 4) /\
   (!x p. val(word(s2n_elp_bytes_gcc13_O2 x p 2):int16) =
          s2n_elp_bytes_gcc13_O2 x p 2) /\
   (!x p. val(word(s2n_elp_bytes_gcc13_O2 x p 1):byte) =
          s2n_elp_bytes_gcc13_O2 x p 1)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; DIMINDEX_32; DIMINDEX_16;
              DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN
  W(MP_TAC o PART_MATCH lhand S2N_CD5_BYTES_BOUND o lhand o snd) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* A region inside a structure that does not wrap around the end of the      *)

(* address space and is not at 0 does not contain the address 0              *)

let S2N_CD5_NOT_ZERO_RANGE = prove
 (`!(a:int64) n k m.
     ~(a = word 0) /\ val a + n <= 2 EXP 64 /\ k + m <= n
     ==> nonoverlapping (word_add a (word k),m) (word 0,1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  REWRITE_TAC[ARITH_RULE `j < 1 <=> j = 0`] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  ASM_CASES_TAC `i < m` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  UNDISCH_TAC `~(a:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ i MOD 2 EXP 64 = i /\
                (val(a:int64) + k) MOD 2 EXP 64 = val a + k /\
                ((val a + k) + i) MOD 2 EXP 64 = (val a + k) + i`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_CD5_NOT_ZERO_PTR = prove
 (`!(a:int64) n k.
     ~(a = word 0) /\ val a + n <= 2 EXP 64 /\ k < n
     ==> ~(word_add a (word k) = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `k:num`; `1`] S2N_CD5_NOT_ZERO_RANGE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `k + 1 <= n <=> k < n`] THEN
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CD5_ADDR = prove
 (`!(p:int64) n k. word_add (word_add p (word n)) (word k) =
                   word_add p (word(n + k))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_CD5_ADDR_CONV =
  GEN_REWRITE_CONV I [S2N_CD5_ADDR] THENC
  RAND_CONV(RAND_CONV NUM_ADD_CONV);;

(* A region contained in the environment is apart from what the environment  *)

(* is apart from                                                             *)

let S2N_CD5_APART = prove
 (`!(a:int64) m b n x y.
     contained (a,m) (x,y) /\ nonoverlapping (b,n) (x,y)
     ==> nonoverlapping (a,m) (b,n) /\ nonoverlapping (b,n) (a,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`; `x:int64`; `y:num`] THEN
    ASM_REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0;
                    ADD_CLAUSES; LE_REFL];
    MESON_TAC[NONOVERLAPPING_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Generic tactics: the assembly of a region from its pieces, the facts of   *)
(* the connection and of the environment at s0, the pieces of the region at  *)
(* s0, and the end of a proof of the contract.                               *)
(* ------------------------------------------------------------------------- *)

(* The bytes at p of a number built by s2n_elp_put_gcc13_O2 from numerals    *)

(* offsets: the bytes of the number below (pieces apart), or the value put   *)

(* (the same piece)                                                          *)

let S2N_CD5_BYTES_PUT_CONV =
  let [th1; th2; th3] = CONJUNCTS S2N_CD5_BYTES_PUT in
  fun tm ->
    match tm with
      Comb(Comb(Comb(Const("s2n_elp_bytes_gcc13_O2",_),
        Comb(Comb(Comb(Comb(Const("s2n_elp_put_gcc13_O2",_),x),k),l),v)),p),m)
      when is_numeral k && is_numeral l && is_numeral p && is_numeral m ->
        let kn = dest_small_numeral k and ln = dest_small_numeral l
        and pn = dest_small_numeral p and mn = dest_small_numeral m in
        if pn = kn && mn = ln then SPECL [x;k;l;v] th3
        else if pn + mn <= kn then
          MP (SPECL [x;k;l;v;p;m] th1)
             (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool`
                         (mk_binop `(+):num->num->num` p m) k)))
        else if kn + ln <= pn then
          MP (SPECL [x;k;l;v;p;m] th2)
             (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool`
                         (mk_binop `(+):num->num->num` k l) p)))
        else failwith "S2N_CD5_BYTES_PUT_CONV: overlapping pieces"
    | _ -> failwith "S2N_CD5_BYTES_PUT_CONV";;

(* The goal read (memory :> bytes(word_add a (word b),n)) s = y proved from  *)

(* the pieces of lengths ls (summing to n): y is abbreviated to Y, its bound *)

(* is proved by bound_tac, and each piece by piece_tac, on the goal          *)

(* read (memory :> bytes(word_add a (word(b + p)),l)) s =                    *)

(* s2n_elp_bytes_gcc13_O2 Y p l with the numerals reduced.                   *)

let S2N_CD5_ASSEMBLE_TAC (ls:int list) bound_tac piece_tac : tactic =
  fun (asl,w as gl) ->
    let lt,y = dest_eq w in
    let s = rand lt in
    let ba,nt = dest_pair(rand(rand(rand(rator lt)))) in
    let a = lhand ba and bt = rand(rand ba) in
    let yv = mk_var("Y",`:num`) in
    let red th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th in
    let rec split p ls =
      match ls with
        [] -> failwith "S2N_CD5_ASSEMBLE_TAC: no pieces"
      | [l] -> piece_tac
      | l::rest ->
          let m = itlist (+) rest 0 in
          let th = red(SPECL [a; bt; yv; mk_small_numeral p;
                              mk_small_numeral l;
                              mk_small_numeral m; s] S2N_CD5_READ_SPLIT) in
          MATCH_MP_TAC th THEN CONJ_TAC THENL
           [piece_tac; split (p + l) rest] in
    let th0 = red(SPECL [a; bt; nt; yv; s] S2N_CD5_READ_WHOLE) in
    let eqt = mk_eq(y,yv) in
    (SUBGOAL_THEN (mk_exists(yv,eqt)) (X_CHOOSE_TAC yv) THENL
      [EXISTS_TAC y THEN REFL_TAC; ALL_TAC] THEN
     FIRST_ASSUM(fun th -> if concl th = eqt
                 then GEN_REWRITE_TAC RAND_CONV [th] else NO_TAC) THEN
     MATCH_MP_TAC th0 THEN CONJ_TAC THENL
      [EXPAND_TAC "Y" THEN bound_tac; split 0 ls]) gl;;

(* The bound of numbers built by puts over a number with a known bound       *)

let S2N_CD5_BOUND_TAC defs =
  REWRITE_TAC defs THEN
  REPEAT(MATCH_MP_TAC S2N_CD5_PUT_BOUND THEN
         CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV]) THEN
  FIRST_ASSUM ACCEPT_TAC;;

(* v < 2 EXP (8 * n) for the contents v of a region of n bytes (as           *)

(* S2N_CD3_REGION_BOUND_TAC)                                                 *)

let S2N_CD5_REGION_BOUND_TAC v n =
  let nt = mk_small_numeral n in
  let bnd = subst [nt,`n:num`] `2 EXP (8 * n)` in
  SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,v),bnd))
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = v
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ALL_TAC];;

let S2N_CD5_ENV_TAC rgn =
  SUBGOAL_THEN
   (subst [rgn,`r:int64#num`]
     `!a:int64 m. nonoverlapping (a,m) (ea:int64,el)
                  ==> nonoverlapping (a,m) (r:int64#num)`)
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `ea:int64`; `el:num`] THEN
    ASM_REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0;
                    ADD_CLAUSES; LE_REFL];
    ALL_TAC];;

(* The region (a,m) inside the environment: its nonoverlapping facts with    *)

(* the stack, the TLS block and the stuffer                                  *)

let S2N_CD5_ENV_FACTS_TAC rgn =
  S2N_CD5_ENV_TAC rgn THEN
  SUBGOAL_THEN
   (subst [rgn,`r:int64#num`]
     `nonoverlapping (word_sub stackpointer (word 512),512) (r:int64#num) /\
      nonoverlapping (tlsb:int64,libs2n_tls_size) r /\
      nonoverlapping (stuffer:int64,40) r`)
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRY(SUBGOAL_THEN
       (subst [rgn,`r:int64#num`]
         `nonoverlapping (conn:int64,s2n_connection_size) (r:int64#num)`)
       ASSUME_TAC THENL
        [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         ALL_TAC]);;

(* The field facts of the connection at s0, with the names of the fields     *)

let S2N_CD5_FIELDS_TAC fields =
  W(fun (asl,w) ->
    let hyps = filter (fun th -> let c = concl th in
       is_eq c && is_var(rhs c) &&
       can (find_term ((=) `cc:num`)) (lhs c)) (map snd asl) in
    let cth = snd(find (fun (_,th) -> is_eq(concl th) &&
                          rhs(concl th) = `cc:num`) asl) in
    MAP_EVERY (fun (rule,k) ->
      let th1 = SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                       k; `s0:armstate`] rule in
      let th2 = MP th1 (CONJ cth
                  (EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl th1)))))) in
      let th3 = if k = `0` then
                  REWRITE_RULE[WORD_ADD_0; MULT_CLAUSES; EXP; DIV_1] th2
                else th2 in
      ASSUME_TAC(REWRITE_RULE hyps th3)) fields);;

(* The pieces (k,m) of the region at conn + b whose contents at s0 are cw,   *)

(* at the addresses conn + (b + k)                                           *)

let S2N_CD5_PIECES_TAC b n cw pieces =
  MAP_EVERY (fun (k,m) ->
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = cw &&
         can (find_term ((=) `s0:armstate`)) (concl th) then
        let th1 = SPECL [`conn:int64`; mk_small_numeral b; mk_small_numeral n;
                         cw; mk_small_numeral k; mk_small_numeral m;
                         `s0:armstate`] S2N_CD5_READ_PIECE in
        let th2 = MP th1 (CONJ th
                    (EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl th1)))))) in
        ASSUME_TAC(CONV_RULE(LAND_CONV(DEPTH_CONV NUM_ADD_CONV)) th2)
      else NO_TAC)) pieces;;

(* The facts of words at s as facts of bytes (for the pieces)                *)

let S2N_CD5_WORDS_TO_BYTES_TAC s =
  let [r64;r32;r16;r8] = CONJUNCTS S2N_CD5_WORD_BYTES in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_eq c && can (find_term ((=) s)) (lhand c) then
      FIRST (map (fun r -> try ASSUME_TAC(MATCH_MP r th)
                           with Failure _ -> NO_TAC) [r64;r32;r16;r8])
      ORELSE ALL_TAC
    else ALL_TAC) ths);;

(* val v = p, from the facts read (memory :> bytesN a) s = v and             *)

(* read (memory :> bytes(a,N DIV 8)) s = p (N the size of v)                 *)

let S2N_CD5_SAME_TAC (v:term) =
  let [r64;r32;r16;r8] = CONJUNCTS S2N_CD5_WORD_BYTES in
  let ty = type_of v in
  let rl = if ty = `:int64` then r64 else if ty = `:int32` then r32
           else if ty = `:int16` then r16 else r8 in
  FIRST_ASSUM(fun wth ->
    if is_eq(concl wth) && rhs(concl wth) = v then
      let bth = MATCH_MP rl wth in
      FIRST_ASSUM(fun pth ->
        if is_eq(concl pth) && lhs(concl pth) = lhs(concl bth) &&
           not(rhs(concl pth) = rhs(concl bth))
        then ASSUME_TAC(TRANS (SYM bth) pth) else NO_TAC)
    else NO_TAC);;

(* The contract's W0 and the region, at the end                              *)

let S2N_CD5_W0_TAC =
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32; S2N_CD5_THE] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CD5_END_TAC region_tac =
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
    if can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                     "bytes" with Failure _ -> false)) w
    then region_tac else S2N_CD5_W0_TAC);;

let S2N_CD5_APART_TAC =
  W(fun (asl,w) ->
    let a,b = dest_pair(lhand w) and c,d = dest_pair(rand w) in
    FIRST
     [NONOVERLAPPING_TAC;
      MP_TAC(SPECL [a; b; c; d; `ea:int64`; `el:num`] S2N_CD5_APART) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; NONOVERLAPPING_TAC];
                      SIMP_TAC[]];
      MP_TAC(SPECL [c; d; a; b; `ea:int64`; `el:num`] S2N_CD5_APART) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; NONOVERLAPPING_TAC];
                      SIMP_TAC[]]]);;

(* Implications whose antecedents are assumptions, resolved                  *)

let S2N_CD5_MP_ASMS_TAC =
  ASSUM_LIST(fun ths ->
    let ants = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_imp c && mem (lhand c) ants
      then STRIP_ASSUME_TAC(MP th (ASSUME(lhand c)))
      else ALL_TAC) ths);;

(* Instances at x of the universally quantified implications with the        *)

(* antecedent x < n of the assumption x < n                                  *)

let S2N_CD5_INST_TAC x n =
  let ant = mk_binop `(<):num->num->bool` x n in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_forall c then
      try let th1 = SPEC x th in
          if is_imp(concl th1) && lhand(concl th1) = ant
          then STRIP_ASSUME_TAC(MP th1 (ASSUME ant)) else ALL_TAC
      with Failure _ -> ALL_TAC
    else ALL_TAC) ths);;

let S2N_CD5_RESOLVE_TAC ant =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = ant)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* Implications among the assumptions whose antecedents the case facts       *)

(* decide, resolved                                                          *)

let S2N_CD5_RESOLVE_WITH_TAC facts =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_imp c then
      let th' = REWRITE_RULE facts th in
      let c' = concl th' in
      if c' = c || c' = `T` || is_imp c' then ALL_TAC
      else STRIP_ASSUME_TAC th'
    else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_supported_versions_recv (supported_versions).                  *)
(* ------------------------------------------------------------------------- *)

let s2n_cd5_sv_lo_gcc13_O2 = new_definition
 `s2n_cd5_sv_lo_gcc13_O2 (cflags:byte) (fflags:byte) (pmin:byte) =
    if bit 2 cflags \/ bit 1 fflags then MAX (val pmin) 34 else val pmin`;;

let s2n_cd5_sv_vs_gcc13_O2 = new_definition
 `s2n_cd5_sv_vs_gcc13_O2 d =
    s2n_cd5_the_gcc13_O2(tls_decode s2n_get_supported_versions_gcc13_O2 d)`;;

let s2n_cd5_sv_error_gcc13_O2 = new_definition
 `s2n_cd5_sv_error_gcc13_O2 (pv:byte) (config:int64) (override:int64)
     (cpolicy:int64) (lo:num) (sv:byte) (htype:int32) (mnum:int32)
     (d:byte list) =
    if val pv <= 33 then NONE
    else if config = word 0 then SOME S2N_ERR_NULL
    else if override = word 0 /\ cpolicy = word 0
    then SOME S2N_ERR_INVALID_SECURITY_POLICY
    else if d = [] then SOME S2N_ERR_STUFFER_OUT_OF_DATA
    else if tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE
    then SOME S2N_ERR_BAD_MESSAGE
    else if s2n_client_version_gcc13_O2 (s2n_cd5_sv_vs_gcc13_O2 d) = 0
    then SOME S2N_ERR_UNKNOWN_PROTOCOL_VERSION
    else if s2n_selected_version_gcc13_O2 lo (val sv)
             (s2n_cd5_sv_vs_gcc13_O2 d) = 0
    then SOME S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED
    else if bit 4 htype /\ &0 < ival mnum /\
            ~(s2n_client_version_gcc13_O2 (s2n_cd5_sv_vs_gcc13_O2 d) = 34 /\
              s2n_selected_version_gcc13_O2 lo (val sv)
               (s2n_cd5_sv_vs_gcc13_O2 d) = 34)
    then SOME S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED
    else NONE`;;

let s2n_cd5_sv_reset_gcc13_O2 = new_definition
 `s2n_cd5_sv_reset_gcc13_O2 (alert:byte) (cw:num) =
    s2n_elp_put_gcc13_O2
     (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 cw 0 1 (val(word 0:byte)))
       2 1 (val(word 0:byte)))
     1696 1 (val(if alert = word 0 then word 70 else alert))`;;

let s2n_cd5_sv_region_gcc13_O2 = new_definition
 `s2n_cd5_sv_region_gcc13_O2 (pv:byte) (config:int64) (override:int64)
     (cpolicy:int64) (lo:num) (sv:byte) (alert:byte) (d:byte list) cw =
    if val pv <= 33 then cw
    else if config = word 0 \/ override = word 0 /\ cpolicy = word 0 \/
            d = [] \/
            tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE \/
            s2n_client_version_gcc13_O2 (s2n_cd5_sv_vs_gcc13_O2 d) = 0 \/
            s2n_selected_version_gcc13_O2 lo (val sv)
             (s2n_cd5_sv_vs_gcc13_O2 d) = 0
    then s2n_cd5_sv_reset_gcc13_O2 alert cw
    else s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 cw 0 1
            (val(word(s2n_client_version_gcc13_O2
                       (s2n_cd5_sv_vs_gcc13_O2 d)):byte)))
          2 1
          (val(word(s2n_selected_version_gcc13_O2 lo (val sv)
                     (s2n_cd5_sv_vs_gcc13_O2 d)):byte))`;;

let S2N_CD5_SV_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_supported_versions_recv"];;

let S2N_CD5_SV_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc cw d actual mode cv sv htype mnum
   alert config override cflags cpolicy fflags pmin.
     word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)) =
     actual:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__mode)) = mode:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__client_protocol_version)) =
     cv:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)) =
     sv:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__handshake_type)) =
     htype:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__handshake__message_number)) =
     mnum:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__reader_alert_out)) =
     alert:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__security_policy_override)) =
     override:int64 /\
     word cc = cflags:byte /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     contained (word(pc + got_s2n_unknown_protocol_version),8) (ea,el) /\
     contained (word(pc + data_s2n_unknown_protocol_version),1) (ea,el) /\
     (~(config = word 0)
      ==> contained (config,s2n_config_size) (ea,el) /\
          (~(override = word 0 /\ cpolicy = word 0)
           ==> contained ((if override = word 0 then cpolicy else override),
                          s2n_security_policy_size) (ea,el))) /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64
                     (word(pc + got_s2n_unknown_protocol_version))) s =
              word(pc + data_s2n_unknown_protocol_version) /\
              read (memory :> bytes8
                     (word(pc + data_s2n_unknown_protocol_version))) s =
              word 0 /\
              (~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__security_policy))) s =
                   cpolicy /\
                   read (memory :> bytes8 config) s = fflags /\
                   (~(override = word 0 /\ cpolicy = word 0)
                    ==> read (memory :> bytes8
                               (if override = word 0 then cpolicy
                                else override)) s = pmin)))
     ==> s2n_extension_recv_recv_contract_gcc13_O2
          (word(pc + s2n_client_supported_versions_recv)) 512 pc
          tga mmf msf tlsb ea el ev conn cc
          (word_add conn (word s2n_connection__client_protocol_version)) 1697
          cw d
          (s2n_cd5_sv_error_gcc13_O2
            (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
            config override cpolicy (s2n_cd5_sv_lo_gcc13_O2 cflags fflags pmin)
            sv htype mnum d = NONE)
          (s2n_cd5_sv_region_gcc13_O2
            (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
            config override cpolicy (s2n_cd5_sv_lo_gcc13_O2 cflags fflags pmin)
            sv alert d cw)
          (s2n_cd5_the_gcc13_O2(s2n_cd5_sv_error_gcc13_O2
                (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
                config override cpolicy
                (s2n_cd5_sv_lo_gcc13_O2 cflags fflags pmin) sv htype mnum
                d))`;;

let S2N_CD5_SV_REGION_TAC =
  S2N_CD5_ASSEMBLE_TAC [1;1;1;1693;1]
   (S2N_CD5_BOUND_TAC[s2n_cd5_sv_reset_gcc13_O2])
   (EXPAND_TAC "Y" THEN REWRITE_TAC[s2n_cd5_sv_reset_gcc13_O2] THEN
    CONV_TAC(TOP_DEPTH_CONV S2N_CD5_BYTES_PUT_CONV) THEN
    REWRITE_TAC[S2N_CD5_VAL_MOD] THEN ASM_REWRITE_TAC[]);;

let S2N_CD5_SV_LEAF_TAC =
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CD5_FIELDS_TAC
   [S2N_CD5_READ_BYTES8, `s2n_connection__actual_protocol_version:num`;
    S2N_CD5_READ_BYTES32, `s2n_connection__mode:num`;
    S2N_CD5_READ_BYTES8, `s2n_connection__client_protocol_version:num`;
    S2N_CD5_READ_BYTES8, `s2n_connection__server_protocol_version:num`;
    S2N_CD5_READ_BYTES32, `s2n_connection__handshake__handshake_type:num`;
    S2N_CD5_READ_BYTES32, `s2n_connection__handshake__message_number:num`;
    S2N_CD5_READ_BYTES8, `s2n_connection__reader_alert_out:num`;
    S2N_CD5_READ_BYTES64, `s2n_connection__config:num`;
    S2N_CD5_READ_BYTES64, `s2n_connection__security_policy_override:num`;
    S2N_CD5_READ_BYTES8, `0`] THEN
  S2N_CD5_REGION_BOUND_TAC `cw:num` 1697 THEN
  S2N_CD5_PIECES_TAC 161 1697 `cw:num`
   [0,1; 1,1; 2,1; 3,1693; 1696,1] THEN
  S2N_CD5_SAME_TAC `cv:byte` THEN S2N_CD5_SAME_TAC `actual:byte` THEN
  S2N_CD5_SAME_TAC `alert:byte` THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `htype:int32`; `mnum:int32`; `alert:byte`;
    `config:int64`; `override:int64`; `cpolicy:int64`; `pmin:byte`;
    `cflags:byte`; `fflags:byte`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `d:byte list`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; option_INJ; option_DISTINCT;
                  FORALL_UNWIND_THM1;
                  s2n_client_supported_versions_failed_gcc13_O2] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD5_SV_EXEC "s1" THEN
  S2N_CD5_WORDS_TO_BYTES_TAC `s1:armstate` THEN
  S2N_FINAL_TAC THEN S2N_CD5_END_TAC S2N_CD5_SV_REGION_TAC;;

let S2N_CD5_CLIENT_SUPPORTED_VERSIONS_RECV = prove
 (S2N_CD5_SV_STMT,
  let split t = ASM_CASES_TAC t THEN
                ASM_REWRITE_TAC[option_DISTINCT; S2N_CD5_THE] in
  let pv = `val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
            <= 33` in
  let leaf = S2N_CD5_SV_LEAF_TAC in
  REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "env" (last cs)) THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  S2N_CD5_ENV_FACTS_TAC
   `(word(pc + got_s2n_unknown_protocol_version):int64,8)` THEN
  S2N_CD5_ENV_FACTS_TAC
   `(word(pc + data_s2n_unknown_protocol_version):int64,1)` THEN
  REWRITE_TAC[s2n_cd5_sv_error_gcc13_O2; s2n_cd5_sv_region_gcc13_O2;
              s2n_cd5_sv_lo_gcc13_O2] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [split pv THEN leaf; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(config:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CD5_ENV_FACTS_TAC `(config:int64,s2n_config_size)` THEN
  ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THENL [split pv THEN leaf; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)`))
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  S2N_CD5_ENV_FACTS_TAC `(policy:int64,s2n_security_policy_size)` THEN
  split pv THENL [leaf; ALL_TAC] THEN
  split `d:byte list = []` THENL [leaf; ALL_TAC] THEN
  split `tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE` THENL
   [leaf; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `vs:int16 list` o
    REWRITE_RULE[S2N_CD5_SOME] o check (fun th -> concl th =
    `~(tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE)`)) THEN
  ASM_REWRITE_TAC[s2n_cd5_sv_vs_gcc13_O2; S2N_CD5_THE] THEN
  split `s2n_client_version_gcc13_O2 vs = 0` THENL [leaf; ALL_TAC] THEN
  split `s2n_selected_version_gcc13_O2
          (if bit 2 (cflags:byte) \/ bit 1 (fflags:byte)
           then MAX (val(pmin:byte)) 34 else val pmin)
          (val(sv:byte)) vs = 0` THENL [leaf; ALL_TAC] THEN
  split `bit 4 (htype:int32) /\ &0 < ival(mnum:int32) /\
         ~(s2n_client_version_gcc13_O2 vs = 34 /\
           s2n_selected_version_gcc13_O2
            (if bit 2 (cflags:byte) \/ bit 1 (fflags:byte)
             then MAX (val(pmin:byte)) 34 else val pmin)
            (val(sv:byte)) vs = 34)` THEN
  leaf);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_supported_groups_recv (supported_groups).                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CD5_SG_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_supported_groups_recv"];;

let s2n_cd5_put8_gcc13_O2 = new_definition
 `s2n_cd5_put8_gcc13_O2 x k (w:int64) = s2n_elp_put_gcc13_O2 x k 8 (val w)`;;

(* The region with the chosen curve, the curves recorded, the chosen hybrid  *)

(* group, its KEM and curve, and the hybrid groups recorded                  *)

let s2n_cd5_sg_region_gcc13_O2 = new_definition
 `s2n_cd5_sg_region_gcc13_O2 cw (curve:int64) (cslot:num->int64)
     (kgrp:int64) (kem:int64) (kcurve:int64) (kslot:num->int64) =
    s2n_cd5_put8_gcc13_O2 (s2n_cd5_put8_gcc13_O2 (s2n_cd5_put8_gcc13_O2
    (s2n_cd5_put8_gcc13_O2 (s2n_cd5_put8_gcc13_O2 (s2n_cd5_put8_gcc13_O2
    (s2n_cd5_put8_gcc13_O2 (s2n_cd5_put8_gcc13_O2 (s2n_cd5_put8_gcc13_O2
    (s2n_cd5_put8_gcc13_O2 (s2n_cd5_put8_gcc13_O2 (s2n_cd5_put8_gcc13_O2 cw
     0 curve) 16 (cslot 0)) 24 (cslot 1)) 32 (cslot 2)) 40 (cslot 3))
     64 kgrp) 72 kem) 152 kcurve) 272 (kslot 0)) 280 (kslot 1))
     288 (kslot 2)) 296 (kslot 3)`;;

(* The region after the groups gs of the client are recorded and the choice  *)

(* is made, as the statement of s2n_client_supported_groups_recv gives them  *)

let s2n_cd5_sg_new_gcc13_O2 = new_definition
 `s2n_cd5_sg_new_gcc13_O2 (pv:byte) nc (cp:num->int64) (cid:num->int16) nk
     (kg:num->int64) (kid:num->int16) (kcv:num->int64) (kkm:num->int64)
     (knid:num->int32) (oldc:num->int64) (oldk:num->int64) gs cw =
    let ka = s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid in
    let cslot = s2n_sg_curve_slot_gcc13_O2 nc cp cid gs oldc
    and kslot = s2n_sg_kem_slot_gcc13_O2 (33 < val pv) nc cid nk kg ka kid
                 gs oldk in
    let ch = s2n_sg_kem_choice_gcc13_O2 nk kslot ka in
    s2n_cd5_sg_region_gcc13_O2 cw
     (if ch = NONE then s2n_sg_curve_choice_gcc13_O2 nc cslot else word 0)
     cslot
     (if ch = NONE then word 0 else kg(s2n_cd5_the_gcc13_O2 ch))
     (if ch = NONE then word 0 else kkm(s2n_cd5_the_gcc13_O2 ch))
     (if ch = NONE then word 0 else kcv(s2n_cd5_the_gcc13_O2 ch))
     kslot`;;

let S2N_CD5_SG_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc cw d config override actual mode cv
   sv oldc oldk cpolicy ep kp nc carr cp cid nk garr kg kid kcv kkm knid.
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__security_policy_override)) =
     override:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)) =
     actual:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__mode)) = mode:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__client_protocol_version)) =
     cv:byte /\
     word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)) =
     sv:byte /\
     (!j. j < 4
          ==> word(cc DIV 2 EXP (8 * (s2n_sg_curves + 8 * j))) =
              (oldc:num->int64) j) /\
     (!k. k < 4
          ==> word(cc DIV 2 EXP (8 * (s2n_sg_kem_groups + 8 * k))) =
              (oldk:num->int64) k) /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     contained (word(pc + got_s2n_ecc_curve_x25519),8) (ea,el) /\
     (~(config = word 0)
      ==> contained (config,s2n_config_size) (ea,el) /\
          (~(override = word 0 /\ cpolicy = word 0)
           ==> contained ((if override = word 0 then cpolicy else override),
                          s2n_security_policy_size) (ea,el) /\
               ~(kp = word 0) /\
               contained (kp,s2n_kem_preferences_size) (ea,el) /\
               nk <= 4 /\
               (!k. k < nk
                    ==> (oldk k = word 0 \/ oldk k = kg k) /\
                        contained (word_add garr (word(8 * k)),8) (ea,el) /\
                        (~(kg k = word 0)
                         ==> contained (word_add (kg k)
                                         (word s2n_kem_group__iana_id),24)
                                       (ea,el) /\
                             (~(kcv k = word 0) /\ ~(kkm k = word 0)
                              ==> contained (word_add (kkm k)
                                              (word s2n_kem__kem_nid),4)
                                            (ea,el)))) /\
               (~(ep = word 0)
                ==> contained (ep,s2n_ecc_preferences_size) (ea,el) /\
                    nc <= 4 /\
                    (!j. j < nc
                         ==> (oldc j = word 0 \/ oldc j = cp j) /\
                             contained (word_add carr (word(8 * j)),8)
                                       (ea,el) /\
                             contained (cp j,2) (ea,el))))) /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_s2n_ecc_curve_x25519)))
                   s = word(pc + data_s2n_ecc_curve_x25519) /\
              (~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__security_policy))) s = cpolicy /\
                   (~(override = word 0 /\ cpolicy = word 0)
                    ==> read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__ecc_preferences)))
                             s = ep /\
                        read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__kem_preferences)))
                             s = kp)) /\
              (~(ep = word 0)
               ==> read (memory :> bytes8
                          (word_add ep (word s2n_ecc_preferences__count))) s =
                   word nc /\
                   read (memory :> bytes64(word_add ep
                          (word s2n_ecc_preferences__ecc_curves))) s = carr /\
                   (!j. j < nc
                        ==> read (memory :> bytes64
                                   (word_add carr (word(8 * j)))) s = cp j /\
                            read (memory :> bytes16(cp j)) s = cid j)) /\
              (~(kp = word 0)
               ==> read (memory :> bytes8(word_add kp
                          (word s2n_kem_preferences__tls13_kem_group_count)))
                        s = word nk /\
                   read (memory :> bytes64(word_add kp
                          (word s2n_kem_preferences__tls13_kem_groups))) s =
                   garr /\
                   (!k. k < nk
                        ==> read (memory :> bytes64
                                   (word_add garr (word(8 * k)))) s = kg k /\
                            (~(kg k = word 0)
                             ==> read (memory :> bytes16(word_add (kg k)
                                        (word s2n_kem_group__iana_id))) s =
                                 kid k /\
                                 read (memory :> bytes64(word_add (kg k)
                                        (word s2n_kem_group__curve))) s =
                                 kcv k /\
                                 read (memory :> bytes64(word_add (kg k)
                                        (word s2n_kem_group__kem))) s =
                                 kkm k /\
                                 (~(kcv k = word 0) /\ ~(kkm k = word 0)
                                  ==> read (memory :> bytes32(word_add (kkm k)
                                             (word s2n_kem__kem_nid))) s =
                                      knid k)))))
     ==> s2n_extension_recv_recv_contract_gcc13_O2
          (word(pc + s2n_client_supported_groups_recv)) 512 pc
          tga mmf msf tlsb ea el ev conn cc
          (word_add conn (word s2n_sg_curve)) 304 cw d
          (s2n_get_supported_groups_gcc13_O2 d = NONE \/
           ~(config = word 0 \/ override = word 0 /\ cpolicy = word 0 \/
             ep = word 0))
          (if s2n_get_supported_groups_gcc13_O2 d = NONE \/
              config = word 0 \/ override = word 0 /\ cpolicy = word 0 \/
              ep = word 0
           then cw
           else s2n_cd5_sg_new_gcc13_O2
                 (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
                 nc cp cid nk kg kid kcv kkm knid oldc oldk
                 (FST(s2n_cd5_the_gcc13_O2
                       (s2n_get_supported_groups_gcc13_O2 d))) cw)
          (if ~(config = word 0) /\ override = word 0 /\ cpolicy = word 0
           then S2N_ERR_INVALID_ECC_PREFERENCES else S2N_ERR_NULL)`;;

(* The antecedents of the theorem of s2n_client_supported_groups_recv        *)

let rec S2N_CD5_SG_ANTS_TAC (asl,w) =
  (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
   FIRST
    [ASM_REWRITE_TAC[] THEN NO_TAC;
     W(fun (asl,w) ->
       if is_comb w && is_comb(rator w) &&
          fst(dest_const(rator(rator w))) = "nonoverlapping"
       then S2N_CD5_APART_TAC else NO_TAC);
     W(fun (asl,w) ->
       if is_forall w then
         let x,b = dest_forall w in
         if is_imp b && is_comb(lhand b) && is_comb(rator(lhand b)) &&
            rator(rator(lhand b)) = `(<):num->num->bool` then
           X_GEN_TAC x THEN DISCH_TAC THEN
           S2N_CD5_INST_TAC x (rand(lhand b)) THEN S2N_CD5_MP_ASMS_TAC THEN
           S2N_CD5_SG_ANTS_TAC
         else NO_TAC
       else NO_TAC);
     W(fun (asl,w) ->
       if is_imp w then
         DISCH_TAC THEN S2N_CD5_MP_ASMS_TAC THEN S2N_CD5_SG_ANTS_TAC
       else NO_TAC);
     S2N_VAL_ARITH_TAC]) (asl,w);;

(* The facts of the connection at s0                                         *)

let S2N_CD5_SG_PRE_TAC =
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CD5_FIELDS_TAC
   [S2N_CD5_READ_BYTES64, `s2n_connection__config:num`;
    S2N_CD5_READ_BYTES64, `s2n_connection__security_policy_override:num`;
    S2N_CD5_READ_BYTES8, `s2n_connection__actual_protocol_version:num`;
    S2N_CD5_READ_BYTES32, `s2n_connection__mode:num`;
    S2N_CD5_READ_BYTES8, `s2n_connection__client_protocol_version:num`;
    S2N_CD5_READ_BYTES8, `s2n_connection__server_protocol_version:num`] THEN
  MAP_EVERY (fun (base,f) ->
    SUBGOAL_THEN
     (subst [base,`b:num`; f,`f:num->int64`]
       `!j. j < 4
            ==> read (memory :> bytes64(word_add conn (word(b + 8 * j)))) s0 =
                (f:num->int64) j`)
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && rhs(concl th) = `cc:num` then
          MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                        mk_binop `(+):num->num->num` base `8 * j`;
                        `s0:armstate`] S2N_CD5_READ_BYTES64) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `j < 4` THEN ARITH_TAC;
            DISCH_THEN SUBST1_TAC]
        else NO_TAC) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC])
   [`s2n_sg_curves:num`,`oldc:num->int64`;
    `s2n_sg_kem_groups:num`,`oldk:num->int64`] THEN
  S2N_CD5_REGION_BOUND_TAC `cw:num` 304 THEN
  S2N_CD5_PIECES_TAC 600 304 `cw:num` [8,8; 48,16; 80,72; 160,112];;

let S2N_CD5_SG_CALL_TAC post_conv =
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `ep:int64`; `kp:int64`; `nc:num`;
    `carr:int64`; `cp:num->int64`; `cid:num->int16`; `nk:num`;
    `garr:int64`; `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`;
    `kkm:num->int64`; `knid:num->int32`; `oldc:num->int64`;
    `oldk:num->int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `d:byte list`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; option_DISTINCT;
                  S2N_CD5_UNWIND; S2N_CD5_UNWIND1] THEN
  ANTS_TAC THENL [S2N_CD5_SG_ANTS_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    CONV_TAC(LAND_CONV(RATOR_CONV(RAND_CONV(ABS_CONV(post_conv asl)))))) THEN
  ARM_BIGSTEP_TAC S2N_CD5_SG_EXEC "s1" THEN
  S2N_CD5_WORDS_TO_BYTES_TAC `s1:armstate` THEN
  S2N_FINAL_TAC;;

let S2N_CD5_SG_LEAF0_TAC =
  S2N_CD5_SG_PRE_TAC THEN S2N_CD5_SG_CALL_TAC (K ALL_CONV) THEN
  S2N_CD5_END_TAC ALL_TAC;;

let S2N_CD5_SG_REGION_TAC =
  S2N_CD5_ASSEMBLE_TAC [8;8;8;8;8;8;16;8;8;72;8;112;8;8;8;8]
   (S2N_CD5_BOUND_TAC[s2n_cd5_sg_new_gcc13_O2; s2n_cd5_sg_region_gcc13_O2;
                      s2n_cd5_put8_gcc13_O2; LET_DEF; LET_END_DEF])
   (EXPAND_TAC "Y" THEN
    REWRITE_TAC[s2n_cd5_sg_new_gcc13_O2; s2n_cd5_sg_region_gcc13_O2;
                s2n_cd5_put8_gcc13_O2; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(TOP_DEPTH_CONV S2N_CD5_BYTES_PUT_CONV) THEN
    ASM_REWRITE_TAC[S2N_CD5_VAL_MOD; S2N_CD5_THE; option_DISTINCT]);;

let S2N_CD5_SG_POST_CONV asl =
  let chs = filter (fun th ->
                      can (find_term ((=) `ch:(num)option`)) (concl th))
                   (map snd asl) in
  REWRITE_CONV[LET_DEF; LET_END_DEF] THENC
  REWRITE_CONV(chs @ [option_DISTINCT; S2N_CD5_UNWIND1; S2N_CD5_THE]) THENC
  ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
  ONCE_DEPTH_CONV(fun t -> if is_comb t && rator t = `word:num->int64`
                           then RAND_CONV NUM_REDUCE_CONV t
                           else failwith "");;

let S2N_CD5_SG_LEAF1_TAC =
  S2N_CD5_SG_PRE_TAC THEN S2N_CD5_SG_CALL_TAC S2N_CD5_SG_POST_CONV THEN
  S2N_CD5_END_TAC S2N_CD5_SG_REGION_TAC;;

let S2N_CD5_CLIENT_SUPPORTED_GROUPS_RECV = prove
 (S2N_CD5_SG_STMT,
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let dnone = `s2n_get_supported_groups_gcc13_O2 d = NONE` in
  let leaf0 = S2N_CD5_SG_LEAF0_TAC in
  REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "env" (last cs)) THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  S2N_CD5_ENV_FACTS_TAC `(word(pc + got_s2n_ecc_curve_x25519):int64,8)` THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [split dnone THEN leaf0; ALL_TAC] THEN
  S2N_CD5_RESOLVE_TAC `~(config:int64 = word 0)` THEN
  S2N_CD5_ENV_FACTS_TAC `(config:int64,s2n_config_size)` THEN
  ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THENL [split dnone THEN leaf0; ALL_TAC] THEN
  S2N_CD5_RESOLVE_TAC `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)`
  THEN
  S2N_CD5_ENV_FACTS_TAC `(policy:int64,s2n_security_policy_size)` THEN
  S2N_CD5_ENV_FACTS_TAC `(kp:int64,s2n_kem_preferences_size)` THEN
  ASM_CASES_TAC `ep:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [split dnone THEN leaf0; ALL_TAC] THEN
  S2N_CD5_RESOLVE_TAC `~(ep:int64 = word 0)` THEN
  S2N_CD5_ENV_FACTS_TAC `(ep:int64,s2n_ecc_preferences_size)` THEN
  split dnone THENL [leaf0; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gs:int16 list` (X_CHOOSE_TAC `r:byte list`) o
    REWRITE_RULE[S2N_CD5_SOME; EXISTS_PAIR_THM] o
    check (fun th -> concl th = mk_neg dnone)) THEN
  ASM_REWRITE_TAC[S2N_CD5_THE] THEN
  REWRITE_TAC[s2n_cd5_sg_new_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC
   `ch = s2n_sg_kem_choice_gcc13_O2 nk
          (s2n_sg_kem_slot_gcc13_O2
            (33 < val(s2n_connection_protocol_version_gcc13_O2
                       actual mode cv sv))
            nc cid nk kg (s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid)
            kid gs oldk)
          (s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid)` THEN
  MP_TAC(ISPEC `ch:(num)option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k0:num`)) THEN
  ASM_REWRITE_TAC[S2N_CD5_THE; option_DISTINCT] THEN
  S2N_CD5_SG_LEAF1_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_signature_algorithms_recv (signature_algorithms).              *)
(* ------------------------------------------------------------------------- *)

let S2N_CD5_SA_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_signature_algorithms_recv"];;

let s2n_cd5_sa_region_gcc13_O2 = new_definition
 `s2n_cd5_sa_region_gcc13_O2 (d:byte list) cw =
    if ~(LENGTH d < 2) /\ ~(s2n_get_sig_scheme_list_gcc13_O2 d = NONE) /\
       ~(FST(s2n_cd5_the_gcc13_O2(s2n_get_sig_scheme_list_gcc13_O2 d)) = NONE)
    then s2n_sig_scheme_list_bytes_gcc13_O2 cw
          (s2n_cd5_the_gcc13_O2(FST(s2n_cd5_the_gcc13_O2
            (s2n_get_sig_scheme_list_gcc13_O2 d))))
    else cw`;;

let S2N_CD5_SA_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc cw d.
     s2n_extension_recv_recv_contract_gcc13_O2
      (word(pc + s2n_client_signature_algorithms_recv)) 512 pc
      tga mmf msf tlsb ea el ev conn cc
      (word_add conn
        (word s2n_connection__handshake_params__peer_sig_scheme_list)) 257
      cw d
      (~(LENGTH d < 2) /\ ~(s2n_get_sig_scheme_list_gcc13_O2 d = NONE))
      (s2n_cd5_sa_region_gcc13_O2 d cw)
      (if LENGTH d < 2 then S2N_ERR_STUFFER_OUT_OF_DATA
       else S2N_ERR_TOO_MANY_SIGNATURE_SCHEMES)`;;

let S2N_CD5_SA_LEAF_TAC =
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`conn:int64`;
    `word_add conn
      (word s2n_connection__handshake_params__peer_sig_scheme_list)
     :int64`;
    `stuffer:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `d:byte list`; `cw:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; option_DISTINCT;
                  S2N_CD5_UNWIND; S2N_CD5_UNWIND1] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD5_SA_EXEC "s1" THEN
  S2N_FINAL_TAC THEN S2N_CD5_END_TAC ALL_TAC;;

let S2N_CD5_CLIENT_SIGNATURE_ALGORITHMS_RECV = prove
 (S2N_CD5_SA_STMT,
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let leaf = S2N_CD5_SA_LEAF_TAC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_cd5_sa_region_gcc13_O2] THEN
  split `LENGTH(d:byte list) < 2` THENL [leaf; ALL_TAC] THEN
  split `s2n_get_sig_scheme_list_gcc13_O2 d = NONE` THENL [leaf; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:(int16 list)option`
    (X_CHOOSE_TAC `r:byte list`) o
    REWRITE_RULE[S2N_CD5_SOME; EXISTS_PAIR_THM] o check (fun th -> concl th =
    `~(s2n_get_sig_scheme_list_gcc13_O2 d = NONE)`)) THEN
  ASM_REWRITE_TAC[S2N_CD5_THE; option_DISTINCT] THEN
  MP_TAC(ISPEC `x:(int16 list)option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `ss:int16 list` SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[S2N_CD5_THE; option_DISTINCT] THEN leaf);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_alpn_recv (application_layer_protocol_negotiation).            *)
(* ------------------------------------------------------------------------- *)

let S2N_CD5_ALPN_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_client_alpn_recv"];;

(* The choice for the server's list sv and the client's data d (if the list  *)

(* is taken), and the results                                                *)

let s2n_cd5_alpn_select_gcc13_O2 = new_definition
 `s2n_cd5_alpn_select_gcc13_O2 (sv:byte list) (d:byte list) =
    s2n_alpn_select_gcc13_O2 (LENGTH sv) sv
     (s2n_cd5_the_gcc13_O2(FST(s2n_cd5_the_gcc13_O2
       (s2n_get_alpn_list_gcc13_O2 d))))`;;

let s2n_cd5_alpn_ok_gcc13_O2 = new_definition
 `s2n_cd5_alpn_ok_gcc13_O2 (osize:int32) (config:int64) (psize:int32) sv d <=>
    ~(osize = word 0 /\ config = word 0) /\
    (psize = word 0 \/
     ~(LENGTH d < 2) /\
     (FST(s2n_cd5_the_gcc13_O2(s2n_get_alpn_list_gcc13_O2 d)) = NONE \/
      ~(s2n_cd5_alpn_select_gcc13_O2 sv d = NONE)))`;;

let s2n_cd5_alpn_region_gcc13_O2 = new_definition
 `s2n_cd5_alpn_region_gcc13_O2 (osize:int32) (config:int64) (psize:int32)
     sv d cw =
    if ~(osize = word 0 /\ config = word 0) /\ ~(psize = word 0) /\
       ~(LENGTH d < 2) /\
       ~(FST(s2n_cd5_the_gcc13_O2(s2n_get_alpn_list_gcc13_O2 d)) = NONE) /\
       ~(s2n_cd5_alpn_select_gcc13_O2 sv d = NONE) /\
       ~(FST(s2n_cd5_the_gcc13_O2(s2n_cd5_alpn_select_gcc13_O2 sv d)) = NONE)
    then s2n_alpn_protocol_gcc13_O2 cw
          (s2n_cd5_the_gcc13_O2(FST(s2n_cd5_the_gcc13_O2
            (s2n_cd5_alpn_select_gcc13_O2 sv d))))
    else cw`;;

let S2N_CD5_ALPN_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc cw d osize config pdata psize sv
   mcf.
     word(cc DIV 2 EXP
       (8 * s2n_connection__application_protocols_overridden__size)) =
     osize:int32 /\
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     contained (word(pc + got_memcmp),8) (ea,el) /\
     (~(osize = word 0)
      ==> word(cc DIV 2 EXP
            (8 * s2n_connection__application_protocols_overridden)) =
          pdata /\
          psize = osize) /\
     (osize = word 0 /\ ~(config = word 0)
      ==> val config + s2n_config_size <= 2 EXP 64 /\
          contained (config,s2n_config_size) (ea,el)) /\
     (~(osize = word 0 /\ config = word 0)
      ==> ~(pdata = word 0) /\ val pdata + val psize < 2 EXP 64 /\
          contained (pdata,val psize) (ea,el)) /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
              (osize = word 0 /\ ~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__application_protocols))) s =
                   pdata /\
                   read (memory :> bytes32(word_add config
                          (word(s2n_config__application_protocols + 8))))
                        s = psize) /\
              (~(osize = word 0 /\ config = word 0)
               ==> read (memory :> bytelist(pdata,val psize)) s = sv))
     ==> s2n_extension_recv_recv_contract_gcc13_O2
          (word(pc + s2n_client_alpn_recv)) 512 pc
          tga mmf msf tlsb ea el ev conn cc
          (word_add conn (word s2n_connection__application_protocol)) 256
          cw d
          (s2n_cd5_alpn_ok_gcc13_O2 osize config psize sv d)
          (s2n_cd5_alpn_region_gcc13_O2 osize config psize sv d cw)
          (if osize = word 0 /\ config = word 0 then S2N_ERR_NULL
           else if LENGTH d < 2 then S2N_ERR_STUFFER_OUT_OF_DATA
           else S2N_ERR_BAD_MESSAGE)`;;

let S2N_CD5_ALPN_LEAF_TAC psz =
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_CD5_FIELDS_TAC
   [S2N_CD5_READ_BYTES32,
    `s2n_connection__application_protocols_overridden__size:num`;
    S2N_CD5_READ_BYTES64, `s2n_connection__config:num`;
    S2N_CD5_READ_BYTES64,
    `s2n_connection__application_protocols_overridden:num`]
  THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `osize:int32`;
    `config:int64`; `pdata:int64`; psz; `sv:byte list`; `cw:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`;
    `d:byte list`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `mcf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`]
   S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[s2n_alpn_prefs_gcc13_O2] THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; option_DISTINCT;
                  S2N_GET_ALPN_LIST_GCC13_O2_NONE;
                  S2N_CD5_UNWIND; S2N_CD5_UNWIND1] THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_CD5_ADDR_CONV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_CD5_NOT_ZERO_RANGE THEN
        EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_CD5_NOT_ZERO_RANGE THEN
        EXISTS_TAC `s2n_config_size:num` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC S2N_CD5_NOT_ZERO_PTR THEN
        EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    TRY(S2N_CD5_APART_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD5_ALPN_EXEC "s1" THEN
  S2N_FINAL_TAC THEN S2N_CD5_END_TAC ALL_TAC;;

let S2N_CD5_CLIENT_ALPN_RECV = prove
 (S2N_CD5_ALPN_STMT,
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let main psplit psz =
    let leaf = S2N_CD5_ALPN_LEAF_TAC psz in
    (if psplit then
       ASM_CASES_TAC `psize:int32 = word 0` THENL
        [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
         S2N_CD5_ALPN_LEAF_TAC `word 0:int32`;
         ASM_REWRITE_TAC[]]
     else ALL_TAC) THEN
    split `LENGTH(d:byte list) < 2` THENL [leaf; ALL_TAC] THEN
    MP_TAC(ISPEC `s2n_get_alpn_list_gcc13_O2 d` (cases "option")) THEN
    ASM_REWRITE_TAC[S2N_GET_ALPN_LIST_GCC13_O2_NONE; EXISTS_PAIR_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(byte list)option`
      (X_CHOOSE_TAC `r:byte list`)) THEN
    ASM_REWRITE_TAC[S2N_CD5_THE; s2n_cd5_alpn_select_gcc13_O2] THEN
    MP_TAC(ISPEC `x:(byte list)option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `cl:byte list` SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[S2N_CD5_THE; option_DISTINCT] THENL [leaf; ALL_TAC] THEN
    MP_TAC(ISPEC `s2n_alpn_select_gcc13_O2 (LENGTH(sv:byte list)) sv cl`
      (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:(byte list)option` (X_CHOOSE_TAC `r':byte list`)))
    THEN ASM_REWRITE_TAC[S2N_CD5_THE; option_DISTINCT] THENL
     [leaf; ALL_TAC] THEN
    MP_TAC(ISPEC `y:(byte list)option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `p:byte list` SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[S2N_CD5_THE; option_DISTINCT] THEN leaf in
  REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "env" (last cs)) THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_CD5_ENV_FACTS_TAC `(word(pc + got_memcmp):int64,8)` THEN
  REWRITE_TAC[s2n_cd5_alpn_ok_gcc13_O2; s2n_cd5_alpn_region_gcc13_O2] THEN
  ASM_CASES_TAC `osize:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [S2N_CD5_ALPN_LEAF_TAC `psize:int32`; ALL_TAC] THEN
    S2N_CD5_RESOLVE_WITH_TAC [ASSUME `osize:int32 = word 0`;
                              ASSUME `~(config:int64 = word 0)`] THEN
    S2N_CD5_ENV_FACTS_TAC `(config:int64,s2n_config_size)` THEN
    S2N_CD5_ENV_FACTS_TAC `(pdata:int64,val(psize:int32))` THEN
    main true `psize:int32`;
    ALL_TAC] THEN
  S2N_CD5_RESOLVE_WITH_TAC [ASSUME `~(osize:int32 = word 0)`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th =
    `psize:int32 = osize`)) THEN
  S2N_CD5_ENV_FACTS_TAC `(pdata:int64,val(osize:int32))` THEN
  ASM_REWRITE_TAC[] THEN main false `osize:int32`);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_max_frag_len_recv (max_fragment_length).                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CD5_MFL_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_max_frag_len_recv"];;

let S2N_CD5_MFL_SOME = prove
 (`!l. ~(l = [])
       ==> s2n_get_mfl_gcc13_O2 l =
           SOME((if val(HD l) <= 4 then SOME(HD l) else NONE),TL l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_get_mfl_gcc13_O2; tls_get_u8; NOT_CONS_NIL; HD; TL;
              tls_bind]);;

let s2n_cd5_mfl_region_gcc13_O2 = new_definition
 `s2n_cd5_mfl_region_gcc13_O2 (acc:int32) (d:byte list) cw =
    if bit 4 acc /\ ~(d = []) /\ val(HD d) <= 4
    then s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 cw 0 2
            (val(word(EL (val(HD d)) s2n_mfl_code_to_length_gcc13_O2):int16)))
          24 1 (val(HD d))
    else cw`;;

let S2N_CD5_MFL_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc cw d config acc.
     word(cc DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     word(cc DIV 2 EXP (8 * s2n_connection__out__blob__data)) =
     word 0:int64 /\
     ~(config = word 0) /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     contained (config,4) (ea,el) /\
     contained (word(pc + got_mfl_code_to_length),8) (ea,el) /\
     contained (word(pc + data_mfl_code_to_length),10) (ea,el) /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes32(word_add config
                     (word s2n_config__accept_mfl))) s = acc /\
              read (memory :> bytes64(word(pc + got_mfl_code_to_length))) s =
              word(pc + data_mfl_code_to_length) /\
              (!i. i < 5
                   ==> read (memory :> bytes16
                              (word(pc + data_mfl_code_to_length + 2 * i))) s =
                       word(EL i s2n_mfl_code_to_length_gcc13_O2)))
     ==> s2n_extension_recv_recv_contract_gcc13_O2
          (word(pc + s2n_client_max_frag_len_recv)) 512 pc
          tga mmf msf tlsb ea el ev conn cc
          (word_add conn
            (word s2n_connection__max_outgoing_fragment_length)) 25
          cw d (~(bit 4 acc /\ d = []))
          (s2n_cd5_mfl_region_gcc13_O2 acc d cw)
          S2N_ERR_STUFFER_OUT_OF_DATA`;;

let S2N_CD5_MFL_REGION_TAC =
  S2N_CD5_ASSEMBLE_TAC [2;22;1]
   (S2N_CD5_BOUND_TAC[])
   (EXPAND_TAC "Y" THEN
    CONV_TAC(TOP_DEPTH_CONV S2N_CD5_BYTES_PUT_CONV) THEN
    REWRITE_TAC[S2N_CD5_VAL_MOD] THEN ASM_REWRITE_TAC[]);;

let S2N_CD5_MFL_LEAF_TAC =
  ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "env" (MP_TAC o SPEC `s0:armstate`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CD5_FIELDS_TAC
   [S2N_CD5_READ_BYTES64, `s2n_connection__config:num`;
    S2N_CD5_READ_BYTES64, `s2n_connection__out__blob__data:num`] THEN
  S2N_CD5_REGION_BOUND_TAC `cw:num` 25 THEN
  S2N_CD5_PIECES_TAC 2064 25 `cw:num` [0,2; 2,22; 24,1] THEN
  SUBGOAL_THEN
   `read (memory :> bytes16(word_add conn (word 2064))) s0 =
    word(s2n_elp_bytes_gcc13_O2 cw 0 2) /\
    read (memory :> bytes8(word_add conn (word 2088))) s0 =
    word(s2n_elp_bytes_gcc13_O2 cw 24 1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[S2N_CD5_READ_WORDS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `config:int64`; `acc:int32`;
    `word(s2n_elp_bytes_gcc13_O2 cw 24 1):byte`;
    `word(s2n_elp_bytes_gcc13_O2 cw 0 2):int16`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `d:byte list`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_SIMP_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
               MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
               MODIFIABLE_UPPER_SIMD_REGS; option_DISTINCT;
               S2N_GET_MFL_GCC13_O2_NONE; S2N_CD5_MFL_SOME; S2N_CD5_UNWIND;
               S2N_CD5_UNWIND1] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD5_MFL_EXEC "s1" THEN
  S2N_CD5_WORDS_TO_BYTES_TAC `s1:armstate` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CD5_VAL_WORD_BYTES]) THEN
  S2N_FINAL_TAC THEN S2N_CD5_END_TAC S2N_CD5_MFL_REGION_TAC;;

let S2N_CD5_CLIENT_MAX_FRAG_LEN_RECV = prove
 (S2N_CD5_MFL_STMT,
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let leaf = S2N_CD5_MFL_LEAF_TAC in
  REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "env" (last cs)) THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_CD5_ENV_FACTS_TAC `(config:int64,4)` THEN
  S2N_CD5_ENV_FACTS_TAC `(word(pc + got_mfl_code_to_length):int64,8)` THEN
  S2N_CD5_ENV_FACTS_TAC `(word(pc + data_mfl_code_to_length):int64,10)` THEN
  REWRITE_TAC[s2n_cd5_mfl_region_gcc13_O2] THEN
  split `bit 4 (acc:int32)` THENL [ALL_TAC; leaf] THEN
  split `d:byte list = []` THENL [leaf; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_CD5_MFL_SOME] THEN
  split `val(HD(d:byte list)) <= 4` THEN leaf);;
