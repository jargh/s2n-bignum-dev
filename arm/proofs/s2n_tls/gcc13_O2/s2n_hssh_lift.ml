(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lift of s2n_server_hello_retry_send to the contract of the handlers   *)
(* of the messages that the server sends (s2n_hs_send_contract_rep of        *)
(* s2n_hsl_defs.ml) for the HelloRetryRequest (message type server_hello, sh *)
(* = F): the tactics of the proof of S2N_HSSH_HRR_SEND_CONTRACT in           *)
(* s2n_contracts_discharged_hssh.ml.                                         *)
(*                                                                           *)
(* The committed theorem (its CALLEES form, with the contracts of the        *)
(* callees replaced by the proved ones, in                                   *)
(* s2n_server_hello_retry_send_spec.ml; the callbacks of the extension lists *)
(* are those of s2n_hssh_hrr_callbacks_spec.ml, which keep AWS-LC's          *)
(* decoders) is instantiated at the ghosts that the invariant fixes (the     *)
(* connection, the secure parameters, the suite, the stuffer handshake.io,   *)
(* the hashes, the tables of the image), and HSL_LIFT_TAC (s2n_hsl_lift.ml)  *)
(* leaves two goals:                                                         *)
(*                                                                           *)
(*  - the antecedent (HSSH_HRR_ANT_TAC): the precondition of the contract    *)
(*    gives that of the theorem: the callbacks (HSSH_HRR_CB_TAC), the facts  *)
(*    about the connection (HSSH_HRR_CONN_TAC), the blocks of the allocator, *)
(*    the hashes and the data of the image;                                  *)
(*  - the consequent (HSSH_HRR_AFTER_TAC): the postcondition and the frame   *)
(*    of the theorem give those of the contract: the frame                   *)
(*    (HSSH_HRR_AF_FRAME_TAC) and the heap (HSSH_HRR_AF_HEAP_TAC); the bytes *)
(*    written, the cursors and the extension list of the message             *)
(*    (S2N_HSSH_HRR_EXTS); the parts of the invariant that the handler does  *)
(*    not describe, by the blindness of the foot to the regions written      *)
(*    (s2n_hssh_blind, HSSH_HRR_AF_BLIND_TAC; the decoders of AWS-LC's       *)
(*    region are those of the entry by the ties of the environment); the     *)
(*    handshake hashes (S2N_HSSH_INT_HASHES_HRR, from the postcondition of   *)
(*    the handler); the slots of the key exchange (S2N_HSSH_SLOT64); the     *)
(*    stuffer (S2N_HSSH_HRR_STUFFER); the abstract invariant                 *)
(*    (S2N_HSSH_INV_ABS_HRR, S2N_HSSH_CORE_HRR).                             *)
(*                                                                           *)
(* The part of the invariant that mentions the region (ka,kl) of AWS-LC is   *)
(* the one that the handler changes (it updates the digest contexts):        *)
(* s2n_hssh_hrr_foot (s2n_hssh_defs.ml) states the blindness of the rest of  *)
(* the invariant to the regions written up to the decoders that the handler  *)
(* keeps.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_hrr_flags_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_hrr_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_supported_iana_value_to_id_spec.ml";;

(* Ghost lemma, intro tactic *)
let S2N_HSSH_GHOST = prove
 (`!(f:A->B) step (P:A->bool) post frame.
     (!a. ensures step (\s. P s /\ f s = a) post frame)
     ==> ensures step P post frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let HSSH_GHOST_TAC v f =
  MATCH_MP_TAC(ISPEC f S2N_HSSH_GHOST) THEN X_GEN_TAC v THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BETA_CONV)) THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV o TOP_DEPTH_CONV)
    [GSYM CONJ_ASSOC];;

let HSSH_HRR_INTRO_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_hs_send_contract_rep] THEN
  MAP_EVERY X_GEN_TAC [`sp:int64`; `ra:int64`; `h:H`; `g:tls_ghost`;
                       `kepto:num list`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri;
                              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                              tls_g_inp]) THEN
  REWRITE_TAC[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R;
              tls_g_rest; tls_g_S; tls_g_inp] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `fl:tls_ev list = []`)) THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;


let S2N_HSSH_ENV_SLOTS_HRR = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 0xf8758))) s =
     (word (pc + 0x31e10):int64) /\
     read (memory :> bytes64(word(pc + 0xf8760))) s =
     (word (pc + 0x31ca4):int64) /\
     read (memory :> bytes64(word(pc + 0xf8768))) s =
     (word (pc + 0x32250):int64) /\
     read (memory :> bytes64(word(pc + 0xf8770))) s =
     (word (pc + 0x31bd0):int64) /\
     read (memory :> bytes64(word(pc + 0xf8778))) s =
     (word (pc + 0x31da0):int64) /\
     read (memory :> bytes64(word(pc + 0xf8780))) s =
     (word (pc + 0x31ba0):int64) /\
     read (memory :> bytes64(word(pc + 0xfb0c0))) s =
     (word (pc + 0xfb410):int64) /\
     read (memory :> bytes64(word(pc + 0xfb0c8))) s =
     (word (pc + 0xfb2a8):int64) /\
     read (memory :> bytes64(word(pc + 0xfb0d0))) s =
     (word (pc + 0xfb2f8):int64) /\
     read (memory :> bytes64(word(pc + 0xfb2b0))) s =
     (word (pc + 0x405d0):int64) /\
     read (memory :> bytes64(word(pc + 0xfb2c0))) s =
     (word (pc + 0x468e0):int64) /\
     read (memory :> bytes64(word(pc + 0xfb300))) s =
     (word (pc + 0x47eb0):int64) /\
     read (memory :> bytes64(word(pc + 0xfb310))) s =
     (word (pc + 0x45920):int64) /\
     read (memory :> bytes64(word(pc + 0xfb418))) s =
     (word (pc + 0x49340):int64) /\
     read (memory :> bytes64(word(pc + 0xfb428))) s =
     (word (pc + 0x45940):int64) /\
     read (memory :> bytes64(word(pc + 0xff6d8))) s =
     (imp "EVP_MD_CTX_reset":int64) /\
     read (memory :> bytes64(word(pc + 0xff910))) s =
     (imp "EVP_MD_CTX_copy_ex":int64) /\
     read (memory :> bytes64(word(pc + 0xff9a8))) s =
     (imp "EVP_MD_CTX_md":int64) /\
     read (memory :> bytes64(word(pc + 0xffa78))) s =
     (imp "EVP_DigestFinalXOF":int64) /\
     read (memory :> bytes64(word(pc + 0xffaf8))) s =
     (imp "EVP_MD_CTX_free":int64) /\
     read (memory :> bytes64(word(pc + 0xffc98))) s =
     (imp "EVP_DigestInit_ex":int64) /\
     read (memory :> bytes64(word(pc + 0xffca0))) s =
     (imp "EVP_MD_CTX_new":int64) /\
     read (memory :> bytes64(word(pc + 0xffcc0))) s =
     (imp "EVP_DigestFinal_ex":int64) /\
     read (memory :> bytes64(word(pc + 0xffd28))) s =
     (imp "memmove":int64) /\
     read (memory :> bytes64(word(pc + 0xffd30))) s =
     (imp "__tls_get_addr":int64) /\
     read (memory :> bytes64(word(pc + 0xffdb0))) s =
     (imp "EVP_DigestUpdate":int64) /\
     read (memory :> bytes64(word(pc + 0xffdd0))) s =
     (imp "memset":int64) /\
     read (memory :> bytes64(word(pc + 0xffde0))) s =
     (imp "EVP_MD_CTX_size":int64) /\
     read (memory :> bytes64(word(pc + 0x100148))) s =
     (word (pc + 0xfb0c0):int64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xf8758; 0xf8760; 0xf8768; 0xf8770; 0xf8778;
             0xf8780; 0xfb0c0; 0xfb0c8; 0xfb0d0; 0xfb2b0; 0xfb2c0; 0xfb300;
             0xfb310; 0xfb418; 0xfb428; 0xff6d8; 0xff910; 0xff9a8; 0xffa78;
             0xffaf8; 0xffc98; 0xffca0; 0xffcc0; 0xffd28; 0xffd30; 0xffdb0;
             0xffdd0; 0xffde0; 0x100148]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

let S2N_HSSH_CONTAINED_READ = prove
 (`!(x:int64) k (a:int64) n (s:armstate) (s':armstate).
     contained (x,k) (a,n) /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(x,k)) s' = read (memory :> bytes(x,k)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_BYTES_EQ; CONTAINED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "E")) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j. j < n /\ word_add (x:int64) (word i) =
                           word_add (a:int64) (word j)` MP_TAC THENL
   [USE_THEN "C" (MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "E" (MP_TAC o SPEC `j:num`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

let S2N_HSSH_TLS_U16 = prove
 (`!(a:byte) (b:byte). tls_u16 (word(256 * val a + val b):int16) = [a; b]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  MP_TAC(ISPEC `a:byte` VAL_BOUND) THEN MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `val(word(256 * val(a:byte) + val(b:byte)):int16) =
                256 * val a + val b` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE; APPEND]
    THEN
  SUBGOAL_THEN `(256 * val(a:byte) + val(b:byte)) DIV 256 = val a /\
                (256 * val(a:byte) + val(b:byte)) MOD 256 = val b`
   STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(a:byte) MOD 256 = val a` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_VAL]);;

let S2N_HSSH_VAL_BYTES8 = prove
 (`!(a:int64) (s:armstate).
     val(read (memory :> bytes8 a) s) = read (memory :> bytes(a,1)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES8; VAL_WORD; DIMINDEX_8]
    THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory (s:armstate)`]
                READ_BYTES_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN ACCEPT_TAC);;

let S2N_HSSH_BYTELIST2 = prove
 (`!(x:int64) (s:armstate).
     read (memory :> bytelist(x,2)) s =
     [read (memory :> bytes8 x) s;
      read (memory :> bytes8 (word_add x (word 1))) s]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[num_of_bytelist; S2N_HSSH_VAL_BYTES8] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`x:int64`; `1`; `1`; `read memory (s:armstate)`]
               READ_BYTES_COMBINE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let S2N_HSSH_HASHES_CONG = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx1:num->int64) (ctx2:num->int64)
    (bss1:num->byte list) (bss2:num->byte list) (wa:num) (wr:bool)
    (s:armstate).
     (!a. a <= 7 ==> ctx1 a = ctx2 a /\ bss1 a = bss2 a)
     ==> (s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx1 bss1 wa wr s <=>
          s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx2 bss2 wa wr s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
              s2n_handshake_hashes_ctxs_gcc13_O2] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
    MP_TAC(SPEC `3` th) THEN MP_TAC(SPEC `4` th) THEN MP_TAC(SPEC `5` th) THEN
    MP_TAC(SPEC `6` th) THEN MP_TAC(SPEC `7` th))) THEN
  REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_HASHES_CONG2 = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx1:num->int64) (ctx2:num->int64)
    (bss1:num->byte list) (bss2:num->byte list) (wa:num) (wr:bool)
    (s:armstate).
     (!a. a <= 7 ==> ctx1 a = ctx2 a /\ bss1 a = bss2 a)
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx1 bss1 wa wr s
         ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx2 bss2 wa wr s`,
  MESON_TAC[S2N_HSSH_HASHES_CONG]);;

(* The ghosts of the entry state *)
let hssh_hrr_ghosts = [
  `secure:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_connection__secure)))`;
  `cs:int64`, `read (memory :> bytes64 (secure:int64))`;
  `av:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    s2n_connection__actual_protocol_version)))`;
  `rcv:num`, `read (memory :> bytes(word_add (conn:int64) (word
    s2n_connection__extension_requests_received),3))`;
  `snt:num`, `read (memory :> bytes(word_add (conn:int64) (word
    s2n_connection__extension_requests_sent),3))`;
  `sidlen:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    s2n_connection__session_id_len)))`;
  `sid:byte list`, `read (memory :> bytelist (word_add (conn:int64) (word
    s2n_connection__session_id),val (sidlen:byte)))`;
  `cb0:byte`, `read (memory :> bytes8 (word_add (cs:int64) (word
    s2n_cipher_suite__iana_value)))`;
  `cb1:byte`, `read (memory :> bytes8 (word_add (cs:int64) (word
    (s2n_cipher_suite__iana_value + 1))))`;
  `prf:int32`, `read (memory :> bytes32 (word_add (cs:int64) (word
    s2n_cipher_suite__prf_alg)))`;
  `bdata:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_connection__handshake__io__blob__data)))`;
  `bsize:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__io__blob__size)))`;
  `rc:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__io__read_cursor)))`;
  `wc:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__io__write_cursor)))`;
  `hwm:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__io__high_water_mark)))`;
  `fl:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    s2n_connection__handshake__io__growable)))`;
  `chr:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    s2n_connection__handshake__client_hello_received)))`;
  `chp:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    s2n_connection__client_hello__parsed)))`;
  `cc:num`, `read (memory :> bytes(conn:int64,s2n_connection_size))`;
  `sm:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__state_machine)))`;
  `htype:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__handshake_type)))`;
  `mn:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__message_number)))`;
  `hs:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_connection__handshake__hashes)))`;
  `rq1:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    (s2n_connection__handshake__required_hash_algs + 1))))`;
  `rq2:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    (s2n_connection__handshake__required_hash_algs + 2))))`;
  `rq3:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    (s2n_connection__handshake__required_hash_algs + 3))))`;
  `rq4:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    (s2n_connection__handshake__required_hash_algs + 4))))`;
  `rq5:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    (s2n_connection__handshake__required_hash_algs + 5))))`;
  `rq6:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    (s2n_connection__handshake__required_hash_algs + 6))))`;
  `ctx0:int64`, `read (memory :> bytes64 (word_add (hs:int64) (word (440 +
    32))))`;
  `ctx1:int64`, `read (memory :> bytes64 (word_add (hs:int64) (word 32)))`;
  `ctx2:int64`, `read (memory :> bytes64 (word_add (hs:int64) (word (56 +
    32))))`;
  `ctx3:int64`, `read (memory :> bytes64 (word_add (hs:int64) (word (112 +
    32))))`;
  `ctx4:int64`, `read (memory :> bytes64 (word_add (hs:int64) (word (168 +
    32))))`;
  `ctx5:int64`, `read (memory :> bytes64 (word_add (hs:int64) (word (224 +
    32))))`;
  `ctx6:int64`, `read (memory :> bytes64 (word_add (hs:int64) (word (280 +
    32))))`;
  `ctx7:int64`, `read (memory :> bytes64 (word_add (hs:int64) (word (336 +
    32))))`;
  `wa32:int32`, `read (memory :> bytes32 (word_add (hs:int64) (word (440 +
    8))))`;
  `wr8:byte`, `read (memory :> bytes8 (word_add (hs:int64) (word (440 +
    12))))`;
  `m:num`, `read (memory :> bytes(ka:int64,kl))`;
  `dv:num`, `read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))`;
  `u:byte`, `read (memory :> bytes8 (word(pc +
    data_s2n_in_unit_test_value)))`];;

(* The ghost tactic and the instantiated theorem *)
let hssh_hrr_ghosts = hssh_hrr_ghosts @ [
  `curve:int64`, `read (memory :> bytes64 (word_add conn (word
    s2n_ecdhe_server_curve)))`;
  `ciana:int16`, `read (memory :> bytes16 curve)`;
  `kg:int64`, `read (memory :> bytes64 (word_add conn (word
    s2n_kss_pq_skg)))`;
  `ini:int64`, `read (memory :> bytes64 (word_add conn (word
    s2n_connection__initial)))`];;

let HSSH_HRR_GHOSTS_TAC =
  EVERY (map (fun (v,f) -> HSSH_GHOST_TAC v f) hssh_hrr_ghosts);;

let hssh_hrr_thm =
  let th =
    S2N_HSSH_HRR_FLAGS_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  SPECL
   [`conn:int64`; `secure:int64`; `cs:int64`; `av:byte`; `sidlen:byte`;
    `sid:byte list`; `word(256 * val (cb0:byte) + val (cb1:byte)):int16`;
      `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `chr:byte`; `chp:byte`; `cc:num`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `3`; `word(pc + data_hello_retry_request_extensions):int64`;
    `\j. word(pc + EL j [data_s2n_server_supported_versions_extension;
                         data_s2n_server_cookie_extension;
                         data_s2n_server_key_share_extension]):int64`;
    `\j. EL j [word 43; word 44; word 51]:int16`;
    `\j. EL j [word 1; word 0; word 1]:byte`;
    `\j. EL j [word 0; word 34; word 34]:int16`;
    `\j. s2n_shrc_send_gcc13_O2 pc j`;
    `\j. s2n_shrc_should_gcc13_O2 pc j`;
    `\j. s2n_shrc_b_gcc13_O2 cc u j`;
    `\(j:num) (kx:num). kx = s2n_extension_send_bytes_gcc13_O2 cc
        s2n_connection__kex_params s2n_connection__kex_params_size`;
    `\j. s2n_shrc_l_gcc13_O2 cc [] ciana j`;
    `\j. s2n_shrc_d_gcc13_O2 cc [] ciana j`;
    `rcv:num`; `snt:num`; `hs:int64`; `prf:int32`;
    `tls_suite_prf (word(256 * val (cb0:byte) + val (cb1:byte)):int16)`;
    `\a. EL a [word 0; rq1; rq2; rq3; rq4; rq5; rq6; word 0]:byte`;
    `\a. EL a [ctx0; ctx1; ctx2; ctx3; ctx4; ctx5; ctx6; ctx7]:int64`;
    `\a. if a = tls_suite_prf (word(256 * val (cb0:byte) + val
      (cb1:byte)):int16) /\
           ~(tls_ev_msgs tr = [])
        then s2n_absorbed (H a) (tls_ev_msgs tr) [] else []`;
    `val(wa32:int32)`; `~(wr8:byte = word 0)`; `mds:num->int64`;
    `H:tls_hashf`; `HL:num->num`; `m:num`; `pc:num`; `ra:int64`; `sp:int64`;
    `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
    `imp "memset":int64`; `imp "EVP_MD_CTX_copy_ex":int64`;
    `imp "EVP_MD_CTX_md":int64`; `imp "EVP_MD_CTX_size":int64`;
    `imp "EVP_DigestFinal_ex":int64`; `imp "EVP_DigestFinalXOF":int64`;
    `imp "EVP_DigestUpdate":int64`; `imp "EVP_MD_CTX_reset":int64`;
    `imp "EVP_DigestInit_ex":int64`; `imp "EVP_MD_CTX_new":int64`;
    `imp "EVP_MD_CTX_free":int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `mo:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `word(pc + libs2n_data):int64`;
    `libs2n_data_size:num`; `dv:num`; `dv:num`] th;;

(* The antecedent goal and its pre facts *)
let HSSH_HRR_SETUP_TAC =
  HSSH_HRR_INTRO_TAC THEN HSSH_HRR_GHOSTS_TAC THEN HSL_LIFT_TAC hssh_hrr_thm
    THEN
  CONJ_TAC;;

let HSSH_HRR_ANT0_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC;;

let HSSH_HRR_FACTS1_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_inv_send_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[S2N_HSL_INV_SPLIT; S2N_HSSH_REST_SPLIT;
        s2n_hssh_rest_nh; S2N_HSSH_CORE_SPLIT] th) else NO_TAC);;

(* Facts from the invariant, the hypotheses and the foot *)
let HSSH_HRR_FACTS0_TAC =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_hssh_hrr_foot" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_hrr_foot] th)
    else NO_TAC) THEN
  W(fun (asl,_) ->
    let inv = snd(find (fun (_,th) -> hsl_is_app "s2n_srv_inv_send_in" th &&
                 not(is_forall(concl th))) asl) in
    let hyps = filter (fun (_,th) -> is_forall(concl th) &&
                 hsl_is_app "s2n_srv_inv_send_in" th) asl in
    let reg = snd(find (fun (_,th) -> hsl_is_app "s2n_hssh_regions" th) hyps)
    and hinv = snd(find (fun (_,th) -> hsl_is_app "s2n_hssh_hrr_inv" th) hyps)
    in
    let g0 = `TlsGhost ss tr [] ri ro R rest S inp` in
    let sp3 th = SPECL [`h:H`; g0; `s:armstate`] th in
    let pos = snd(find (fun (_,th) -> hsl_is_app "s2n_hssh_hrr_pos" th) asl) in
    MP_TAC(MP (sp3 reg) inv) THEN
    MP_TAC(MP (sp3 hinv) (CONJ inv pos)) THEN
    STRIP_TAC THEN STRIP_TAC);;

(* Unfold the entry facts *)
let hssh_find p asl = snd(find (fun (_,th) -> p th) asl);;

let HSSH_HRR_FACTS2_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_mem_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_mem_in] th) else NO_TAC) THEN
  W(fun (asl,_) ->
    let env = hssh_find (fun th -> hsl_is_app "s2n_srv_env" th &&
                                   not(is_forall(concl th))) asl in
    let hd_ = hssh_find (fun th -> is_forall(concl th) &&
                  hsl_is_app "s2n_hssh_data" th) asl in
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSSH_ENV_SLOTS_HRR env) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_data]
      (MP (SPEC `s:armstate` hd_) env)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env] env)) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_regions" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_regions; LET_DEF; LET_END_DEF] th)
     else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_hrr_inv" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_hrr_inv; s2n_hssh_hrr_conn;
        s2n_hssh_hrr_ch; LET_DEF; LET_END_DEF; tls_g_tr] th)
     else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_hrr_pos" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_hrr_pos; tls_g_tr] th)
     else NO_TAC);;

(* Library contracts, the trace, and the easy goals *)
let HSSH_HRR_FACTS3_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_lib_prims" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_lib_prims; s2n_lib_digest] th)
     else NO_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "tr" with _ -> false)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_tr; tls_g_ri; tls_g_rest; tls_g_fl;
                              tls_g_ss; tls_g_ro; tls_g_R; tls_g_S;
                              tls_g_inp]);;

let HSSH_HRR_EASY_TAC =
  FIRST[FIRST_ASSUM ACCEPT_TAC; REFL_TAC];;

(* Rewrite the facts with the ghost equations *)
let hssh_is_ghost_eq th =
  try let c = concl th in
      is_eq c && is_var(rhs c) &&
      fst(dest_const(rator(rator(lhs c)))) = "read" &&
      rand(lhs c) = `s:armstate`
  with _ -> false;;

let HSSH_HRR_FACTS4_TAC =
  W(fun (asl,_) ->
    let gh = map snd (filter (fun (_,th) -> hssh_is_ghost_eq th) asl) in
    let ghc = map concl gh in
    RULE_ASSUM_TAC(fun th ->
      if mem (concl th) ghc then th
      else if hsl_is_app "s2n_lib_prims" th then th
      else
        let rules = [WORD_ADD_0] @ gh in
        try REWRITE_RULE rules th with _ -> th));;

(* Normalisation of the addresses of the image *)
let HSSH_PC_NORM_CONV =
  let inner = TRY_CONV(REWRITE_CONV[GSYM ADD_ASSOC]) THENC
              DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV) in
  fun tm ->
    match tm with
      Comb(Const("word",_),n) when (try is_binary "+" n with Failure _ ->
        false) &&
        free_in `pc:num` n ->
          let th = RAND_CONV inner tm in
          if rhs(concl th) = tm then failwith "HSSH_PC_NORM_CONV: no change"
          else th
    | _ -> failwith "HSSH_PC_NORM_CONV";;

let HSSH_NORM_RULE = CONV_RULE(DEPTH_CONV HSSH_PC_NORM_CONV);;
let HSSH_NORM_TAC = CONV_TAC(DEPTH_CONV HSSH_PC_NORM_CONV);;

let HSSH_HRR_FACTS5_TAC =
  RULE_ASSUM_TAC(fun th ->
    if hsl_is_app "s2n_lib_prims" th || hsl_is_app "s2n_lib_ties" th then th
    else try HSSH_NORM_RULE th with Failure _ -> th);;

(* The goals of the antecedent, one tactic each *)
let hssh_arith facts =
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
      if concl th = t then MP_TAC th else NO_TAC)) facts THEN ARITH_TAC;;

let hssh_ghost_of v = fun th ->
  try is_eq(concl th) && rhs(concl th) = v with Failure _ -> false;;

let HSSH_HRR_G0 = hssh_arith [`sk + n <= val(sp:int64)`; `65776 <= sk + n`];;
let HSSH_HRR_G1 = ARITH_TAC;;

(* cc is the bytes of the connection *)
let HSSH_HRR_G6 =
  FIRST_ASSUM(fun th ->
    if hssh_ghost_of `cc:num` th then SUBST1_TAC(SYM th) else NO_TAC) THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `read memory (s:armstate)`]
                READ_BYTES_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN DISCH_THEN ACCEPT_TAC;;

let HSSH_HRR_G11 =
  REWRITE_TAC[S2N_HSSH_BYTELIST2; S2N_HSSH_TLS_U16] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[];;

let HSSH_HRR_G12 =
  REWRITE_TAC[s2n_server_extensions_list_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN HSSH_NORM_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let HSSH_HRR_G17 = HSSH_NORM_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* the cipher suite is one of the three static ones *)
let HSSH_HRR_SUITE_CASES post_tac =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(rator(rator(concl th)))) = "MEM" &&
        rand(rator(concl th)) = `cs:int64`
    with Failure _ -> false)) THEN
  REWRITE_TAC[MEM] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; S2N_HSSH_BYTELIST2; CONS_11]) THEN
  HSSH_HRR_FACTS5_TAC THEN HSSH_HRR_FACTS4_TAC THEN
  TRY(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && mem `cb0:byte` (frees(concl th))
    then STRIP_ASSUME_TAC th else NO_TAC)) THEN
  post_tac;;

let HSSH_SUBST_VAR v =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = v with Failure _ -> false));;

let HSSH_EVAL_CONV =
  DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV ORELSEC EL_CONV);;

let HSSH_HRR_PRF post =
  HSSH_HRR_SUITE_CASES
   (HSSH_SUBST_VAR `prf:int32` THEN HSSH_SUBST_VAR `cb0:byte` THEN
    HSSH_SUBST_VAR `cb1:byte` THEN
    REWRITE_TAC[tls_suite_prf; s2n_hmac_hash_algs_gcc13_O2;
                s2n_hash_digest_sizes_gcc13_O2] THEN
    CONV_TAC(HSSH_EVAL_CONV) THEN post);;

let HSSH_HRR_G2 = HSSH_HRR_PRF (REWRITE_TAC[]);;

let HSSH_HRR_FACTS6_TAC =
  SUBGOAL_THEN
   `contained (word_sub (sp:int64) (word 65776),65776)
              (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = `65776 <= sk + n` then ACCEPT_TAC th
                            else NO_TAC);
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      FIRST_ASSUM(fun th -> if concl th = `sk + n <= val(sp:int64)` then
                              MP_TAC th else NO_TAC) THEN ARITH_TAC];
    ALL_TAC];;

let HSSH_HRR_G4 =
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_hash_sizes_law]) THEN
  HSSH_HRR_PRF (ASM_REWRITE_TAC[]);;

let HSSH_HRR_NOV5 =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
   EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN CONJ_TAC
     THENL
    [FIRST_ASSUM ACCEPT_TAC;
     FIRST[FIRST_ASSUM ACCEPT_TAC;
           (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
            FIRST_ASSUM ACCEPT_TAC)]]);;

let HSSH_HRR_NOV = HSL_NOVLIST_TAC;;

let HSSH_HRR_G9 =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[s2n_shrc_send_gcc13_O2; s2n_shrc_should_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV(HSSH_PC_NORM_CONV ORELSEC NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[];;

let HSSH_HRR_G10 =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[];;

let HSSH_HRR_G16 =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_hashes" th then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_int_hashes; LET_DEF; LET_END_DEF] th)
    else NO_TAC) THEN
  HSSH_HRR_FACTS4_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_handshake_hashes_gcc13_O2" th then
      MP_TAC th THEN MATCH_MP_TAC S2N_HSSH_HASHES_CONG2
    else NO_TAC);;

let HSSH_HRR_G16b =
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/
                a = 6 \/ a = 7` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `P:tls_prims` with Failure _ -> false)) THEN
  REWRITE_TAC[s2n_prims_of; tls_p_H; s2n_conn_suite; s2n_rd_be16; WORD_ADD_0]
    THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  RULE_ASSUM_TAC(fun th ->
    if hssh_is_ghost_eq th then CONV_RULE(DEPTH_CONV NUM_RED_CONV) th
    else th) THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC EL_CONV)) THEN
  REWRITE_TAC[COND_CLAUSES; ARITH] THEN
  ASM_REWRITE_TAC[];;

(* The live blocks of the connection *)
let S2N_HSSH_CORE_NH_SEC = prove
 (`!pc ka kl blkv aeadv cipv kv (P:tls_prims) cfg (conn:int64) live (h:H) g
    (s:armstate).
     s2n_hssh_core_nh pc ka kl blkv aeadv cipv kv P cfg conn live h g s
     ==> ~(read (memory :> bytes64
                 (word_add conn (word s2n_connection__secure))) s = word 0) /\
         ~(read (memory :> bytes64
                 (word_add conn (word s2n_connection__initial))) s =
           word 0) /\
         ~(read (memory :> bytes64
                 (word_add conn (word s2n_connection__secure))) s =
           read (memory :> bytes64
                 (word_add conn (word s2n_connection__initial))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hssh_core_nh; s2n_int_aead; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* apply the implications whose antecedent is an assumption *)
let HSSH_DETACH_TAC =
  W(fun (asl,_) ->
    let facts = map (fun (_,th) -> th) asl in
    let ims = filter (fun th -> is_imp(concl th)) facts in
    let pairs = mapfilter (fun im ->
      let a = lhand(concl im) in
      let p = find (fun th -> concl th = a) facts in
      MP im p) ims in
    MAP_EVERY ASSUME_TAC pairs);;

let HSSH_HRR_FACTS7_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hsl_hio_ok" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] th)
     else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_heap" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_heap; LET_DEF; LET_END_DEF] th)
     else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_hssh_core_nh" th then
     STRIP_ASSUME_TAC(MATCH_MP S2N_HSSH_CORE_NH_SEC th) else NO_TAC) THEN
  HSSH_HRR_FACTS4_TAC THEN HSSH_DETACH_TAC;;

(* Block facts and the atoms of disjointness *)
let S2N_HSSH_HASHES_NZ = prove
 (`!pc mds mdr ka kl (P:tls_prims) (conn:int64) ms fl (s:armstate).
     s2n_int_hashes pc mds mdr ka kl P conn ms fl s
     ==> ~(read (memory :> bytes64
                  (word_add conn (word s2n_connection__handshake__hashes))) s =
           word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hashes; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let hssh_is_mem_live h th =
  try let c = concl th in
      fst(dest_const(rator(rator c))) = "MEM" &&
      is_pair(rand(rator c)) && rand c = `(live:H->(int64#num)list) h`
  with Failure _ -> false;;

let HSSH_HRR_FACTS8_TAC =
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_int_hashes" th then
     ASSUME_TAC(MATCH_MP S2N_HSSH_HASHES_NZ th) else NO_TAC) THEN
  HSSH_HRR_FACTS4_TAC THEN HSSH_DETACH_TAC THEN HSSH_DETACH_TAC THEN
  hsl_with_asm (hsl_is_app "allocator_model") (fun th ->
    hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      STRIP_ASSUME_TAC(MP (SPECL [`h:H`; `s:armstate`]
        (CONJUNCT1(REWRITE_RULE[allocator_model] th))) hr))) THEN
  W(fun (asl,_) ->
    let allth = snd(find (fun (_,th) -> hsl_is_all_live_blocks th) asl) in
    let mems = filter (hssh_is_mem_live `h:H`) (map snd asl) in
    MAP_EVERY (fun memth ->
      STRIP_ASSUME_TAC(hsl_blockfacts allth memth (lhand(concl memth))))
        mems);;

(* The fields of the invariant and the atoms of disjointness *)
(* s2n_srv_fields_in has a disjunction since D1b-xii (the protocol version   *)
(* is 0, 33 or 34): the conjuncts are assumed one by one, not split into     *)
(* cases                                                                     *)
let rec hssh_all_conjuncts th =
  if is_conj(concl th) then
    hssh_all_conjuncts(CONJUNCT1 th) @ hssh_all_conjuncts(CONJUNCT2 th)
  else [th];;

let HSSH_HRR_FACTS9_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_fields_in" th then
     MAP_EVERY ASSUME_TAC
       (hssh_all_conjuncts
         (REWRITE_RULE[s2n_srv_fields_in; LET_DEF; LET_END_DEF] th))
     else NO_TAC) THEN
  HSSH_HRR_FACTS4_TAC;;

let hssh_is_ex_contained_any th =
  try let c = concl th in
      fst(dest_const(rator(rator c))) = "EX" &&
      is_pair(rand(rand(rator c))) && rand c = `regions:(int64#num)list`
  with Failure _ -> false;;

let HSSH_HRR_BLOCKS_TAC =
  W(fun (asl,_) ->
    let alls = filter hsl_is_all_nov_regions (map snd asl) in
    let exs = filter hssh_is_ex_contained_any (map snd asl) in
    MAP_EVERY (fun a -> MAP_EVERY (fun ex ->
      ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex a))) exs)
        alls);;

(* The connection facts of the antecedent *)
let S2N_HSSH_CS_CONTAINED = prove
 (`!pc (cs:int64) k n.
     MEM cs [word(pc + data_s2n_tls13_aes_128_gcm_sha256);
             word(pc + data_s2n_tls13_aes_256_gcm_sha384);
             word(pc + data_s2n_tls13_chacha20_poly1305_sha256)] /\
     k + n <= 104
     ==> contained (word_add cs (word k),n)
                   (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ASM_ARITH_TAC);;

let hssh_vwl64 = INST_TYPE [`:64`,`:N`] VAL_WORD_LE;;

let S2N_HSSH_CS_NOWRAP = prove
 (`!pc (cs:int64).
     MEM cs [word(pc + data_s2n_tls13_aes_128_gcm_sha256);
             word(pc + data_s2n_tls13_aes_256_gcm_sha384);
             word(pc + data_s2n_tls13_chacha20_poly1305_sha256)] /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64
     ==> val cs + 104 <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  MP_TAC(MP (SPECL [`pc + data_s2n_tls13_aes_128_gcm_sha256`;
                    `pc + data_s2n_tls13_aes_128_gcm_sha256`] hssh_vwl64)
            (SPEC `pc + data_s2n_tls13_aes_128_gcm_sha256` LE_REFL)) THEN
  MP_TAC(MP (SPECL [`pc + data_s2n_tls13_aes_256_gcm_sha384`;
                    `pc + data_s2n_tls13_aes_256_gcm_sha384`] hssh_vwl64)
            (SPEC `pc + data_s2n_tls13_aes_256_gcm_sha384` LE_REFL)) THEN
  MP_TAC(MP (SPECL [`pc + data_s2n_tls13_chacha20_poly1305_sha256`;
                    `pc + data_s2n_tls13_chacha20_poly1305_sha256`] hssh_vwl64)
            (SPEC `pc + data_s2n_tls13_chacha20_poly1305_sha256` LE_REFL)) THEN
  ASM_ARITH_TAC);;

(* Facts about the stuffer, the room, atoms of disjointness *)
let S2N_HSSH_ROOM_HRR = prove
 (`!cc (ciana:int16).
     s2n_elsg_room_gcc13_O2 (\j. s2n_shrc_l_gcc13_O2 cc [] ciana j) 3 = 18`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ARITH_RULE `2 = SUC 1`;
              ARITH_RULE `1 = SUC 0`; s2n_elsg_room_gcc13_O2;
              s2n_shrc_l_gcc13_O2; s2n_shrc_sv_gcc13_O2; tls_cookie;
              tls_vector; tls_key_share_hello_retry_request;
              tls_supported_versions_server; LENGTH_APPEND; LENGTH_TLS_UINT;
              LENGTH_TLS_U16; LENGTH; EL; HD; TL] THEN
  ARITH_TAC);;


let S2N_HSSH_CHOICE_CH = prove
 (`!cfg (conn:int64) (ms:(byte list)list) (s:armstate).
     s2n_int_choice cfg conn ms s /\ ~(ms = [])
     ==> ?ch. tls_ms_ch ms = SOME ch /\
              tls_suite_legal cfg ch (s2n_conn_suite conn s) /\
              tls_group_legal cfg ch
               (read (memory :> bytes16 (read (memory :> bytes64
                 (word_add conn (word
                   (s2n_connection__kex_params__server_ecc_evp_params +
                    s2n_ecc_evp_params__negotiated_curve)))) s)) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) then
    MP_TAC(MP th (ASSUME `~(ms:(byte list)list = [])`)) else NO_TAC) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC) (K ALL_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_rel_choice] o
    check (fun th -> has_const_named "s2n_rel_choice" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ch:tls_client_hello` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ch:tls_client_hello` THEN ASM_REWRITE_TAC[]);;

(* The connection goal of the antecedent *)
let hssh_b_conn = `(conn:int64,4280)`
and hssh_b_sec = `(secure:int64,952)`
and hssh_b_ini = `(ini:int64,952)`
and hssh_b_hs = `(hs:int64,496)`
and hssh_b_bd = `(bdata:int64,val(bsize:int32))`;;

let HSSH_PAIR_NOV_TAC b1 b2 neq_tac =
  hsl_with_asm hsl_is_pairwise_nov (fun pw ->
   hsl_with_asm (hsl_is_mem_of (fst(dest_pair b1))) (fun m1 ->
   hsl_with_asm (hsl_is_mem_of (fst(dest_pair b2))) (fun m2 ->
     SUBGOAL_THEN (mk_neg(mk_eq(b1,b2))) (fun neq ->
       ASSUME_TAC(MATCH_MP S2N_HSL_PAIRWISE_NONOV
         (CONJ pw (CONJ m1 (CONJ m2 neq))))) THENL [neq_tac; ALL_TAC])));;

let HSSH_NEQ_SIZES =
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
  REWRITE_TAC[];;

let HSSH_NEQ_PTR a b =
  REWRITE_TAC[PAIR_EQ] THEN
  FIRST_ASSUM(fun th -> if concl th = mk_neg(mk_eq(b,a)) ||
                           concl th = mk_neg(mk_eq(a,b)) then MP_TAC th
                        else NO_TAC) THEN
  MESON_TAC[];;

let hssh_stack_tm = `(word_sub (sp:int64) (word (sk + n)),sk + n)`;;

let HSSH_STACK_FACTS_TAC =
  W(fun (asl,_) ->
    let cth = snd(find (fun (_,th) -> concl th =
      `contained (word_sub (sp:int64) (word 65776),65776)
                 (word_sub sp (word (sk + n)),sk + n)`) asl) in
    let facts = filter (fun th ->
      try let c = concl th in
          fst(dest_const(rator(rator c))) = "nonoverlapping" &&
          (lhand c = hssh_stack_tm || rand c = hssh_stack_tm)
      with Failure _ -> false) (map snd asl) in
    MAP_EVERY (fun th ->
      let c = concl th in
      let th' = if rand c = hssh_stack_tm then th
                else CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) th in
      ASSUME_TAC (MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cth th'))) facts);;

let HSSH_HRR_CONN_PRE_TAC =
  DISCH_TAC THEN HSSH_HRR_FACTS4_TAC THEN HSSH_HRR_FACTS7_TAC THEN
  HSSH_HRR_FACTS8_TAC THEN HSSH_HRR_FACTS9_TAC THEN HSSH_HRR_BLOCKS_TAC THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_bd (HSSH_NEQ_PTR `conn:int64`
    `bdata:int64`) THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_sec HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_hs HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_sec hssh_b_bd (HSSH_NEQ_PTR `secure:int64`
    `bdata:int64`) THEN
  HSSH_PAIR_NOV_TAC hssh_b_sec hssh_b_hs HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_hs hssh_b_bd (HSSH_NEQ_PTR `hs:int64` `bdata:int64`)
    THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_ini HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_ini hssh_b_hs HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_ini hssh_b_bd (HSSH_NEQ_PTR `ini:int64`
    `bdata:int64`) THEN
  HSSH_PAIR_NOV_TAC hssh_b_sec hssh_b_ini (HSSH_NEQ_PTR `secure:int64`
    `ini:int64`) THEN
  HSSH_STACK_FACTS_TAC;;

let HSSH_ATOM0 =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
         NONOVERLAPPING_TAC;
         (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN NONOVERLAPPING_TAC)];;

let HSSH_NOVLIST = REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSSH_ATOM0;;

let HSSH_CS_ATOM =
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size:num)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_CS_CONTAINED THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
    HSSH_ATOM0];;

let HSSH_CS_NOVLIST = REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSSH_CS_ATOM;;

let HSSH_J3 post_tac =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN post_tac;;

(* The slices of the bytes of the connection *)
let S2N_HSSH_CC_SLICE = prove
 (`!(conn:int64) (cc:num) off k (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\ off + k <= 4280
     ==> read (memory :> bytes(word_add conn (word off),k)) s =
         s2n_extension_send_bytes_gcc13_O2 cc off k`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (4280 - off) k = k` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_HSSH_VAL_BYTES32 = prove
 (`!(a:int64) (s:armstate).
     val(read (memory :> bytes32 a) s) = read (memory :> bytes(a,4)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES32; VAL_WORD;
                                  DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `4`; `read memory (s:armstate)`]
                READ_BYTES_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN ACCEPT_TAC);;

let S2N_HSSH_CC_VAL32 = prove
 (`!(conn:int64) (cc:num) off (x:int32) (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\ off + 4 <= 4280 /\
     read (memory :> bytes32 (word_add conn (word off))) s = x
     ==> s2n_extension_send_bytes_gcc13_O2 cc off 4 = val x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_HSSH_VAL_BYTES32] THEN
  MP_TAC(SPECL [`conn:int64`; `cc:num`; `off:num`; `4`; `s:armstate`]
               S2N_HSSH_CC_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let S2N_HSSH_CC_SLOT = prove
 (`!(conn:int64) (cc:num) off (v:int64) (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\
     592 <= off /\ off + 8 <= 592 + 440 /\
     read (memory :> bytes64 (word_add conn (word off))) s = v
     ==> s2n_hssh_slot (s2n_extension_send_bytes_gcc13_O2 cc 592 440) off = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `cc:num`; `592`; `440`; `s:armstate`]
               S2N_HSSH_CC_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_hssh_slot; READ_COMPONENT_COMPOSE; READ_BYTES_DIV;
              S2N_HSL_READ_BYTES64] THEN
  SUBGOAL_THEN `word_add (word_add conn (word 592)) (word(off - 592)):int64 =
                word_add conn (word off)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `2 EXP 64 = 2 EXP (8 * 8)` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (440 - (off - 592)) 8 = 8` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `MIN 8 8 = 8`]);;

(* The callbacks goal *)
let S2N_HSSH_PCWORD_NZ = prove
 (`!pc c. pc + c < 2 EXP 64 /\ ~(c = 0) ==> ~(word(pc + c):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(pc + c) MOD 2 EXP 64 = pc + c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let hssh_hrr_keep_inst =
  ISPECL
   [`pc:num`; `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
    `imp "memset":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `dv:num`; `ka:int64`; `kl:num`;
    `conn:int64`; `cc:num`; `curve:int64`; `kg:int64`; `ciana:int16`;
    `ciana:int16`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
    `u:byte`; `[]:byte list`]
   S2N_HSSH_HRR_KEEP_KCALLBACKS_GCC13_O2;;

let S2N_HSSH_READ_BYTES16 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSSH_CURVE_FACTS = prove
 (`!pc (curve:int64).
     MEM curve [word(pc + data_s2n_ecc_curve_x25519);
                word(pc + data_s2n_ecc_curve_secp521r1);
                word(pc + data_s2n_ecc_curve_secp384r1);
                word(pc + data_s2n_ecc_curve_secp256r1)] /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64
     ==> ~(curve = word 0) /\
         contained (curve,2) (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC S2N_HSSH_PCWORD_NZ THEN
     (CONJ_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]);
     MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC]));;

let S2N_HSSH_CC_WORD32 = prove
 (`!(conn:int64) (cc:num) off (x:int32) (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\ off + 4 <= 4280 /\
     read (memory :> bytes32 (word_add conn (word off))) s = x
     ==> word(cc DIV 2 EXP (8 * off)):int32 = x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES32] THEN
  MP_TAC(SPECL [`conn:int64`; `cc:num`; `off:num`; `4`; `s:armstate`]
               S2N_HSSH_CC_SLICE) THEN
  ASM_REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Stuffer facts, the choice and the secure branch *)

let hssh_has_1872 th =
  can (find_term (fun t -> t = `word 1872:int64`)) (concl th);;

let HSSH_HRR_FACTS10_TAC =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_int_stuffer" th && hssh_has_1872 th then
      STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                      GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_io_msg" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_io_msg; LENGTH;
        ARITH_RULE `SUC(SUC(SUC(SUC 0))) = 4`] th)
    else NO_TAC) THEN
  HSSH_HRR_FACTS4_TAC;;

let HSSH_HRR_FACTS11_TAC =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_hssh_core_nh" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_core_nh; tls_g_tr; tls_g_fl;
        tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
        tls_g_inp] th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_int_choice" th && not(is_forall(concl th)) then
      let th1 = REWRITE_RULE[APPEND_NIL; tls_ev_msgs] th in
      let nn = EQT_ELIM(REWRITE_CONV[NOT_CONS_NIL]
                 `~([m1:byte list] = [])`) in
      MP_TAC(MATCH_MP S2N_HSSH_CHOICE_CH (CONJ th1 nn))
    else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `ch:tls_client_hello` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tls_msg_ch m1 = SOME (ch:tls_client_hello)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_ms_ch [m1] = SOME (ch:tls_client_hello)` then
        MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[tls_ms_ch; tls_last_dec; tls_orelse];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `tls_msg_ch m1 = SOME (ch:tls_client_hello)` then
      STRIP_ASSUME_TAC(MATCH_MP S2N_HSSH_MSG_CH th) else NO_TAC);;

let HSSH_HRR_7Q =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[tls_ev_msgs; S2N_ABSORBED_NIL; S2N_HSSH_TRANSCRIPT_1;
              NOT_CONS_NIL; LENGTH] THEN
  REPEAT CONJ_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[LENGTH] THEN
  (FIRST[ARITH_TAC;
         hssh_arith [`LENGTH(m1:byte list) < 2 EXP 24 + 4`]]);;

let HSSH_HRR_7I =
  REWRITE_TAC[S2N_HSSH_ROOM_HRR] THEN
  SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `wc:int32 = word 4` then
       (SUBST1_TAC th THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV) else NO_TAC);
    ALL_TAC] THEN
  hssh_arith [`val(wc:int32) = 4`; `val(sidlen:byte) <= 32`;
              `1024 <= val(bsize:int32)`];;


(* The antecedent of the keep lemma for the callbacks *)
let HSSH_HRR_CB_NZ_CURVE =
  FIRST_ASSUM(fun th ->
    if concl th = `MEM (curve:int64) [word(pc + data_s2n_ecc_curve_x25519);
                word(pc + data_s2n_ecc_curve_secp521r1);
                word(pc + data_s2n_ecc_curve_secp384r1);
                word(pc + data_s2n_ecc_curve_secp256r1)]` then
      FIRST_ASSUM(fun th2 ->
        if concl th2 = `pc + libs2n_data + libs2n_data_size <= 2 EXP 64` then
          STRIP_ASSUME_TAC(MATCH_MP S2N_HSSH_CURVE_FACTS (CONJ th th2))
        else NO_TAC)
    else NO_TAC);;

let hssh_cc_fact =
  `read (memory :> bytes(conn:int64,4280)) s = cc`;;

let HSSH_HRR_CB_SLOT off v =
  MP_TAC(SPECL [`conn:int64`; `cc:num`; off; v; `s:armstate`]
               S2N_HSSH_CC_SLOT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                            else NO_TAC);
      CONJ_TAC THENL [ARITH_TAC; CONJ_TAC THENL [ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC]]];
    DISCH_THEN ACCEPT_TAC];;

let HSSH_HRR_CB_VAL32 off x =
  MP_TAC(SPECL [`conn:int64`; `cc:num`; off; x; `s:armstate`]
               S2N_HSSH_CC_VAL32) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                            else NO_TAC);
      CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC];;

let HSSH_HRR_CB_KEEP x k cont_tac =
  MP_TAC(SPECL [x; k; `word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
                `s:armstate`; `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [cont_tac; FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC];;

let S2N_HSSH_READ_BYTES0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytes(a,0)) s = 0`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `0`; `read memory (s:armstate)`]
                READ_BYTES_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let HSSH_HRR_CB_CSIZE0 =
  SUBGOAL_THEN `s2n_shrc_csize_gcc13_O2 cc = word 0` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_shrc_csize_gcc13_O2] THEN
    MP_TAC(SPECL [`conn:int64`; `cc:num`; `4072`; `word 0:int32`;
                  `s:armstate`] S2N_HSSH_CC_WORD32) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                              else NO_TAC);
        CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let HSSH_HRR_CB_FORALL =
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                  s' =
                read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                  s` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    HSSH_HRR_CB_KEEP `curve:int64` `2` (FIRST_ASSUM ACCEPT_TAC) THEN
    SUBGOAL_THEN `read (memory :> bytes16 (curve:int64)) s' =
                  read (memory :> bytes16 curve) s` MP_TAC THENL
     [REWRITE_TAC[S2N_HSSH_READ_BYTES16] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    HSSH_HRR_CB_KEEP `word(pc + data_tls13_handshakes):int64` `32768`
      (MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC) THEN
    ASM_REWRITE_TAC[];
    HSSH_HRR_CB_KEEP `word(pc + data_handshakes):int64` `32768`
      (MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC) THEN
    ASM_REWRITE_TAC[];
    HSSH_HRR_CB_KEEP `word(pc + data_s2n_in_unit_test_value):int64` `1`
      (MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC) THEN
    SUBGOAL_THEN `read (memory :> bytes8 (word(pc +
      data_s2n_in_unit_test_value):int64)) s' =
                  read (memory :> bytes8 (word(pc +
                    data_s2n_in_unit_test_value))) s` MP_TAC THENL
     [REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    HSSH_HRR_CB_CSIZE0 THEN
    ASM_REWRITE_TAC[VAL_WORD_0; READ_BYTELIST_EQ_BYTES; LENGTH;
                    num_of_bytelist; S2N_HSSH_READ_BYTES0]];;


let hssh_cb_v =
  `s2n_els_snt_gcc13_O2 (\j:num. EL j [word 43; word 44; word 51]:int16)
     (\j:num. EL j [word 1; word 0; word 1]:byte)
     (\j:num. EL j [word 0; word 34; word 34]:int16)
     (\j:num. s2n_shrc_b_gcc13_O2 cc u j) av rcv snt j`;;

let HSSH_HRR_CB_J3 post =
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `j < 3`)) THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN post;;

let HSSH_HRR_CB_NZ =
  MATCH_MP_TAC S2N_HSSH_PCWORD_NZ THEN
  (CONJ_TAC THENL
    [hssh_arith [`pc + libs2n_data + libs2n_data_size <= 2 EXP 64`];
     ARITH_TAC]);;

let HSSH_HRR_CB_FIN =
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [hssh_cb_v; `j:num`] (REWRITE_RULE[COND_ID] th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[];
    HSSH_HRR_CB_J3 (REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM]);
    HSSH_HRR_CB_J3 HSSH_HRR_CB_NZ;
    HSSH_HRR_CB_J3 (REWRITE_TAC[s2n_shrc_should_gcc13_O2] THEN
             CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
             HSSH_HRR_CB_NZ);
    HSSH_HRR_CB_J3 (REWRITE_TAC[s2n_shrc_send_gcc13_O2] THEN
             CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
             HSSH_HRR_CB_NZ)];;

(* The antecedent of the lift, assembled *)
let HSSH_HRR_CB_TAC =
  HSSH_HRR_FACTS4_TAC THEN HSSH_HRR_FACTS7_TAC THEN HSSH_HRR_FACTS8_TAC THEN
  HSSH_HRR_FACTS9_TAC THEN HSSH_HRR_CB_NZ_CURVE THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN MP_TAC hssh_hrr_keep_inst THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      HSL_NOWRAP_TAC `conn:int64`;
      ASM_REWRITE_TAC[];
      HSSH_HRR_CB_SLOT `600` `curve:int64`;
      HSSH_HRR_CB_SLOT `664` `kg:int64`;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      hssh_arith [`val(mn:int32) < 30`];
      HSSH_HRR_CB_VAL32 `2060` `sm:int32`;
      HSSH_HRR_CB_VAL32 `2028` `htype:int32`;
      HSSH_HRR_CB_VAL32 `2032` `mn:int32`;
      HSSH_HRR_G6;
      DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      HSSH_HRR_CB_CSIZE0 THEN ASM_REWRITE_TAC[];
      HSSH_HRR_CB_FORALL];
    HSSH_HRR_CB_FIN];;

let HSSH_HRR_CONN_TAC =
  HSSH_HRR_CONN_PRE_TAC THEN HSSH_HRR_FACTS10_TAC THEN
  HSSH_HRR_FACTS11_TAC THEN
  REPEAT CONJ_TAC THENL
   [HSL_NOWRAP_TAC `conn:int64`;
    FIRST_ASSUM ACCEPT_TAC;
    hssh_arith [`val(mn:int32) < 30`];
    HSSH_NOVLIST;
    HSSH_NOVLIST;
    HSSH_J3 HSSH_NOVLIST;
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(SPEC `pc:num` S2N_HSSH_CS_NOWRAP) THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      HSSH_NOVLIST;
      HSSH_CS_NOVLIST;
      HSSH_CS_NOVLIST;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      HSSH_HRR_7I;
      REWRITE_TAC[S2N_HSSH_ROOM_HRR] THEN ARITH_TAC;
      HSL_NOWRAP_TAC `bdata:int64`;
      HSSH_NOVLIST;
      HSSH_J3 HSSH_NOVLIST;
      FIRST_ASSUM ACCEPT_TAC;
      HSL_NOWRAP_TAC `hs:int64`;
      HSSH_NOVLIST;
      HSSH_HRR_7Q]];;

let HSSH_HRR_ANT_TAC =
  HSSH_HRR_ANT0_TAC THEN HSSH_HRR_FACTS0_TAC THEN HSSH_HRR_FACTS1_TAC THEN
  HSSH_HRR_FACTS2_TAC THEN HSSH_HRR_FACTS3_TAC THEN HSSH_HRR_FACTS4_TAC THEN
  HSSH_HRR_FACTS5_TAC THEN HSSH_HRR_FACTS6_TAC THEN
  REPEAT CONJ_TAC THEN TRY HSSH_HRR_EASY_TAC THENL
   [HSSH_HRR_G0;
    HSSH_HRR_G1;
    HSSH_HRR_G2;
    HSSH_HRR_PRF (REWRITE_TAC[]);
    HSSH_HRR_G4;
    HSSH_HRR_CB_TAC;
    HSSH_HRR_G6;
    HSSH_HRR_NOV5;
    HSSH_HRR_NOV;
    HSSH_HRR_NOV;
    HSSH_HRR_CONN_TAC;
    HSSH_HRR_G11;
    HSSH_HRR_G12;
    HSSH_HRR_G12;
    HSSH_HRR_G9;
    HSSH_HRR_G10;
    HSSH_HRR_G16 THEN HSSH_HRR_G16b;
    HSSH_HRR_G17; HSSH_HRR_G17; HSSH_HRR_G17;
    HSSH_HRR_G17; HSSH_HRR_G17; HSSH_HRR_G17];;

(* D1b-xv: the key object of the curve of the server's KEM group is NULL    *)
(* once a hello is the last message and no ServerHello is sent (the pending  *)
(* clause of s2n_int_kex); the s2n_int_fresh of the trace with the           *)
(* HelloRetryRequest has it as a conclusion (premise true there)             *)
let S2N_HSSH_KEX_760 = prove
 (`!(P:tls_prims) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
    (conn:int64) (m1:byte list) (ss:byte list) (s:armstate).
     s2n_int_kex P ka kl kv conn [m1] [] ss s /\
     ~(m1 = []) /\ HD m1 = tls_msg_client_hello /\ ~tls_sent_sh [m1]
     ==> read (memory :> bytes64 (word_add conn (word s2n_kem_srv_pkey))) s =
         word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_kex; s2n_fl_msg; LET_DEF; LET_END_DEF; TLS_DEC_TYPED_NIL;
              tls_opt_all; NOT_CLAUSES; LAST; NOT_CONS_NIL] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MESON_TAC[]);;

let S2N_HSSH_CORE_HRR = prove
 (`!(pc:num) (ka:int64) (kl:num) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (ss:byte list)
    (m1:byte list) (ri:tls_rec list) (ro:tls_rec list) (R:byte list)
    (rest:byte list) (S:byte list) (inp:byte list) (hrr:byte list)
    (sh:tls_server_hello) (s:armstate).
     s2n_hssh_core_nc pc ka kl blkv aeadv cipv kv P cfg conn live h
       (TlsGhost ss [EvMsg T m1] [] ri ro R rest S inp) s /\
     s2n_int_ch conn live h [m1;hrr] s /\
     ro = [] /\ ~(m1 = []) /\ ~(hrr = []) /\
     ~(HD hrr = tls_msg_client_hello) /\ ~(HD hrr = tls_msg_certificate) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello hrr = SOME sh /\
     tls_sh_is_hrr sh /\ tls_sh_suite sh = s2n_conn_suite conn s /\
     read (memory :> bytes64 (word_add conn (word
       (s2n_connection__kex_params__server_ecc_evp_params +
        s2n_ecc_evp_params__evp_pkey)))) s = word 0 /\
     read (memory :> bytes64 (word_add conn (word
       (s2n_connection__kex_params__client_ecc_evp_params +
        s2n_ecc_evp_params__evp_pkey)))) s = word 0 /\
     HD m1 = tls_msg_client_hello /\ tls_hello_retry_request hrr /\
     ~bit 4 (read (memory :> bytes8 (word_add conn
       (word s2n_connection__client_hello__callback_invoked))) s) /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__kex_params__client_ecc_evp_params))) s =
     word 0 /\
     ~bit 0 (read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__client_hello_received))) s) /\
     read (memory :> bytes (word_add conn
       (word s2n_connection__extension_requests_received),3)) s = 0 /\
     ~bit s2n_connection__handshake__renegotiation_bit
       (read (memory :> bytes8 (word_add conn
         (word s2n_connection__handshake__renegotiation))) s)
     ==> s2n_hssh_core_nh pc ka kl blkv aeadv cipv kv P cfg conn live h
          (TlsGhost ss [EvMsg T m1] [EvMsg F hrr] ri ro R rest S inp) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_core_nc" th then
    MP_TAC th else NO_TAC) THEN
  REWRITE_TAC[S2N_HSSH_CORE_NC_SPLIT; s2n_hssh_core_nc; tls_g_tr; tls_g_fl;
              tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              tls_g_inp; APPEND_NIL; TLS_EV_MSGS_APPEND_MSG; tls_ev_msgs;
              APPEND] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `tls_g_out P (TlsGhost ss [EvMsg T m1] [EvMsg F hrr] ri ro R
                                      rest S inp) =
                tls_g_out P (TlsGhost ss [EvMsg T m1] [] ri ro R rest S inp)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_OUT_HRR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_sid conn [m1;hrr] s <=> s2n_int_sid conn [m1] s`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `[m1:byte list]`; `hrr:byte list`;
                  `s:armstate`] S2N_HSSH_SID_HRR) THEN
    ASM_REWRITE_TAC[APPEND; NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh [m1:byte list; hrr]` ASSUME_TAC THENL
   [MP_TAC(SPECL [`m1:byte list`; `hrr:byte list`; `sh:tls_server_hello`]
                 S2N_HSSH_SENT_SH_HRR) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh [m1:byte list]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SENT_SH_NO_SH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_misc conn (TlsGhost ss [EvMsg T m1] [EvMsg F hrr]
                                    ri ro R rest S inp) s <=>
                s2n_int_misc conn (TlsGhost ss [EvMsg T m1] [] ri ro R rest
                                    S inp) s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_MISC_HRR THEN
    REWRITE_TAC[tls_ev_msgs; APPEND; NOT_CONS_NIL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_choice cfg conn [m1;hrr] s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `[m1:byte list]`;
                  `hrr:byte list`; `sh:tls_server_hello`; `s:armstate`]
                 S2N_HSSH_CHOICE_HRR) THEN
    ASM_REWRITE_TAC[APPEND; NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word s2n_kem_srv_pkey)))
         (s:armstate) = word 0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `ka:int64`; `kl:num`;
                  `kv:num->int64->kex_obj option`; `conn:int64`;
                  `m1:byte list`; `ss:byte list`; `s:armstate`]
                 S2N_HSSH_KEX_760) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_fresh (conn:int64) [m1;hrr] (s:armstate)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_FRESH_HRR THEN EXISTS_TAC `sh:tls_server_hello` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_kex P ka kl kv conn [m1;hrr] [EvMsg F hrr] ss s`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `ka:int64`; `kl:num`;
                  `kv:num->int64->kex_obj option`; `conn:int64`;
                  `[m1:byte list]`; `hrr:byte list`; `sh:tls_server_hello`;
                  `ss:byte list`; `s:armstate`] S2N_HSSH_KEX_HRR) THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_heap pc cfg conn (live:H->(int64#num)list) (h:H)
                  [m1;hrr] s <=>
                s2n_int_heap pc cfg conn live h [m1] s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                  `live:H->(int64#num)list`; `h:H`; `[m1:byte list]`;
                  `hrr:byte list`; `s:armstate`] S2N_INT_HEAP_APPEND) THEN
    ASM_REWRITE_TAC[APPEND; NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_scheme pc conn [m1;hrr] s <=>
                s2n_int_scheme pc conn [m1] s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `conn:int64`; `[m1:byte list]`; `hrr:byte list`;
                  `s:armstate`] S2N_HSSH_SCHEME_APPEND) THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_out pc conn (live:H->(int64#num)list) (h:H)
                  (TlsGhost ss [EvMsg T m1] [EvMsg F hrr] ri ro R rest S inp)
                  s <=>
                s2n_int_out pc conn live h
                  (TlsGhost ss [EvMsg T m1] [] ri ro R rest S inp) s`
   ASSUME_TAC THENL [REWRITE_TAC[s2n_int_out; tls_g_S]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `ro:tls_rec list = []` then ALL_TAC
                          else NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* RFC side: the hashes of the connection in the memory-reading form *)
let S2N_HSSH_HASHES_FACTS = prove
 (`!pc mds mdr m (hs:int64) ctx bss wa wr (s:armstate).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> val(read (memory :> bytes32 (word_add hs (word (440 + 8)))) s) =
         wa /\
         ((~(read (memory :> bytes8 (word_add hs (word (440 + 12)))) s =
             word 0)) <=> wr) /\
         (!a. a <= 7
              ==> read (memory :> bytes64 (word_add hs (word
                    (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s =
                  ctx a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `wa <= 8` then ASSUME_TAC th
                          else NO_TAC) THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_CASES_TAC `wr:bool` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/
                  a = 6 \/ a = 7` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[]]);;

let S2N_HSSH_HASHES_NORM = prove
 (`!pc mds mdr m (hs:int64) ctx bss wa wr (s:armstate).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs
           (\a. read (memory :> bytes64 (word_add hs (word
                 (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s)
           bss
           (val(read (memory :> bytes32 (word_add hs (word (440 + 8)))) s))
           (~(read (memory :> bytes8 (word_add hs (word (440 + 12)))) s =
              word 0)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_HSSH_HASHES_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E1")
    (CONJUNCTS_THEN2 (LABEL_TAC "E2") (LABEL_TAC "E3"))) THEN
  USE_THEN "E1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "E2" (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    hsl_is_app "s2n_handshake_hashes_gcc13_O2" th)) THEN
  MATCH_MP_TAC S2N_HSSH_HASHES_CONG2 THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  USE_THEN "E3" (fun th -> ASSUME_TAC(MP (SPEC `a:num` th)
                                          (ASSUME `a <= 7`))) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_BSS_HRR = prove
 (`!(H:num->byte list->byte list) (m1:byte list) (hrr:byte list) (ha:num)
    (rq1:byte) (rq2:byte) (rq3:byte) (rq4:byte) (rq5:byte) (rq6:byte)
    (rq7:byte).
     (ha = 4 \/ ha = 5) /\ ~(m1 = []) /\ ~(hrr = []) /\
     tls_hello_retry_request hrr /\
     (~(rq1 = word 0) <=> 1 = ha) /\ (~(rq2 = word 0) <=> 2 = ha) /\
     (~(rq3 = word 0) <=> 3 = ha) /\ (~(rq4 = word 0) <=> 4 = ha) /\
     (~(rq5 = word 0) <=> 5 = ha) /\ (~(rq6 = word 0) <=> 6 = ha) /\
     (~(rq7 = word 0) <=> 7 = ha)
     ==> !a. a <= 7
             ==> s2n_shrrt_bss_gcc13_O2
                  (\a. EL a [word 0; rq1; rq2; rq3; rq4; rq5; rq6; word 0])
                  ha
                  (tls_message_hash (H ha)
                    (if ha = ha /\ ~([m1] = [])
                     then s2n_absorbed (H ha) [m1] [] else []))
                  (\a. if a = ha /\ ~([m1] = [])
                       then s2n_absorbed (H a) [m1] [] else []) a =
                 (\a. if a = ha /\ ~([m1] = [])
                      then s2n_absorbed (H a) [m1] [EvMsg F hrr] else []) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MP_TAC(SPECL [`(H:num->byte list->byte list) (ha:num)`; `m1:byte list`;
                `hrr:byte list`] S2N_ABSORBED_HRR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_ABSORBED_NIL; S2N_HSSH_TRANSCRIPT_1; NOT_CONS_NIL] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `ha:num` with Failure _ -> false)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ; NOT_CLAUSES]) THEN
  (SUBGOAL_THEN `a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/
                a = 6 \/ a = 7` MP_TAC THENL
    [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `a <= 7`)) THEN
     ARITH_TAC; ALL_TAC]) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[s2n_shrrt_bss_gcc13_O2; s2n_conn_hash_updated_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[ARITH_EQ; APPEND; NOT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The lift of s2n_server_hello_retry_send: the postcondition (lemmas)       *)
(* ------------------------------------------------------------------------- *)


(* Postcondition: the bytes outside the footprint are kept *)
let S2N_HSSH_BYTE8_MEM = prove
 (`!(a:int64) (s:armstate). read (memory :> bytes8 a) s = read memory s a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES8; READ_COMPONENT_COMPOSE; READ_BYTES_1;
              WORD_VAL]);;

let S2N_HSSH_ALL_NOV_SUB = prove
 (`!(W:(int64#num)list) (x:int64) k i.
     ALL (nonoverlapping (x,k)) W /\ i < k /\ k < 2 EXP 64
     ==> ALL (nonoverlapping (word_add x (word i),1)) W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ALL (nonoverlapping (x:int64,k:num)) (W:(int64#num)list)`)
    THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `w:int64#num` THEN
  DISCH_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(x:int64,k:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_ARITH_TAC;
    ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HSSH_AGREE_BYTES = prove
 (`!(W:(int64#num)list) (x:int64) k (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (x,k)) W /\ k < 2 EXP 64
     ==> read (memory :> bytes(x,k)) s' = read (memory :> bytes(x,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add x (word i))) s' =
    read (memory :> bytes8 (word_add x (word i))) s` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC S2N_HSSH_ALL_NOV_SUB THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_HSSH_BYTE8_MEM]]);;

let hssh_agree_tm =
  `!a:int64. ALL (nonoverlapping (a,1)) (W:(int64#num)list)
            ==> read (memory :> bytes8 a) (s':armstate) =
                read (memory :> bytes8 a) (s:armstate)`;;

let S2N_HSSH_AGREE64 = prove
 (`!(W:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (a,8)) W
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `a:int64`; `8`; `s:armstate`;
                `s':armstate`] S2N_HSSH_AGREE_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
    THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES64] THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_AGREE32 = prove
 (`!(W:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (a,4)) W
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `a:int64`; `4`; `s:armstate`;
                `s':armstate`] S2N_HSSH_AGREE_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
    THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES32] THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_AGREE16 = prove
 (`!(W:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (a,2)) W
     ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `a:int64`; `2`; `s:armstate`;
                `s':armstate`] S2N_HSSH_AGREE_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
    THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_HSSH_READ_BYTES16] THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_AGREE8 = prove
 (`!(W:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (a,1)) W
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  MESON_TAC[]);;

let S2N_HSSH_BYTELIST_APPEND = prove
 (`!(a:int64) (l1:byte list) (l2:byte list) (s:armstate).
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s = l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_HSSH_NOT_NOV_CONTAINED = prove
 (`!(a:int64) (b:int64) n. ~nonoverlapping (a,1) (b,n)
                           ==> contained (a,1) (b,n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo; CONTAINED; DIMINDEX_64;
              NOT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
    STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `i':num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = 0 /\ i' = 0` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[WORD_ADD_0; ADD_0] THEN
  SUBGOAL_THEN `word_add b (word j):int64 = word(val b + j)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  MP_TAC(REWRITE_RULE[CONG; ADD_0] (ASSUME `(val (a:int64) + 0 == val (b:int64)
    + j) (mod (2 EXP 64))`)) THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_HSSH_ALL_EX_NOV = prove
 (`!(l:(int64#num)list) (W:(int64#num)list) (y:int64#num).
     ALL (\r. EX (contained r) W) l /\ ALL (nonoverlapping y) W
     ==> ALL (nonoverlapping y) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `W:(int64#num)list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `W:(int64#num)list` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HSSH_AGREE_KEX = prove
 (`!(FR1:(int64#num)list) (kb:int64) (kn:num) (FR2:(int64#num)list)
    (W:(int64#num)list) (s:armstate) (s':armstate).
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r)
                     (APPEND FR1 (CONS (kb,kn) FR2)))) s s' /\
     read (memory :> bytes(kb,kn)) s' = read (memory :> bytes(kb,kn)) s /\
     ALL (\r. EX (contained r) W) (APPEND FR1 FR2)
     ==> !a. ALL (nonoverlapping (a,1)) W
             ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `nonoverlapping (a:int64,1) (kb:int64,kn:num)` THENL
   [MP_TAC(SPECL [`APPEND (FR1:(int64#num)list) (CONS (kb:int64,kn:num)
     (FR2:(int64#num)list))`; `a:int64`;
                  `s:armstate`; `s':armstate`]
                 (CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`APPEND (FR1:(int64#num)list) (FR2:(int64#num)list)`;
         `W:(int64#num)list`;
                       `(a:int64,1)`] S2N_HSSH_ALL_EX_NOV) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[ALL_APPEND; ALL] THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL [`a:int64`; `kb:int64`; `kn:num`]
                 S2N_HSSH_NOT_NOV_CONTAINED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:int64`; `1`; `kb:int64`; `kn:num`; `s:armstate`;
                  `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* Postcondition: the extensions of the HelloRetryRequest *)
let S2N_HSSH_CC_WORD8 = prove
 (`!(conn:int64) (cc:num) off (x:byte) (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\ off + 1 <= 4280 /\
     read (memory :> bytes8 (word_add conn (word off))) s = x
     ==> word(cc DIV 2 EXP (8 * off)):byte = x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN
  MP_TAC(SPECL [`conn:int64`; `cc:num`; `off:num`; `1`; `s:armstate`]
               S2N_HSSH_CC_SLICE) THEN
  ASM_REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSSH_ELS_EXTS3 = prove
 (`!(iana:num->int16) (resp:num->byte) (minv:num->int16) (b:num->bool)
    (d:num->byte list) (av:byte) (rcv:num).
     s2n_els_exts_gcc13_O2 iana resp minv b d av rcv 3 =
     APPEND (APPEND (if s2n_els_sent_gcc13_O2 (iana 0) (resp 0) (minv 0)
                         (b 0) av rcv then [iana 0,d 0] else [])
                    (if s2n_els_sent_gcc13_O2 (iana 1) (resp 1) (minv 1)
                         (b 1) av rcv then [iana 1,d 1] else []))
            (if s2n_els_sent_gcc13_O2 (iana 2) (resp 2) (minv 2)
                 (b 2) av rcv then [iana 2,d 2] else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`;
              s2n_els_exts_gcc13_O2; APPEND]);;

let S2N_HSSH_HRR_EXTS = prove
 (`!(cc:num) (u:byte) (av:byte) (rcv:num) (ciana:int16) (d:num->byte list).
     av = word 34 /\
     (word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)):byte) =
     av /\
     (word(cc DIV 2 EXP (8 * s2n_connection__server_protocol_version)):byte) =
     word 34 /\
     s2n_shrc_csize_gcc13_O2 cc = word 0 /\
     ODD (rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 43)) /\
     ODD (rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 51)) /\
     (!j. j < 3 /\
          s2n_els_sent_gcc13_O2 (EL j [word 43; word 44; word 51])
            (EL j [word 1; word 0; word 1]) (EL j [word 0; word 34; word 34])
            (s2n_shrc_b_gcc13_O2 cc u j) av rcv
          ==> s2n_shrc_d_gcc13_O2 cc [] ciana j (d j) /\
              LENGTH (d j) = s2n_shrc_l_gcc13_O2 cc [] ciana j)
     ==> s2n_server_extensions_gcc13_O2
           (s2n_els_exts_gcc13_O2 (\j. EL j [word 43; word 44; word 51])
             (\j. EL j [word 1; word 0; word 1])
             (\j. EL j [word 0; word 34; word 34])
             (\j. s2n_shrc_b_gcc13_O2 cc u j) d av rcv 3) =
         SOME [word 43,tls_u16 (word 772); word 51,tls_u16 ciana]`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `av:byte` with Failure _ -> false)) THEN
  SUBGOAL_THEN `s2n_shrc_b_gcc13_O2 cc u 0` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_shrc_b_gcc13_O2; s2n_connection_protocol_version_gcc13_O2]
     THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC WORD_RED_CONV ORELSEC NUM_RED_CONV))
      THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s2n_shrc_b_gcc13_O2 cc u 1)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_shrc_b_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_shrc_b_gcc13_O2 cc u 2` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_shrc_b_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_els_sent_gcc13_O2 (word 43) (word 1) (word 0)
                  (s2n_shrc_b_gcc13_O2 cc u 0) (word 34) rcv` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_els_sent_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `~s2n_els_sent_gcc13_O2 (word 44) (word 0) (word 34)
                  (s2n_shrc_b_gcc13_O2 cc u 1) (word 34) rcv` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_els_sent_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_els_sent_gcc13_O2 (word 51) (word 1) (word 34)
                  (s2n_shrc_b_gcc13_O2 cc u 2) (word 34) rcv` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_els_sent_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_HSSH_ELS_EXTS3] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[APPEND] THEN
  SUBGOAL_THEN `(d 0):byte list = tls_u16 (word 772:int16)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
      is_forall(concl th) && has_const_named "s2n_shrc_d_gcc13_O2" (concl th)))
        THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
    ASM_REWRITE_TAC[s2n_shrc_d_gcc13_O2; s2n_shrc_sv_gcc13_O2;
                    tls_supported_versions_server] THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC BETA_CONV ORELSEC WORD_RED_CONV ORELSEC
                        NUM_RED_CONV)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d 2):byte list = tls_u16 (ciana:int16)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `2` o check (fun th ->
      is_forall(concl th) && has_const_named "s2n_shrc_d_gcc13_O2" (concl th)))
        THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
    ASM_REWRITE_TAC[s2n_shrc_d_gcc13_O2; tls_key_share_hello_retry_request]
      THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC BETA_CONV)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_server_extensions_gcc13_O2; NOT_CONS_NIL]);;

let S2N_HSSH_EXTS_SOME = prove
 (`!es l. s2n_server_extensions_gcc13_O2 es = SOME l ==> es = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_server_extensions_gcc13_O2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* Postcondition: the heap *)
let S2N_HSSH_ALL_NOV_CONTAINED = prove
 (`!(x:int64#num) (y:int64#num) (l:(int64#num)list).
     contained x y /\ ALL (nonoverlapping y) l ==> ALL (nonoverlapping x) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ALL (nonoverlapping (y:int64#num)) (l:(int64#num)list)`) THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `w:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `y:int64#num` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSSH_EX_LIVE = prove
 (`!(b:int64#num) (r:int64#num) (l:(int64#num)list).
     MEM b l /\ contained r b ==> EX (contained r) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN STRIP_TAC THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]);;

(* Postcondition: lengths and the slots of the key exchange *)
let S2N_HSSH_HRR_EXTS_LEN = prove
 (`!(g:int16). LENGTH (tls_extensions [word 43,tls_u16 (word 772);
                                       word 51,tls_u16 g]) = 14`,
  GEN_TAC THEN
  REWRITE_TAC[tls_extensions; ITLIST; APPEND_NIL; LENGTH_APPEND;
    LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR; LENGTH; tls_list; MAP; tls_extension] THEN
  ARITH_TAC);;

let S2N_HSSH_RO_NIL_HRR = prove
 (`!P cfg ss m1 ri ro R rest S inp.
     tls_inv_abs P cfg (TlsGhost ss [EvMsg T m1] [] ri ro R rest S inp)
     ==> ro = []`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; APPEND_NIL;
              NOT_CONS_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` (MP_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list`
    (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC S2N_HSSH_RO_NIL_FIRST THEN EXISTS_TAC `m1:byte list` THEN
  EXISTS_TAC `F` THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSSH_HRR_IS_HRR = prove
 (`!(sid:byte list) (c:int16) (g:int16).
     LENGTH sid <= 32
     ==> tls_hello_retry_request
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (s2n_hssh_hrr_sh sid c g)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_hello_retry_request] THEN
  EXISTS_TAC `s2n_hssh_hrr_sh sid c g` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_hssh_hrr_sh; tls_server_hello_random];
    MATCH_MP_TAC S2N_HSSH_HRR_SH_WF THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HSSH_HRR_MSG_WF THEN FIRST_ASSUM ACCEPT_TAC;
    REFL_TAC]);;

let S2N_HSSH_KEX_OWN_NIL = prove
 (`!(P:tls_prims) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
    (conn:int64) (ms:(byte list)list) (ss:byte list) (s:armstate).
     s2n_int_kex P ka kl kv conn ms [] ss s
     ==> read (memory :> bytes64 (word_add conn (word 608))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_kex; s2n_fl_msg; LET_DEF; LET_END_DEF; TLS_DEC_TYPED_NIL;
              tls_opt_all; NOT_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* the hashes of the connection with the HelloRetryRequest in flight *)
(* ------------------------------------------------------------------------- *)
(* The handshake hashes after the handler (S2N_HSSH_INT_HASHES_HRR): the    *)
(* hashes of the new transcript from the postcondition of the handler, the   *)
(* required hash algorithms as before, and (D1b-xii, B2) the keyed HMAC of   *)
(* the initial crypto parameters: its state is in memory outside the         *)
(* regions that the handler writes, and the decoders of AWS-LC's region at   *)
(* its four contexts are kept, since the handler changes them only at the    *)
(* contexts of the handshake hashes (the frame of s2n_handshake_hashes_      *)
(* frame_gcc13_O2) from which the four contexts differ (s2n_int_hashes).    *)
(* ------------------------------------------------------------------------- *)

(* sub-reads of a region on which the states agree *)
let S2N_HSSH_SUBREG = prove
 (`!(s:armstate) (s':armstate) (a:int64) k n m.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s' =
         read (memory :> bytes(word_add a (word k),m)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k + j`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_HSSH_SUB64 = prove
 (`!(s:armstate) (s':armstate) (a:int64) k n.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + 8 <= n
     ==> read (memory :> bytes64 (word_add a (word k))) s' =
         read (memory :> bytes64 (word_add a (word k))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `a:int64`; `k:num`; `n:num`;
                `8`] S2N_HSSH_SUBREG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;
let S2N_HSSH_SUB32 = prove
 (`!(s:armstate) (s':armstate) (a:int64) k n.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + 4 <= n
     ==> read (memory :> bytes32 (word_add a (word k))) s' =
         read (memory :> bytes32 (word_add a (word k))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `a:int64`; `k:num`; `n:num`;
                `4`] S2N_HSSH_SUBREG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;
let S2N_HSSH_SUB16 = prove
 (`!(s:armstate) (s':armstate) (a:int64) k n.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + 2 <= n
     ==> read (memory :> bytes16 (word_add a (word k))) s' =
         read (memory :> bytes16 (word_add a (word k))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `a:int64`; `k:num`; `n:num`;
                `2`] S2N_HSSH_SUBREG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;
let S2N_HSSH_SUB8 = prove
 (`!(s:armstate) (s':armstate) (a:int64) k n.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + 1 <= n
     ==> read (memory :> bytes8 (word_add a (word k))) s' =
         read (memory :> bytes8 (word_add a (word k))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `a:int64`; `k:num`; `n:num`;
                `1`] S2N_HSSH_SUBREG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

(* the keyed HMAC state of the initial parameters survives a handler that  *)
(* writes elsewhere in memory and changes the decoders of AWS-LC's region   *)
(* only at the contexts of ps (the handshake hashes): forward frame        *)
let S2N_HSSH_KEYED_PRES = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
    m m' (st:int64) (ictx:int64) (ikctx:int64) (octx:int64) (okctx:int64)
    (key:byte list) (s:armstate) (s':armstate) (ps:int64 list).
     s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx 0 key s
     /\ read (memory :> bytes(st,240)) s' = read (memory :> bytes(st,240)) s /\
     (!q a bs. ~(MEM q ps) /\ mdr m q a bs ==> mdr m' q a bs) /\
     ALL (\q. ~(MEM q ps)) [ictx; ikctx; octx; okctx]
     ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m' st ictx ikctx octx okctx 0
           key s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let reg = `read (memory :> bytes(st:int64,240)) (s':armstate) =
             read (memory :> bytes(st,240)) (s:armstate)` in
  let eqth sub k =
    let th = SPECL [`s:armstate`; `s':armstate`; `st:int64`;
                    mk_small_numeral k; `240`] sub in
    let ant = lhand(concl th) in
    MP th (CONJ (ASSUME reg) (EQT_ELIM(NUM_REDUCE_CONV (rand ant)))) in
  let eq0 = CONV_RULE(REWRITE_CONV[WORD_ADD_0]) (eqth S2N_HSSH_SUB32 0) in
  let eqs = eq0 :: map (eqth S2N_HSSH_SUB64)
                        [16;48;72;104;128;160;184;216;88;144;200]
          @ map (eqth S2N_HSSH_SUB32) [0;80;136;192]
          @ map (eqth S2N_HSSH_SUB16) [4;12]
          @ map (eqth S2N_HSSH_SUB8) [14;84;140;196] in
  let nest = [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] in
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    hsl_is_app "s2n_hmac_keyed_gcc13_O2" th)) THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_hash_state_gcc13_O2; ARITH; COND_CLAUSES; NOT_CLAUSES;
              AND_CLAUSES; ALL] THEN
  REWRITE_TAC nest THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "ALL" (concl th) && not(is_forall(concl th)))) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_hash_state_gcc13_O2; ARITH; COND_CLAUSES; NOT_CLAUSES;
              AND_CLAUSES] THEN
  REWRITE_TAC nest THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC eqs THEN
  REPEAT CONJ_TAC THEN TRY(EXISTS_TAC `r:bool`) THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
           is_forall(concl th) && has_const_named "MEM" (concl th))) THEN
         ASM_REWRITE_TAC[]]);;

let S2N_HSSH_INT_HASHES_HRR_STMT =
 `!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (ka:int64) (kl:num) (P:tls_prims) (H:num->byte list->byte list)
    (conn:int64) (hs:int64) (ini:int64) (m1:byte list) (hrr:byte list)
    (c:int16) (ctx:num->int64) (rq1:byte) (rq2:byte) (rq3:byte) (rq4:byte)
    (rq5:byte) (rq6:byte) (m:num) (m':num) (s:armstate) (s':armstate).
     tls_p_H P = H /\ ~(m1 = []) /\ ~(hrr = []) /\
     tls_hello_retry_request hrr /\
     s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs [EvMsg T m1]) [] s /\
     read (memory :> bytes64 (word_add conn (word 1912))) s = hs /\
     read (memory :> bytes64 (word_add conn (word 1912))) s' = hs /\
     s2n_conn_suite conn s = c /\ s2n_conn_suite conn s' = c /\
     read (memory :> bytes8 (word_add conn (word (1920 + 1)))) s = rq1 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 2)))) s = rq2 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 3)))) s = rq3 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 4)))) s = rq4 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 5)))) s = rq5 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 6)))) s = rq6 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 1)))) s' = rq1 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 2)))) s' = rq2 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 3)))) s' = rq3 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 4)))) s' = rq4 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 5)))) s' = rq5 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 6)))) s' = rq6 /\
     read (memory :> bytes8 (word_add conn (word (1920 + 7)))) s' =
     read (memory :> bytes8 (word_add conn (word (1920 + 7)))) s /\
     read (memory :> bytes(ka,kl)) s = m /\
     read (memory :> bytes(ka,kl)) s' = m' /\
     read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s' =
     s2n_evp_mds_gcc13_O2 mds /\
     read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
     read (memory :> bytes64 (word_add conn (word 168))) s' = ini /\
     read (memory :> bytes(word_add ini (word 40),240)) s' =
     read (memory :> bytes(word_add ini (word 40),240)) s /\
     (!q a bs. ~(MEM q (CONS (word 0)
                         (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))) /\
               mdr m q a bs ==> mdr m' q a bs) /\
     (!ictx ikctx octx okctx mkey.
        s2n_hmac_keyed_gcc13_O2 pc mds mdr H m (word_add ini (word 40))
          ictx ikctx octx okctx 0 mkey s
        ==> ALL (\q. ~(MEM q (CONS (word 0)
                         (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))))
                [ictx; ikctx; octx; okctx]) /\
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
       (s2n_shrrt_bss_gcc13_O2
         (\a. EL a [word 0; rq1; rq2; rq3; rq4; rq5; rq6; word 0])
         (tls_suite_prf c)
         (tls_message_hash (H (tls_suite_prf c))
           (if ~(tls_ev_msgs [EvMsg T m1] = [])
            then s2n_absorbed (H (tls_suite_prf c)) (tls_ev_msgs [EvMsg T m1])
              []
            else []))
         (\a. if a = tls_suite_prf c /\ ~(tls_ev_msgs [EvMsg T m1] = [])
              then s2n_absorbed (H a) (tls_ev_msgs [EvMsg T m1]) [] else []))
       (tls_suite_prf c) F s'
     ==> s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs [EvMsg T m1])
           [EvMsg F hrr] s'`;;

let hssh_hash_f7 =
 `(~(rq1:byte = word 0) <=> 1 = tls_suite_prf c) /\
  (~(rq2:byte = word 0) <=> 2 = tls_suite_prf c) /\
  (~(rq3:byte = word 0) <=> 3 = tls_suite_prf c) /\
  (~(rq4:byte = word 0) <=> 4 = tls_suite_prf c) /\
  (~(rq5:byte = word 0) <=> 5 = tls_suite_prf c) /\
  (~(rq6:byte = word 0) <=> 6 = tls_suite_prf c) /\
  (~(read (memory :> bytes8 (word_add (conn:int64) (word (1920 + 7))))
    (s:armstate) = word 0)
   <=> 7 = tls_suite_prf (c:int16))`;;

(* the pointers to the contexts of the handshake hashes at the state of a    *)
(* representation are those of the representation                            *)
let S2N_HSSH_CTXS_EQ = prove
 (`!pc mds mdr m (hs:int64) ctx bss wa wr (s:armstate).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> s2n_handshake_hashes_ctxs_gcc13_O2
           (\a. read (memory :> bytes64 (word_add hs (word
                 (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s) =
         s2n_handshake_hashes_ctxs_gcc13_O2 ctx`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_HSSH_HASHES_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "E3"))) THEN
  REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MAP_EVERY (fun k ->
    USE_THEN "E3" (fun th ->
      let kt = mk_small_numeral k in
      let h = MP (SPEC kt th) (EQT_ELIM(NUM_REDUCE_CONV
        (mk_binop `(<=):num->num->bool` kt `7`))) in
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV THENC
                           REWRITE_CONV[COND_CLAUSES]) h)))
    [0;1;2;3;4;5;6;7] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[COND_CLAUSES] THEN ASM_REWRITE_TAC[]);;
let S2N_HSSH_INT_HASHES_HRR = prove(S2N_HSSH_INT_HASHES_HRR_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> hsl_is_app "s2n_int_hashes" th)) THEN
  REWRITE_TAC[s2n_int_hashes; s2n_rel_hash_fl; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tls_ev_msgs; NOT_CONS_NIL; COND_CLAUSES] THEN
  SUBGOAL_THEN hssh_hash_f7 ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && has_const_named "ALL" (concl th) &&
      not(is_forall(concl th)))) THEN
    REWRITE_TAC[tls_ev_msgs; NOT_CONS_NIL; ALL; APPEND_NIL; APPEND] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HSSH_HASHES_NORM o
      check (fun th -> has_const_named "s2n_shrrt_bss_gcc13_O2" (concl th)))
        THEN
    REWRITE_TAC[tls_ev_msgs; NOT_CONS_NIL; COND_CLAUSES] THEN
    MATCH_MP_TAC S2N_HSSH_HASHES_CONG2 THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
     [REFL_TAC;
      SUBGOAL_THEN `tls_suite_prf c = 4 \/ tls_suite_prf c = 5` ASSUME_TAC
        THENL
       [REWRITE_TAC[tls_suite_prf] THEN COND_CASES_TAC THEN
        REWRITE_TAC[ARITH_EQ];
        ALL_TAC] THEN
      MP_TAC(SPECL [`H:num->byte list->byte list`; `m1:byte list`;
                    `hrr:byte list`; `tls_suite_prf c`; `rq1:byte`;
                    `rq2:byte`; `rq3:byte`; `rq4:byte`; `rq5:byte`;
                    `rq6:byte`;
                    `read (memory :> bytes8 (word_add conn (word (1920 + 7))))
                      s`]
                   S2N_HSSH_BSS_HRR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `a:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[NOT_CONS_NIL;
        COND_CLAUSES]];
    DISCH_TAC THEN REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    (* the keyed HMAC of the initial parameters *)
    MAP_EVERY EXISTS_TAC [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                          `okctx:int64`; `mkey:byte list`] THEN
    ASM_REWRITE_TAC[] THEN
    (let kd = FIRST_ASSUM(fun th ->
         if hsl_is_app "s2n_hmac_keyed_gcc13_O2" th &&
            not(is_forall(concl th)) then
           FIRST_ASSUM(fun n2 ->
             if concl n2 = `read (memory :> bytes64 (word_add (conn:int64)
                  (word 168))) (s:armstate) = (ini:int64)`
             then ACCEPT_TAC(REWRITE_RULE[n2] th) else NO_TAC)
         else NO_TAC) in
     let n5 = FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
           is_forall(concl th) && has_const_named "ALL" (concl th) &&
           has_const_named "s2n_hmac_keyed_gcc13_O2" (concl th))) THEN
         EXISTS_TAC `mkey:byte list` THEN kd in
     CONJ_TAC THENL
      [MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                     `mdr:num->int64->num->byte list->bool`;
                     `H:num->byte list->byte list`; `m:num`; `m':num`;
                     `word_add ini (word 40):int64`; `ictx:int64`;
                     `ikctx:int64`; `octx:int64`; `okctx:int64`;
                     `mkey:byte list`; `s:armstate`; `s':armstate`;
                     `CONS (word 0:int64)
                        (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`]
                    S2N_HSSH_KEYED_PRES) THEN
       ANTS_TAC THENL
        [REPEAT CONJ_TAC THENL
          [kd; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; n5];
         DISCH_THEN ACCEPT_TAC];
       (* D1b-xiv: the four contexts are not among the eight contexts of the *)
       (* handshake hashes at the state after the handler (the pointers to   *)
       (* them are those of the callee's representation)                     *)
       SUBGOAL_THEN `ALL (\q. ~(MEM q (CONS (word 0:int64)
                       (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))))
                       [ictx:int64; ikctx; octx; okctx]` ASSUME_TAC THENL
        [n5; ALL_TAC] THEN
       FIRST_ASSUM(fun hh -> if has_const_named "s2n_shrrt_bss_gcc13_O2"
           (concl hh) then
         REWRITE_TAC[MATCH_MP S2N_HSSH_CTXS_EQ hh] else NO_TAC) THEN
       UNDISCH_TAC `ALL (\q. ~(MEM q (CONS (word 0:int64)
                       (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))))
                       [ictx:int64; ikctx; octx; okctx]` THEN
       REWRITE_TAC[ALL; MEM] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
       MESON_TAC[]])]);;

(* a slot of 8 bytes inside a region that agrees *)
let S2N_HSSH_SLOT64 = prove
 (`!(x:int64) i j n (s:armstate) (s':armstate).
     i <= j /\ j + 8 <= i + n /\ i + n < 2 EXP 64 /\
     read (memory :> bytes(word_add x (word i),n)) s' =
     read (memory :> bytes(word_add x (word i),n)) s
     ==> read (memory :> bytes64 (word_add x (word j))) s' =
         read (memory :> bytes64 (word_add x (word j))) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES64] THEN
  MP_TAC(SPECL [`word_add (x:int64) (word j)`; `8`;
                `word_add (x:int64) (word i)`; `n:num`; `s:armstate`;
                `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `word_add (x:int64) (word j) =
                    word_add (word_add x (word i)) (word (j - i))`
        SUBST1_TAC THENL
       [SUBGOAL_THEN `i + (j - i) = j` ASSUME_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* the stuffer handshake.io after the handler *)
let S2N_HSSH_HRR_STUFFER = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s':armstate) (bdata:int64)
    (bsize:int32) (hwm:int32) (sidlen:byte).
     val sidlen <= 32 /\ 1024 <= val bsize /\ val hwm <= val bsize /\
     MEM (bdata,val bsize) (live h) /\
     read (memory :> bytes64 (word_add conn (word 1872))) s' = bdata /\
     read (memory :> bytes32 (word_add conn (word 1880))) s' = bsize /\
     read (memory :> bytes32 (word_add conn (word 1896))) s' = word 0 /\
     read (memory :> bytes32 (word_add conn (word 1900))) s' =
       word (56 + val sidlen) /\
     read (memory :> bytes32 (word_add conn (word 1904))) s' =
       word (MAX (val hwm) (56 + val sidlen))
     ==> s2n_int_stuffer (word_add conn (word 1872)) live h s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word (56 + val(sidlen:byte)):int32) = 56 + val sidlen`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word (MAX (val(hwm:int32)) (56 + val(sidlen:byte))):int32)
    =
                MAX (val hwm) (56 + val sidlen)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN
  REPEAT CONJ_TAC THEN ASM_ARITH_TAC);;

let hssh_len4 = prove
 (`LENGTH [tls_msg_server_hello; word 0; word 0; word 0] = 4`,
  REWRITE_TAC[LENGTH] THEN ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The lift of s2n_server_hello_retry_send: the postcondition (tactics)      *)
(* ------------------------------------------------------------------------- *)


(* Postcondition: introduction and the facts at the entry state *)
let HSSH_HRR_BLK_TAC =
  HSSH_HRR_BLOCKS_TAC THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_bd
    (HSSH_NEQ_PTR `conn:int64` `bdata:int64`) THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_sec HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_hs HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_sec hssh_b_bd
    (HSSH_NEQ_PTR `secure:int64` `bdata:int64`) THEN
  HSSH_PAIR_NOV_TAC hssh_b_sec hssh_b_hs HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_hs hssh_b_bd
    (HSSH_NEQ_PTR `hs:int64` `bdata:int64`) THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_ini HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_ini hssh_b_hs HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_ini hssh_b_bd
    (HSSH_NEQ_PTR `ini:int64` `bdata:int64`) THEN
  HSSH_PAIR_NOV_TAC hssh_b_sec hssh_b_ini
    (HSSH_NEQ_PTR `secure:int64` `ini:int64`) THEN
  HSSH_STACK_FACTS_TAC;;

let HSSH_HRR_AFTER_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  HSSH_HRR_FACTS0_TAC THEN HSSH_HRR_FACTS1_TAC THEN HSSH_HRR_FACTS2_TAC THEN
  HSSH_HRR_FACTS3_TAC THEN HSSH_HRR_FACTS4_TAC THEN HSSH_HRR_FACTS5_TAC THEN
  HSSH_HRR_FACTS6_TAC THEN HSSH_HRR_FACTS7_TAC THEN HSSH_HRR_FACTS8_TAC THEN
  HSSH_HRR_FACTS9_TAC THEN HSSH_HRR_FACTS10_TAC THEN HSSH_HRR_FACTS11_TAC THEN
  HSSH_HRR_BLK_TAC;;

(* Postcondition: simplifications at the entry state and the frame *)
let HSSH_HRR_AF_SIMP_TAC =
  FIRST_ASSUM(fun c0 -> if concl c0 = `~(conn:int64 = word 0)` then
    FIRST_ASSUM(fun c1 -> if concl c1 = `~(secure:int64 = word 0)` then
      RULE_ASSUM_TAC(fun th ->
        if hsl_is_app "MAYCHANGE" th || hsl_is_app "COND" th ||
           (try is_cond(concl th) with Failure _ -> false) then
          REWRITE_RULE[c0; c1; OR_CLAUSES; COND_CLAUSES] th
        else th)
     else NO_TAC) else NO_TAC);;

let hssh_ct = `contained:(int64#num)->(int64#num)->bool`;;

let hssh_ex = `EX:((int64#num)->bool)->((int64#num)list)->bool`;;

let HSSH_FR_EX region base ctac =
  SUBGOAL_THEN (mk_comb(mk_comb(hssh_ct,region),base)) ASSUME_TAC THENL
   [ctac; ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(hssh_ex,mk_comb(hssh_ct,region)),
                        `regions:(int64#num)list`)) ASSUME_TAC THENL
   [MP_TAC(ISPECL [region; base; `regions:(int64#num)list`]
                  S2N_HSL_EX_CONTAINED_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let HSSH_OFF_TAC = MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC;;

let HSSH_HRR_AF_FRAME_FACTS_TAC =
  HSSH_FR_EX `(word_add (conn:int64) (word 1506),32)` `(conn:int64,4280)`
    HSSH_OFF_TAC THEN
  HSSH_FR_EX `(word_add (conn:int64) (word 1896),13)` `(conn:int64,4280)`
    HSSH_OFF_TAC THEN
  HSSH_FR_EX `(word_add (conn:int64) (word 80),6)` `(conn:int64,4280)`
    HSSH_OFF_TAC THEN
  HSSH_FR_EX `(word_add (conn:int64) (word 2056),1)` `(conn:int64,4280)`
    HSSH_OFF_TAC THEN
  HSSH_FR_EX `(word_add (conn:int64) (word 3586),1)` `(conn:int64,4280)`
    HSSH_OFF_TAC THEN
  HSSH_FR_EX `(word_add (conn:int64) (word 592),440)` `(conn:int64,4280)`
    HSSH_OFF_TAC THEN
  HSSH_FR_EX `(word_add (hs:int64) (word 440),24)` `(hs:int64,496)`
    HSSH_OFF_TAC THEN
  HSSH_FR_EX `(hs:int64,392)` `(hs:int64,496)`
    (MP_TAC(SPECL [`hs:int64`; `0`; `392`; `496`] S2N_HSL_CONTAINED_OFF) THEN
     REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV) THEN
  HSSH_FR_EX `(word_add (bdata:int64) (word(val(wc:int32))),
               val(bsize:int32) - val(wc:int32))`
    `(bdata:int64,val(bsize:int32))`
    (MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
     MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
     hssh_arith [`val(wc:int32) <= val(hwm:int32)`;
                 `val(hwm:int32) <= val(bsize:int32)`]);;

let hssh_is_sub th =
  try fst(dest_const(rator(rator(concl th)))) = "subsumed" with Failure _ ->
    false;;

let HSSH_HRR_AF_FRAME_TAC =
  HSSH_HRR_AF_FRAME_FACTS_TAC THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) ->
      is_frame_between `s:armstate` `s':armstate` th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (sp:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (sp:int64) (word 65776),65776)`] c' in
    let sub = mk_comb(mk_comb(hsl_subsumed_tm, c'), cwin) in
    let stack_sub_tac =
      REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
      REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC in
    SUBGOAL_THEN sub ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [stack_sub_tac; MATCH_ACCEPT_TAC SUBSUMED_REFL];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let fc = rator(rator w) in
    let cth = snd(find (fun (_,th) ->
      is_frame_between `s:armstate` `s':armstate` th) asl) in
    let sub1 = snd(find (fun (_,th) -> hssh_is_sub th) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;

let hssh_w_thm =
 `[word_sub (sp:int64) (word 65776),65776;
   word_add (conn:int64) (word 1506),32;
   word_add (bdata:int64) (word(val(wc:int32))),
     val(bsize:int32) - val(wc:int32);
   word_add conn (word 1896),13; word_add conn (word 80),6;
   word_add conn (word 2056),1; word_add conn (word 3586),1;
   word_add conn (word 592),440; hs:int64,392;
   word_add hs (word 440),24; ka:int64,kl:num; tlsb:int64,36]`;;

let HSSH_HRR_AF_HEAP_TAC =
  SUBGOAL_THEN
   (subst [hssh_w_thm,`w:(int64#num)list`]
     `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) w)) s s'`) ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_frame_between `s:armstate` `s':armstate` th then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [hssh_w_thm,`w:(int64#num)list`]
     `!a:int64. ALL (nonoverlapping (a,1)) w
                ==> read (memory :> bytes8 a) s' =
                    read (memory :> bytes8 a) s`) ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [hssh_w_thm; `a:int64`; `s:armstate`; `s':armstate`]
                 (CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM(fun th ->
        if is_frame_between `s:armstate` `s':armstate` th &&
           has_const_named "MAP" (concl th) then ACCEPT_TAC th else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) s'` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `s:armstate`; `s':armstate`; hssh_w_thm]
                 S2N_HSL_HEAP_KEEP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        FIRST
         [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISJ1_TAC THEN MATCH_MP_TAC S2N_HSSH_ALL_NOV_CONTAINED THEN
          EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
          DISJ2_TAC THEN MATCH_MP_TAC S2N_HSSH_EX_LIVE THEN
          FIRST
           [EXISTS_TAC `(conn:int64,4280)` THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            EXISTS_TAC `(bdata:int64,val(bsize:int32))` THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            EXISTS_TAC `(hs:int64,496)` THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let HSSH_HRR_AF_Q1_TAC =
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `h:H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
    has_const_named "tls_hello_retry_request_random" (concl th))) THENL
   [ALL_TAC;
    DISJ1_TAC THEN FIRST_ASSUM(fun th ->
      if is_conj(concl th) then ACCEPT_TAC(CONJUNCT1 th) else NO_TAC)];;

let HSSH_HRR_AF_Q2_TAC =
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num->byte list` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
           has_const_named "s2n_els_sent_gcc13_O2" (concl th))) THENL
   [ALL_TAC;
    DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let HSSH_HRR_AF_EXTS_TAC =
  HSSH_HRR_CB_CSIZE0 THEN
  SUBGOAL_THEN `word(cc DIV 2 EXP (8 *
    s2n_connection__actual_protocol_version)):byte = av` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_CC_WORD8 THEN EXISTS_TAC `conn:int64` THEN
    EXISTS_TAC `s:armstate` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                            else NO_TAC);
      CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `word(cc DIV 2 EXP (8 *
    s2n_connection__server_protocol_version)):byte = word 34` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_CC_WORD8 THEN EXISTS_TAC `conn:int64` THEN
    EXISTS_TAC `s:armstate` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                            else NO_TAC);
      CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_server_extensions_gcc13_O2
      (s2n_els_exts_gcc13_O2 (\j. EL j [word 43; word 44; word 51])
        (\j. EL j [word 1; word 0; word 1])
        (\j. EL j [word 0; word 34; word 34])
        (\j. s2n_shrc_b_gcc13_O2 cc u j) d av rcv 3) =
    SOME [word 43,tls_u16 (word 772); word 51,tls_u16 ciana]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_HRR_EXTS THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(sid:byte list) = val(sidlen:byte)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
      check (fun th -> concl th = `read (memory :> bytelist
        (word_add (conn:int64) (word 128),val(sidlen:byte))) s = sid`)) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `wc:int32 = word 4` then
       (SUBST1_TAC th THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV) else NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes8 (word_add (cs:int64) (word (24 +
      1)))) s = (cb1:byte)` then
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th) else NO_TAC) THEN
  SUBGOAL_THEN `s2n_conn_suite conn s = word(256 * val(cb0:byte) +
    val(cb1:byte)):int16` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_conn_suite; s2n_rd_be16; WORD_ADD_0;
                GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ALL_TAC;;

let hssh_c_tm = `word(256 * val(cb0:byte) + val(cb1:byte)):int16`;;

let hssh_norm_th =
  let c1 = CONV_RULE(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) in
  fun th -> c1(REWRITE_RULE[MIN] (c1 th));;

let hssh_find_asm asl p = snd(find (fun (_,th) -> p th) asl);;

let hssh_exts_tm =
  `s2n_els_exts_gcc13_O2 (\j. EL j [word 43; word 44; word 51])
        (\j. EL j [word 1; word 0; word 1])
        (\j. EL j [word 0; word 34; word 34])
        (\j. s2n_shrc_b_gcc13_O2 cc u j) d av rcv 3`;;

let HSSH_AF_DERIVE target f =
  SUBGOAL_THEN target ASSUME_TAC THENL
   [W(fun (asl,_) ->
      REWRITE_TAC[s2n_hssh_hrr_sh] THEN ACCEPT_TAC (f asl));
    ALL_TAC];;

let HSSH_HRR_AF_BODY_TAC =
  SUBGOAL_THEN (mk_eq(hssh_exts_tm,
      `[word 43,tls_u16 (word 772); word 51,tls_u16 ciana]:tls_exts`))
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_EXTS_SOME THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  HSSH_AF_DERIVE
   `read (memory :> bytelist (word_add bdata (word (val(wc:int32))),
      LENGTH (tls_server_hello (s2n_hssh_hrr_sh sid (word(256 * val(cb0:byte) +
        val(cb1:byte)):int16) (ciana:int16))))) s' =
    tls_server_hello (s2n_hssh_hrr_sh sid (word(256 * val(cb0:byte) +
      val(cb1:byte)):int16) (ciana:int16))`
   (fun asl ->
      let av_eq = hssh_find_asm asl (fun th -> concl th = `av:byte = word 34`)
        in
      let e1 = hssh_find_asm asl (fun th ->
        try rand(rator(concl th)) =
            mk_comb(`s2n_server_extensions_gcc13_O2`,hssh_exts_tm)
        with Failure _ -> false) in
      let b0 = hssh_find_asm asl (fun th ->
        try let l = lhs(concl th) in
            has_const_named "bytelist" l && free_in `bdata:int64` l &&
            has_const_named "tls_server_hello" (concl th) &&
            free_in `s':armstate` l with Failure _ -> false) in
      hssh_norm_th (REWRITE_RULE[av_eq; e1] b0));;

(* Postcondition: agreement outside the footprint of the foot *)
let hssh_w_foot =
 `[word_sub (sp:int64) (word (sk + n)),sk + n; tlsb:int64,36; ka:int64,kl:num;
   hs:int64,496; bdata:int64,val(bsize:int32);
   word_add (conn:int64) (word 1506),32; word_add conn (word 1896),13;
   word_add conn (word 80),6; word_add conn (word 2056),1;
   word_add conn (word 3586),1]`;;

let hssh_fr1 =
 `[word_sub (sp:int64) (word 65776),65776;
   word_add (conn:int64) (word 1506),32;
   word_add (bdata:int64) (word(val(wc:int32))),
     val(bsize:int32) - val(wc:int32);
   word_add conn (word 1896),13; word_add conn (word 80),6;
   word_add conn (word 2056),1; word_add conn (word 3586),1]`;;

let hssh_fr2 =
 `[hs:int64,392; word_add hs (word 440),24; ka:int64,kl:num; tlsb:int64,36]`;;

let HSSH_EX_IN_W =
  REPEAT(FIRST
   [FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC CONTAINED_REFL;
    DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ1_TAC THEN MATCH_ACCEPT_TAC CONTAINED_REFL;
    DISJ2_TAC]);;

let HSSH_HRR_AF_AGREE_TAC =
  SUBGOAL_THEN
   (subst [hssh_fr1,`fr1:(int64#num)list`; hssh_fr2,`fr2:(int64#num)list`;
           hssh_w_foot,`w:(int64#num)list`]
     `!a:int64. ALL (nonoverlapping (a,1)) w
                ==> read (memory :> bytes8 a) s' =
                    read (memory :> bytes8 a) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hssh_fr1; `word_add (conn:int64) (word 592)`; `440`;
                  hssh_fr2; hssh_w_foot; `s:armstate`; `s':armstate`]
                 S2N_HSSH_AGREE_KEX) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if is_frame_between `s:armstate` `s':armstate` th then
            MP_TAC th else NO_TAC) THEN
        REWRITE_TAC[MAP; APPEND; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
        CONJ_TAC THENL
         [MP_TAC(SPECL [`conn:int64`; `cc:num`; `592`; `440`; `s:armstate`]
                       S2N_HSSH_CC_SLICE) THEN
          ANTS_TAC THENL
           [CONJ_TAC THENL
             [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then
                                      ACCEPT_TAC th else NO_TAC);
              ARITH_TAC];
            DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
          FIRST_ASSUM(fun th -> if concl th =
            `read (memory :> bytes (word_add (conn:int64) (word 592),440)) s'
             = kx'` then REWRITE_TAC[th] else NO_TAC) THEN
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[ALL_APPEND; ALL; EX] THEN
          REPEAT CONJ_TAC THEN HSSH_EX_IN_W]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the decoders of AWS-LC's region are those of the entry state *)
let HSSH_HRR_AF_DEC_TAC =
  SUBGOAL_THEN `(mo:num->K) m' = mo m` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_handshake_hashes_frame_gcc13_O2] o
      check (fun th -> hsl_is_app "s2n_handshake_hashes_frame_gcc13_O2" th))
        THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(aeadv:num->int64->(num#byte list)option) m' = aeadv m /\
    (blkv:num->int64->num option) m' = blkv m /\
    (cipv:num->int64->C option) m' = cipv m /\
    (kv:num->int64->kex_obj option) m' = kv m /\
    (pkv:num->int64->num option) m' = pkv m` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_lib_ties] o
      check (fun th -> hsl_is_app "s2n_lib_ties" th)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPECL [`m':num`; `m:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MESON_TAC[];
    ALL_TAC];;

let HSSH_HRR_AF_BLIND_TAC =
  W(fun (asl,_) ->
    let agree = hssh_find_asm asl (fun th ->
      is_forall(concl th) && can (find_term (fun t -> t = `sk + n`)) (concl th)
        &&
      has_const_named "ALL" (concl th) && has_const_named "bytes8" (concl th))
        in
    let bth = hssh_find_asm asl (fun th -> hsl_is_app "s2n_hssh_blind" th) in
    MP_TAC(SPEC `s':armstate` (REWRITE_RULE[s2n_hssh_blind] bth)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ACCEPT_TAC agree;
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        FIRST_ASSUM(fun th -> if concl th =
          `read (memory :> bytes(ka:int64,kl:num)) s' = m'` then
          REWRITE_TAC[th] else NO_TAC) THEN
        FIRST_ASSUM(fun th -> if concl th =
          `read (memory :> bytes(ka:int64,kl:num)) s = m` then
          REWRITE_TAC[th] else NO_TAC) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) th))]);;

(* reads of s' that the handler does not change *)
let HSSH_AF_KEEP lemma a_tm ghost_tm =
  SUBGOAL_THEN (mk_eq(subst [`s':armstate`,`s:armstate`] (lhs ghost_tm),
                      rhs ghost_tm)) ASSUME_TAC THENL
   [MP_TAC(SPECL [hssh_w_foot; a_tm; `s:armstate`; `s':armstate`] lemma) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM(fun th ->
        if is_forall(concl th) && can (find_term (fun t -> t = `sk + n`))
             (concl th) && has_const_named "bytes8" (concl th) &&
           has_const_named "ALL" (concl th) then ACCEPT_TAC th else NO_TAC);
        HSSH_NOVLIST];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

let HSSH_HRR_AF_KEEPS_TAC =
  HSSH_AF_KEEP S2N_HSSH_AGREE64 `word_add (conn:int64) (word 1872)`
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s = bdata`
      THEN
  HSSH_AF_KEEP S2N_HSSH_AGREE32 `word_add (conn:int64) (word 1880)`
    `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s = bsize` ;;

let HSSH_HRR_AF_LEN_TAC =
  W(fun (asl,_) ->
    let a8 = hssh_find_asm asl (fun th -> concl th = `val(wc:int32) = 4`) in
    let a9 = hssh_find_asm asl (fun th ->
      concl th = `LENGTH(sid:byte list) = val(sidlen:byte)`) in
    let av_eq = hssh_find_asm asl (fun th -> concl th = `av:byte = word 34`) in
    let e1 = hssh_find_asm asl (fun th ->
      try rand(rator(concl th)) =
          mk_comb(`s2n_server_extensions_gcc13_O2`,hssh_exts_tm)
      with Failure _ -> false) in
    let e2 = hssh_find_asm asl (fun th ->
      try concl th = mk_eq(hssh_exts_tm,
        `[word 43,tls_u16 (word 772); word 51,tls_u16 ciana]:tls_exts`)
      with Failure _ -> false) in
    let a28 = hssh_find_asm asl (fun th ->
      try lhs(concl th) =
          `read (memory :> bytes32 (word_add conn (word 1900))) s'` &&
          has_const_named "tls_server_hello" (concl th)
      with Failure _ -> false) in
    let a27 = hssh_find_asm asl (fun th ->
      try lhs(concl th) =
          `read (memory :> bytes32 (word_add conn (word 1904))) s'` &&
          has_const_named "tls_extensions" (concl th)
      with Failure _ -> false) in
    let len_th = REWRITE_RULE[s2n_hssh_hrr_sh]
      (SPECL [`sid:byte list`; hssh_c_tm; `ciana:int16`] S2N_HSSH_HRR_SH_LEN)
        in
    let ar1 = ARITH_RULE `!x. 4 + (52 + x) = 56 + x` in
    let ar2 = ARITH_RULE `!x. 4 + (38 + (x + 14)) = 56 + x` in
    let f1 = REWRITE_RULE[ar1; a9; a8; len_th] (hssh_norm_th
      (REWRITE_RULE[av_eq; e1] a28)) in
    let f2 = REWRITE_RULE[ar2; a8; S2N_HSSH_HRR_EXTS_LEN; e2] a27 in
    ASSUME_TAC f1 THEN ASSUME_TAC f2);;

(* reads of s' that the handler does not change (agreement outside W) *)
let hssh_agree_asm th =
  is_forall(concl th) && can (find_term (fun t -> t = `sk + n`)) (concl th) &&
  has_const_named "bytes8" (concl th) && has_const_named "ALL" (concl th);;

let HSSH_AF_KEEPN lemma novl a_tm ghost_tm =
  SUBGOAL_THEN (mk_eq(subst [`s':armstate`,`s:armstate`] (lhs ghost_tm),
                      rhs ghost_tm)) ASSUME_TAC THENL
   [MP_TAC(SPECL [hssh_w_foot; a_tm; `s:armstate`; `s':armstate`] lemma) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM(fun th ->
        if hssh_agree_asm th then ACCEPT_TAC th else NO_TAC);
        novl];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* the relational form: read a s' = read a s *)
let HSSH_AF_KEEPR lemma novl a_tm =
  MP_TAC(SPECL [hssh_w_foot; a_tm; `s:armstate`; `s':armstate`] lemma) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM(fun th ->
      if hssh_agree_asm th then ACCEPT_TAC th else NO_TAC);
      novl];
    DISCH_THEN ASSUME_TAC];;

(* the allocated size and the growable byte of the blob of handshake.io *)
let HSSH_HRR_AF_KEEPS3_TAC =
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1884)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE8 HSSH_NOVLIST
    `word_add (conn:int64) (word 1888)`;;

(* the fields of the output stuffer out are kept (they are outside the       *)
(* footprint of the handler): s2n_hsl_keepo conn s' = kepto                  *)
(* the 19 elements of s2n_hsl_keepo (D1b-xii): the output stuffer, the       *)
(* position (handshake type, message number, state machine), the input side  *)
(* (header_in, `in`, buffer_in, in_status)                                   *)
let hssh_keepo_spec =
  [64,"1752"; 32,"1760"; 32,"1764"; 8,"1768"; 32,"1776"; 32,"1780";
   32,"1784"; 8,"1788"; 32,"2028"; 32,"2032"; 32,"2060"; 32,"1660";
   64,"1712"; 32,"1736"; 32,"1740"; 32,"1696"; 32,"1792"; 64,"1672";
   32,"1700"];;

let hssh_keepo_fact (n,off) asl =
  let rd = "read (memory :> bytes" ^ string_of_int n ^
           " (word_add (conn:int64) (word " ^ off ^ "))) " in
  snd(find (fun (_,th) -> concl th = parse_term (rd ^ "s' = " ^ rd ^ "s"))
           asl);;

let hssh_keepo_conclude =
  W(fun (asl,_) ->
    let facts = map (fun x -> hssh_keepo_fact x asl) hssh_keepo_spec in
    let a = snd(find (fun (_,th) -> concl th =
      `s2n_hsl_keepo (conn:int64) s = kepto`) asl) in
    SUBGOAL_THEN `s2n_hsl_keepo (conn:int64) s' = kepto` ASSUME_TAC THENL
     [SUBST1_TAC(SYM a) THEN REWRITE_TAC([s2n_hsl_keepo] @ facts);
      ALL_TAC]);;

let HSSH_HRR_AF_KEEPO_TAC =
  HSSH_AF_KEEPR S2N_HSSH_AGREE64 HSSH_NOVLIST
    `word_add (conn:int64) (word 1752)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1760)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1764)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE8 HSSH_NOVLIST
    `word_add (conn:int64) (word 1768)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1776)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1780)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1784)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE8 HSSH_NOVLIST
    `word_add (conn:int64) (word 1788)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 2028)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 2032)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 2060)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1660)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE64 HSSH_NOVLIST
    `word_add (conn:int64) (word 1712)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1736)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1740)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1696)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1792)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE64 HSSH_NOVLIST
    `word_add (conn:int64) (word 1672)` THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE32 HSSH_NOVLIST
    `word_add (conn:int64) (word 1700)` THEN
  hssh_keepo_conclude;;

(* Postcondition: the hashes, the suite, the facts about the message *)
let hssh_sh_tm =
 `s2n_hssh_hrr_sh (sid:byte list)
    (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16)`;;

let hssh_hrr_tm =
 `tls_handshake (tls_msg_server_hello,
    tls_server_hello (s2n_hssh_hrr_sh (sid:byte list)
      (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16)))`;;

let hssh_find_exact asl tm = hssh_find_asm asl (fun th -> concl th = tm);;

let HSSH_HRR_AF_RQ_TAC =
  HSSH_AF_KEEPN S2N_HSSH_AGREE8 HSSH_NOVLIST `word_add (conn:int64) (word (1920
    + 2))`
    `read (memory :> bytes8 (word_add (conn:int64) (word (1920 + 2)))) s = rq2`
      THEN
  HSSH_AF_KEEPN S2N_HSSH_AGREE8 HSSH_NOVLIST `word_add (conn:int64) (word (1920
    + 3))`
    `read (memory :> bytes8 (word_add (conn:int64) (word (1920 + 3)))) s = rq3`
      THEN
  HSSH_AF_KEEPN S2N_HSSH_AGREE8 HSSH_NOVLIST `word_add (conn:int64) (word (1920
    + 4))`
    `read (memory :> bytes8 (word_add (conn:int64) (word (1920 + 4)))) s = rq4`
      THEN
  HSSH_AF_KEEPN S2N_HSSH_AGREE8 HSSH_NOVLIST `word_add (conn:int64) (word (1920
    + 5))`
    `read (memory :> bytes8 (word_add (conn:int64) (word (1920 + 5)))) s = rq5`
      THEN
  HSSH_AF_KEEPN S2N_HSSH_AGREE8 HSSH_NOVLIST `word_add (conn:int64) (word (1920
    + 6))`
    `read (memory :> bytes8 (word_add (conn:int64) (word (1920 + 6)))) s = rq6`
      THEN
  HSSH_AF_KEEPR S2N_HSSH_AGREE8 HSSH_NOVLIST `word_add (conn:int64) (word (1920
    + 7))`;;

let HSSH_HRR_AF_PRE_TAC =
  SUBGOAL_THEN `LENGTH(sid:byte list) <= 32` ASSUME_TAC THENL
   [hssh_arith [`LENGTH(sid:byte list) = val(sidlen:byte)`;
                `val(sidlen:byte) <= 32`]; ALL_TAC] THEN
  W(fun (asl,_) ->
    let l32 = hssh_find_exact asl `LENGTH(sid:byte list) <= 32` in
    let c = `word(256 * val(cb0:byte) + val(cb1:byte)):int16` in
    let f = MP (SPECL [`sid:byte list`; c; `ciana:int16`] S2N_HSSH_HRR_FACTS)
      l32 in
    let i = MP (SPECL [`sid:byte list`; c; `ciana:int16`] S2N_HSSH_HRR_IS_HRR)
      l32 in
    MAP_EVERY ASSUME_TAC (CONJUNCTS f) THEN ASSUME_TAC i) THEN
  W(fun (asl,_) ->
    let pth = hssh_find_asm asl (fun th ->
      try lhs(concl th) = `P:tls_prims` with Failure _ -> false) in
    SUBGOAL_THEN `tls_p_H P = (H:num->byte list->byte list)` ASSUME_TAC THENL
     [REWRITE_TAC[pth; s2n_prims_of; tls_p_H]; ALL_TAC]);;

(* the table of the digest algorithms of AWS-LC (data of the image) after *)
(* the handler                                                             *)
let HSSH_DATA_ATOM =
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size:num)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC; HSSH_ATOM0];;

let HSSH_HRR_AF_TABLE_TAC =
  W(fun (asl,_) ->
    let tbl = hssh_find_exact asl `read (memory :> bytes(word(pc +
      data_s2n_evp_mds),72)) s = s2n_evp_mds_gcc13_O2 mds` in
    let keep = hssh_find_asm asl (fun th ->
      is_forall(concl th) && can (find_term (fun t -> t = `sk + n`))
        (concl th) && has_const_named "bytes8" (concl th) &&
      has_const_named "ALL" (concl th)) in
    SUBGOAL_THEN `read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s' =
      s2n_evp_mds_gcc13_O2 mds` ASSUME_TAC THENL
     [MP_TAC(SPECL [hssh_w_foot; `word(pc + data_s2n_evp_mds):int64`; `72`;
                    `s:armstate`; `s':armstate`] S2N_HSSH_AGREE_BYTES) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ACCEPT_TAC keep;
          CONJ_TAC THENL
           [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSSH_DATA_ATOM;
            ARITH_TAC]];
        ALL_TAC] THEN
      DISCH_THEN(fun ag -> REWRITE_TAC[ag] THEN ACCEPT_TAC tbl);
      ALL_TAC]);;

(* the keyed HMAC of the initial parameters (D1b-xii, B2) at the state s':  *)
(* the pointer to the initial parameters, their bytes (the HMAC state), the *)
(* decoders at the four contexts of the HMAC (the frame of the handler: it   *)
(* changes them only at the contexts of the handshake hashes) and the        *)
(* distinctness of the contexts (the foot)                                   *)
let hssh_ctxs_tm =
 `s2n_handshake_hashes_ctxs_gcc13_O2
    (\a. EL a [ctx0:int64; ctx1; ctx2; ctx3; ctx4; ctx5; ctx6; ctx7])`;;

(* the four contexts of the keyed HMAC of the initial parameters at the     *)
(* entry state: the contexts that a state determines (the pointers are read *)
(* from its memory) and the distinctness of the invariant (s2n_int_hashes,  *)
(* D1b-xiv) from the eight contexts of the handshake hashes, with NULL      *)
(* ------------------------------------------------------------------------- *)

let S2N_HSSH_CTXS_UNIQ = prove
 (`!pc mdr m (st:int64) ictx ikctx octx okctx ictx' ikctx' octx' okctx'
    (s:armstate).
     s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s /\
     s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx' ikctx' octx' okctx' s
     ==> ictx = ictx' /\ ikctx = ikctx' /\ octx = octx' /\ okctx = okctx' /\
         ~(ictx = word 0) /\ ~(ikctx = word 0) /\ ~(octx = word 0) /\
         ~(okctx = word 0)`,
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_HSSH_N5_OF_ENTRY = prove
 (`!pc mds mdr (H:num->byte list->byte list) m ms fl ka kl (P:tls_prims)
    (conn:int64) (hs:int64) (ini:int64) (c0:int64) (c1:int64) (c2:int64)
    (c3:int64) (c4:int64) (c5:int64) (c6:int64) (c7:int64) (s:armstate).
     tls_p_H P = H /\ read (memory :> bytes(ka,kl)) s = m /\
     read (memory :> bytes64 (word_add conn (word 1912))) s = hs /\
     read (memory :> bytes64 (word_add conn (word 168))) s = ini /\
     read (memory :> bytes64 (word_add hs (word (440 + 32)))) s = c0 /\
     read (memory :> bytes64 (word_add hs (word 32))) s = c1 /\
     read (memory :> bytes64 (word_add hs (word (56 + 32)))) s = c2 /\
     read (memory :> bytes64 (word_add hs (word (112 + 32)))) s = c3 /\
     read (memory :> bytes64 (word_add hs (word (168 + 32)))) s = c4 /\
     read (memory :> bytes64 (word_add hs (word (224 + 32)))) s = c5 /\
     read (memory :> bytes64 (word_add hs (word (280 + 32)))) s = c6 /\
     read (memory :> bytes64 (word_add hs (word (336 + 32)))) s = c7 /\
     s2n_int_hashes pc mds mdr ka kl P conn ms fl s
     ==> !ictx ikctx octx okctx mkey.
           s2n_hmac_keyed_gcc13_O2 pc mds mdr H m (word_add ini (word 40))
             ictx ikctx octx okctx 0 mkey s
           ==> ALL (\q. ~(MEM q (CONS (word 0:int64)
                 (s2n_handshake_hashes_ctxs_gcc13_O2
                   (\a. EL a [c0; c1; c2; c3; c4; c5; c6; c7])))))
                 [ictx; ikctx; octx; okctx]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                       `okctx:int64`; `mkey:byte list`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_handshake_hashes_ctxs_gcc13_O2
      (\a. read (memory :> bytes64 (word_add hs (word
             (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s) =
    s2n_handshake_hashes_ctxs_gcc13_O2
      (\a. EL a [c0; c1; c2; c3; c4; c5; c6; c7])` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[COND_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> hsl_is_app "s2n_int_hashes" th)) THEN
  REWRITE_TAC[s2n_int_hashes; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    let ex = last l in
    X_CHOOSE_THEN `ictx0:int64` (X_CHOOSE_THEN `ikctx0:int64`
      (X_CHOOSE_THEN `octx0:int64` (X_CHOOSE_THEN `okctx0:int64`
      (X_CHOOSE_THEN `mkey0:byte list` STRIP_ASSUME_TAC)))) ex) THEN
  MP_TAC(SPECL [`pc:num`; `mdr:num->int64->num->byte list->bool`; `m:num`;
                `word_add (ini:int64) (word 40)`; `ictx:int64`; `ikctx:int64`;
                `octx:int64`; `okctx:int64`; `ictx0:int64`; `ikctx0:int64`;
                `octx0:int64`; `okctx0:int64`; `s:armstate`]
               S2N_HSSH_CTXS_UNIQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `s2n_hmac_keyed_gcc13_O2 pc mds mdr H m
        (word_add (ini:int64) (word 40)) ictx ikctx octx okctx 0 mkey s` THEN
      REWRITE_TAC[s2n_hmac_keyed_gcc13_O2] THEN STRIP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        hsl_is_app "s2n_hmac_keyed_gcc13_O2" th && free_in `ictx0:int64`
          (concl th))) THEN
      REWRITE_TAC[s2n_hmac_keyed_gcc13_O2] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    mem (fst(dest_var(lhs(concl th))))
        ["ictx"; "ikctx"; "octx"; "okctx"]))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const_named "ALL" (concl th) &&
    has_const_named "s2n_handshake_hashes_ctxs_gcc13_O2" (concl th) &&
    not(is_forall(concl th)) && free_in `ictx0:int64` (concl th))) THEN
  ASM_REWRITE_TAC[ALL; MEM] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_MESON_TAC[]);;

let HSSH_HRR_AF_B2_TAC =
  HSSH_AF_KEEPN S2N_HSSH_AGREE64 HSSH_NOVLIST
    `word_add (conn:int64) (word 168)`
    `read (memory :> bytes64 (word_add (conn:int64) (word 168))) s = ini` THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (ini:int64) (word 40),240))
                  (s':armstate) =
                read (memory :> bytes(word_add ini (word 40),240))
                  (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [hssh_w_foot; `word_add (ini:int64) (word 40)`; `240`;
                  `s:armstate`; `s':armstate`] S2N_HSSH_AGREE_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if hssh_agree_asm th then ACCEPT_TAC th
                              else NO_TAC);
        CONJ_TAC THENL [HSSH_NOVLIST; CONV_TAC NUM_REDUCE_CONV]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  W(fun (asl,_) ->
    let fr = hssh_find_asm asl (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) =
          "s2n_handshake_hashes_frame_gcc13_O2" with Failure _ -> false) in
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[s2n_handshake_hashes_frame_gcc13_O2]
      fr))) THEN
  W(fun (asl,_) ->
    let ent = hssh_find_asm asl (fun th ->
      hsl_is_app "s2n_int_hashes" th &&
      not(free_in `s':armstate` (concl th))) in
    let ea = snd(strip_comb(concl ent)) in
    MP_TAC(SPECL [el 0 ea; el 1 ea; el 2 ea;
                  `H:num->byte list->byte list`; `m:num`; el 7 ea; el 8 ea;
                  el 3 ea; el 4 ea; el 5 ea; `conn:int64`; `hs:int64`;
                  `ini:int64`; `ctx0:int64`; `ctx1:int64`; `ctx2:int64`;
                  `ctx3:int64`; `ctx4:int64`; `ctx5:int64`; `ctx6:int64`;
                  `ctx7:int64`; `s:armstate`] S2N_HSSH_N5_OF_ENTRY) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ASSUME_TAC);;

let HSSH_HRR_AF_HASHES_TAC =
  HSSH_HRR_AF_B2_TAC THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`; `ka:int64`; `kl:num`;
                `P:tls_prims`; `H:num->byte list->byte list`; `conn:int64`;
                `hs:int64`; `ini:int64`; `m1:byte list`; hssh_hrr_tm;
                `word(256 * val(cb0:byte) + val(cb1:byte)):int16`;
                `\a. EL a [ctx0:int64; ctx1; ctx2; ctx3; ctx4; ctx5; ctx6;
                  ctx7]`;
                `rq1:byte`; `rq2:byte`; `rq3:byte`; `rq4:byte`; `rq5:byte`;
                `rq6:byte`; `m:num`; `m':num`; `s:armstate`; `s':armstate`]
               S2N_HSSH_INT_HASHES_HRR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN ASSUME_TAC;;

(* the abstract invariant with the HelloRetryRequest in flight *)
let HSSH_HRR_AF_ABS_TAC =
  W(fun (asl,_) ->
    let a_ev = hssh_find_asm asl (fun th ->
      try rand(concl th) = `s2n_hsl_send_ev tls_msg_server_hello F` with
        Failure _ -> false) in
    let a_suite = hssh_find_exact asl `s2n_conn_suite conn s = word(256 *
      val(cb0:byte) + val(cb1:byte)):int16` in
    let a_ms = hssh_find_exact asl `tls_ms_ch [m1] = SOME
      (ch:tls_client_hello)` in
    let a_sl = hssh_find_exact asl `tls_suite_legal cfg ch (s2n_conn_suite conn
      s)` in
    let a_gl = hssh_find_asm asl (fun th -> hsl_is_app "tls_group_legal" th) in
    let a_curve = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 600))) s = curve` in
    let a_cia = hssh_find_exact asl `read (memory :> bytes16 (curve:int64)) s =
      ciana` in
    let a_sid = hssh_find_asm asl (fun th -> hsl_is_app "s2n_int_sid" th) in
    let a_sidlen = hssh_find_exact asl `read (memory :> bytes8 (word_add
      (conn:int64) (word 160))) s = sidlen` in
    let a_sidb = hssh_find_exact asl `read (memory :> bytelist (word_add
      (conn:int64) (word 128),val(sidlen:byte))) s = sid` in
    let a_ks = hssh_find_asm asl (fun th ->
      try has_const_named "tls_has_share" (concl th) && hsl_is_app
        "tls_opt_all" th with Failure _ -> false) in
    let a_abs = hssh_find_exact asl `tls_inv_abs P cfg (TlsGhost ss [EvMsg T
      m1] [] ri ro R rest S inp)` in
    let a_l32 = hssh_find_exact asl `LENGTH(sid:byte list) <= 32` in
    let c = `word(256 * val(cb0:byte) + val(cb1:byte)):int16` in
    SUBGOAL_THEN `tls_srv_next_event [EvMsg T m1] (HandshakeEvent
      SendHelloRetryRequest)` ASSUME_TAC THENL
     [MP_TAC a_ev THEN REWRITE_TAC[s2n_hsl_send_ev]; ALL_TAC] THEN
    SUBGOAL_THEN `tls_suite_legal cfg ch (word(256 * val(cb0:byte) +
      val(cb1:byte)):int16)` ASSUME_TAC THENL
     [MP_TAC a_sl THEN REWRITE_TAC[a_suite]; ALL_TAC] THEN
    SUBGOAL_THEN `tls_group_legal cfg ch (ciana:int16)` ASSUME_TAC THENL
     [MP_TAC a_gl THEN REWRITE_TAC[ADD_0; a_curve; a_cia]; ALL_TAC] THEN
    SUBGOAL_THEN `tls_ch_sid ch = (sid:byte list)` ASSUME_TAC THENL
     [MP_TAC a_sid THEN
      REWRITE_TAC[s2n_int_sid; tls_ev_msgs; APPEND_NIL; NOT_CONS_NIL; a_ms;
                  tls_opt_all; a_sidlen] THEN
      DISCH_THEN(fun th ->
        let [l;b] = CONJUNCTS th in
        let b' = REWRITE_RULE[GSYM l] b in
        ACCEPT_TAC (TRANS (SYM b') a_sidb));
      ALL_TAC] THEN
    SUBGOAL_THEN `~(tls_ch_ext ch tls_ext_key_share = NONE) /\ ~tls_has_share
      ch (ciana:int16)` (CONJUNCTS_THEN ASSUME_TAC) THENL
     [MP_TAC a_ks THEN REWRITE_TAC[tls_ev_msgs; a_ms; tls_opt_all]; ALL_TAC]
       THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`; `m1:byte list`;
                  `ri:tls_rec list`; `ro:tls_rec list`; `R:byte list`;
                  `rest:byte list`; `S:byte list`; `inp:byte list`;
                  `ch:tls_client_hello`; `sid:byte list`; c; `ciana:int16`]
                 S2N_HSSH_INV_ABS_HRR) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ASSUME_TAC);;

(* the key exchange slots at s' *)
let HSSH_HRR_AF_KEXEQ_TAC =
  SUBGOAL_THEN `read (memory :> bytes (word_add (conn:int64) (word 592),440))
    s' = read (memory :> bytes (word_add conn (word 592),440)) s` ASSUME_TAC
    THENL
   [MP_TAC(SPECL [`conn:int64`; `cc:num`; `592`; `440`; `s:armstate`]
                 S2N_HSSH_CC_SLICE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                              else NO_TAC);
        ARITH_TAC];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    FIRST_ASSUM(fun th -> if concl th =
      `read (memory :> bytes (word_add (conn:int64) (word 592),440)) s' = kx'`
        then
        REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let HSSH_HRR_AF_SLOTS_TAC =
  W(fun (asl,_) ->
    let kex = hssh_find_asm asl (fun th -> hsl_is_app "s2n_int_kex" th) in
    let own = MATCH_MP S2N_HSSH_KEX_OWN_NIL kex in
    let peer = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 656))) s = word 0` in
    let curve = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 648))) s = word 0` in
    let kexeq = hssh_find_exact asl `read (memory :> bytes (word_add
      (conn:int64) (word 592),440)) s' = read (memory :> bytes (word_add conn
      (word 592),440)) s` in
    let slot j =
      MP_TAC(SPECL [`conn:int64`; `592`; j; `440`; `s:armstate`; `s':armstate`]
                   S2N_HSSH_SLOT64) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ARITH_TAC; CONJ_TAC THENL [ARITH_TAC; CONJ_TAC THENL
          [ARITH_TAC; ACCEPT_TAC kexeq]]];
        ALL_TAC] in
    SUBGOAL_THEN `read (memory :> bytes64 (word_add (conn:int64) (word 608)))
      s' = word 0` ASSUME_TAC THENL
     [slot `608` THEN REWRITE_TAC[own]; ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add (conn:int64) (word 656)))
      s' = word 0` ASSUME_TAC THENL
     [slot `656` THEN REWRITE_TAC[peer]; ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add (conn:int64) (word 648)))
      s' = word 0` ASSUME_TAC THENL
     [slot `648` THEN REWRITE_TAC[curve]; ALL_TAC]);;

(* the rest of the invariant (without the hashes) with the HRR in flight *)
let hssh_rest_nh_tmpl =
 `s2n_hssh_rest_nh pc imp hs12 sm12 pkv ka kl blkv aeadv
    (cipv:num->int64->C option) kv P cfg conn
    recvf sendf rctx sctx io iol inpf outpf (live:H->(int64#num)list) (h:H)
    (TlsGhost ss [EvMsg T m1] [EvMsg F (hrr:byte list)] ri ro R rest S inp)
      s'`;;

let hssh_core_tmpl =
 `s2n_hssh_core_nh pc ka kl blkv aeadv (cipv:num->int64->C option) kv P cfg
    conn (live:H->(int64#num)list) (h:H)
    (TlsGhost ss [EvMsg T m1] [EvMsg F (hrr:byte list)] ri ro R rest S inp)
      s'`;;

(* the bit 4 of the flags byte of the ClientHello (parsed) is cleared *)
let HSSH_HRR_AF_BIT4_TAC =
  W(fun (asl,_) ->
    let pf = hssh_find_asm asl (fun th -> try
      lhs(concl th) =
      `read (memory :> bytes8 (word_add (conn:int64) (word 3586))) s'`
      with Failure _ -> false) in
    SUBGOAL_THEN `~bit 4 (read (memory :> bytes8 (word_add (conn:int64)
      (word 3586))) s')` ASSUME_TAC THENL
     [REWRITE_TAC[pf; BIT_WORD_AND; DIMINDEX_8] THEN
      CONV_TAC(DEPTH_CONV(BIT_WORD_CONV ORELSEC NUM_RED_CONV)) THEN
      REWRITE_TAC[];
      ALL_TAC]);;

(* the message of the HelloRetryRequest of the foot is the one of the lift  *)
let hssh_hrr_msg_eq =
  mk_eq(`s2n_hssh_hrr_msg (conn:int64) (s:armstate)`, hssh_hrr_tm);;

let HSSH_HRR_MSG_EQ_TAC =
  W(fun (asl,_) ->
    let k1 = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 176))) s = secure` in
    let k2 = hssh_find_exact asl `read (memory :> bytes64 (secure:int64)) s =
      cs` in
    let k3 = hssh_find_exact asl `read (memory :> bytes8 (word_add (cs:int64)
      (word 24))) s = cb0` in
    let k4 = hssh_find_exact asl `read (memory :> bytes8 (word_add (cs:int64)
      (word 25))) s = cb1` in
    let k5 = hssh_find_exact asl `read (memory :> bytes8 (word_add
      (conn:int64) (word s2n_connection__session_id_len))) s = sidlen` in
    let k6 = hssh_find_exact asl `read (memory :> bytelist (word_add
      (conn:int64) (word s2n_connection__session_id),val (sidlen:byte))) s =
      sid` in
    let k7 = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word s2n_ecdhe_server_curve))) s = curve` in
    let k8 = hssh_find_exact asl `read (memory :> bytes16 (curve:int64)) s =
      ciana` in
    SUBGOAL_THEN hssh_hrr_msg_eq ASSUME_TAC THENL
     [REWRITE_TAC[s2n_hssh_hrr_msg; s2n_conn_suite; s2n_rd_be16; WORD_ADD_0;
        GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      REWRITE_TAC[k1; k2; k3; k4; k5; k6; k7; k8];
      ALL_TAC]);;

(* the bit 0 of the flag byte client_hello_received is cleared *)
let HSSH_HRR_AF_BIT0_TAC =
  W(fun (asl,_) ->
    let pf = hssh_find_asm asl (fun th -> try
      lhs(concl th) =
      `read (memory :> bytes8 (word_add (conn:int64) (word 2056))) s'`
      with Failure _ -> false) in
    SUBGOAL_THEN `~bit 0 (read (memory :> bytes8 (word_add (conn:int64)
      (word 2056))) s')` ASSUME_TAC THENL
     [REWRITE_TAC[pf; BIT_WORD_AND; DIMINDEX_8] THEN
      CONV_TAC(DEPTH_CONV(BIT_WORD_CONV ORELSEC NUM_RED_CONV)) THEN
      REWRITE_TAC[];
      ALL_TAC]);;

let HSSH_HRR_AF_CORE_TAC =
  HSSH_HRR_MSG_EQ_TAC THEN
  W(fun (asl,_) ->
    let a2 = hssh_find_asm asl (fun th ->
      hsl_is_app "s2n_hssh_rest_nc" th && not (hsl_is_app "s2n_hssh_blind" th)
        &&
      free_in `s':armstate` (concl th)) in
    let a2' = REWRITE_RULE[s2n_hssh_rest_nc; tls_g_inp; tls_g_S; tls_g_tr;
                           tls_g_ri; tls_g_rest] a2 in
    let [c1;c2;c3;core_old;c5;ch_old] = CONJUNCTS a2' in
    (* D1b-xiv: the renegotiation flag is clear (cfg_ok of the blind part) *)
    let reneg = find (fun th -> concl th =
      `~bit s2n_connection__handshake__renegotiation_bit
        (read (memory :> bytes8 (word_add (conn:int64)
          (word s2n_connection__handshake__renegotiation))) s')`)
      (CONJUNCTS (REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF]
        (find (fun th -> hsl_is_app "s2n_cfg_ok" th)
          (CONJUNCTS (REWRITE_RULE[s2n_srv_mem_in] c3))))) in
    let hmsg = hssh_find_exact asl hssh_hrr_msg_eq in
    let ch_new = REWRITE_RULE[tls_ev_msgs; APPEND; hmsg] ch_old in
    let abs = hssh_find_exact asl `tls_inv_abs P cfg (TlsGhost ss [EvMsg T m1]
      [] ri ro R rest S inp)` in
    let ro_nil = MATCH_MP S2N_HSSH_RO_NIL_HRR abs in
    let suite = hssh_find_exact asl `s2n_conn_suite conn s' = word(256 *
      val(cb0:byte) + val(cb1:byte)):int16` in
    let inst = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (SPECL [`pc:num`; `ka:int64`; `kl:num`;
              `blkv:num->int64->num option`;
              `aeadv:num->int64->(num#byte list)option`;
              `cipv:num->int64->C option`; `kv:num->int64->kex_obj option`;
              `P:tls_prims`; `cfg:tls_cfg`; `conn:int64`;
              `live:H->(int64#num)list`; `h:H`; `ss:byte list`;
              `m1:byte list`; `ri:tls_rec list`; `ro:tls_rec list`;
              `R:byte list`; `rest:byte list`; `S:byte list`;
              `inp:byte list`; hssh_hrr_tm; hssh_sh_tm; `s':armstate`]
             S2N_HSSH_CORE_HRR) in
    SUBGOAL_THEN (subst [hssh_hrr_tm,`hrr:byte list`] hssh_core_tmpl)
      ASSUME_TAC THENL
     [MP_TAC inst THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ACCEPT_TAC core_old; ACCEPT_TAC ch_new; ACCEPT_TAC ro_nil;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[tls_handshake; HD; S2N_HSSH_SH_NE_CH];
          REWRITE_TAC[tls_handshake; HD; S2N_HSSH_SH_NE_CERT];
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[s2n_hssh_hrr_sh; tls_sh_suite] THEN
          ACCEPT_TAC (SYM suite);
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          ACCEPT_TAC reneg];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    W(fun (asl',_) ->
      let core_new = hssh_find_exact asl'
        (subst [hssh_hrr_tm,`hrr:byte list`] hssh_core_tmpl) in
      SUBGOAL_THEN (subst [hssh_hrr_tm,`hrr:byte list`] hssh_rest_nh_tmpl)
        ASSUME_TAC THENL
       [REWRITE_TAC[s2n_hssh_rest_nh; tls_g_inp; tls_g_S; tls_g_tr; tls_g_ri;
                    tls_g_rest] THEN
        ACCEPT_TAC (CONJ c1 (CONJ c2 (CONJ c3 (CONJ core_new c5))));
        ALL_TAC]));;

(* handshake.io after the handler: the header, then the ServerHello *)
let hssh_hdr_nov =
  subst [hssh_w_thm,`w:(int64#num)list`]
    `ALL (nonoverlapping (bdata:int64,4)) (w:(int64#num)list)`;;

let HSSH_HRR_AF_HDR_TAC =
  W(fun (asl,_) ->
    let a8 = hssh_find_exact asl `val(wc:int32) = 4` in
    SUBGOAL_THEN hssh_hdr_nov ASSUME_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
       [HSSH_ATOM0; HSSH_ATOM0;
        REWRITE_TAC[a8] THEN MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        DISCH_TAC THEN NONOVERLAPPING_TAC;
        HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0;
        HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0];
      ALL_TAC]) THEN
  W(fun (asl,_) ->
    let keep = hssh_find_asm asl (fun th ->
      is_forall(concl th) && has_const_named "ALL" (concl th) &&
      has_const_named "bytes8" (concl th) &&
      free_in `val(wc:int32)` (concl th)) in
    let nov = hssh_find_exact asl hssh_hdr_nov in
    let a129 = hssh_find_exact asl `read (memory :> bytelist (bdata:int64,4)) s
      = [tls_msg_server_hello; word 0; word 0; word 0]` in
    SUBGOAL_THEN `read (memory :> bytelist (bdata:int64,4)) s' =
      [tls_msg_server_hello; word 0; word 0; word 0]` ASSUME_TAC THENL
     [MP_TAC(SPECL [hssh_w_thm; `bdata:int64`; `4`; `s:armstate`;
                    `s':armstate`] S2N_HSSH_AGREE_BYTES) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ACCEPT_TAC keep; CONJ_TAC THENL
          [ACCEPT_TAC nov; ARITH_TAC]];
        ALL_TAC] THEN
      DISCH_THEN(fun ag ->
        REWRITE_TAC[READ_BYTELIST_EQ_BYTES; ag] THEN
        ACCEPT_TAC (REWRITE_RULE[READ_BYTELIST_EQ_BYTES] a129));
      ALL_TAC]);;

let HSSH_HRR_AF_IO_TAC =
  W(fun (asl,_) ->
    let a8 = hssh_find_exact asl `val(wc:int32) = 4` in
    let a9 = hssh_find_exact asl `LENGTH(sid:byte list) = val(sidlen:byte)` in
    let f_rc = hssh_find_exact asl `read (memory :> bytes32 (word_add
      (conn:int64) (word 1896))) s' = rc` in
    let f_rc0 = hssh_find_exact asl `rc:int32 = word 0` in
    let f_wc = hssh_find_exact asl `read (memory :> bytes32 (word_add
      (conn:int64) (word 1900))) s' = word (56 + val(sidlen:byte))` in
    let f_data = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 1872))) s' = bdata` in
    let f_body = hssh_find_asm asl (fun th ->
      try lhs(concl th) = `read (memory :> bytelist (word_add (bdata:int64)
        (word (val(wc:int32))), LENGTH (tls_server_hello (s2n_hssh_hrr_sh sid
        (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16))))) s'`
      with Failure _ -> false) in
    let f_hdr = hssh_find_exact asl `read (memory :> bytelist (bdata:int64,4))
      s' = [tls_msg_server_hello; word 0; word 0; word 0]` in
    let ar1 = ARITH_RULE `!x. 4 + (52 + x) = 56 + x` in
    let len_th = SPECL [`sid:byte list`; `word(256 * val(cb0:byte) +
      val(cb1:byte)):int16`; `ciana:int16`] S2N_HSSH_HRR_SH_LEN in
    SUBGOAL_THEN `s2n_srv_io_hmsg conn tls_msg_server_hello (tls_server_hello
      (s2n_hssh_hrr_sh sid (word(256 * val(cb0:byte) + val(cb1:byte)):int16)
      (ciana:int16))) s'` ASSUME_TAC THENL
     [REWRITE_TAC[s2n_srv_io_hmsg; s2n_srv_io_msg] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[f_rc; f_rc0];
        REWRITE_TAC[f_wc; LENGTH_APPEND; hssh_len4; len_th; a9; ar1];
        REWRITE_TAC[f_data; LENGTH_APPEND; hssh_len4] THEN
        MP_TAC(ISPECL [`bdata:int64`;
                       `[tls_msg_server_hello; word 0; word 0; word 0]`;
                       `tls_server_hello (s2n_hssh_hrr_sh sid (word(256 *
                         val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16))`;
                       `s':armstate`] S2N_HSSH_BYTELIST_APPEND) THEN
        REWRITE_TAC[hssh_len4] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL
         [ACCEPT_TAC f_hdr; ACCEPT_TAC (REWRITE_RULE[a8] f_body)]];
      ALL_TAC]);;

(* the stuffer handshake.io keeps its blob and its flags: s2n_int_hio *)
let HSSH_HRR_AF_HIO_TAC =
  W(fun (asl,_) ->
    let e2 = hssh_find_exact asl (mk_eq(hssh_exts_tm,
      `[word 43,tls_u16 (word 772); word 51,tls_u16 ciana]:tls_exts`)) in
    let flg = hssh_find_asm asl (fun th -> try lhs(concl th) =
      `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s'`
      with Failure _ -> false) in
    let flg' = REWRITE_RULE[e2; NOT_CONS_NIL; COND_CLAUSES] flg in
    let fl0 = hssh_find_exact asl `read (memory :> bytes8 (word_add
      (conn:int64) (word 1908))) s = fl` in
    SUBGOAL_THEN `s2n_int_hio (conn:int64) (live:H->(int64#num)list) (h:H)
      (tls_ev_msgs [EvMsg T m1]) s'` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                     `tls_ev_msgs [EvMsg T m1]`; `s:armstate`; `s':armstate`]
                    S2N_HSL_INT_HIO_KEEP) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
               REWRITE_TAC[fl0; flg'] THEN
               MP_TAC(SPEC `fl:byte` S2N_HSSH_BIT_AND251) THEN MESON_TAC[];
               FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC]);;

(* the success branch: the witnesses and the invariant *)
let HSSH_HRR_AF_FINAL_TAC =
  W(fun (asl,_) ->
    let f_rc = hssh_find_exact asl `read (memory :> bytes32 (word_add
      (conn:int64) (word 1896))) s' = rc` in
    let f_rc0 = hssh_find_exact asl `rc:int32 = word 0` in
    ASSUME_TAC (REWRITE_RULE[f_rc0] f_rc)) THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `s':armstate`; `bdata:int64`; `bsize:int32`; `hwm:int32`;
                `sidlen:byte`] S2N_HSSH_HRR_STUFFER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN ASSUME_TAC THEN
  DISJ2_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read X0 s' = word 0` then
                  ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `s2n_hsl_keepo (conn:int64) s' = kepto`
                  then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  EXISTS_TAC `ss:byte list` THEN
  EXISTS_TAC `tls_server_hello (s2n_hssh_hrr_sh sid (word(256 * val(cb0:byte) +
    val(cb1:byte)):int16) (ciana:int16))` THEN
  CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_HSL_INV_SPLIT; S2N_HSSH_REST_SPLIT; tls_g_tr; tls_g_fl] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (* F5 (D1b-xv): the trace with the HelloRetryRequest has no        *)
         (* HelloRetryRequest with a cookie: the sender writes the two      *)
         (* extensions                                                      *)
         (fun (asl,w) ->
            if has_const_named "tls_hrr_nocookie" w then
              (REWRITE_TAC[S2N_NC_MSGS_APPEND] THEN
               MATCH_MP_TAC S2N_HSSH_HRR_NOCOOKIE THEN CONJ_TAC THENL
                [FIRST_ASSUM ACCEPT_TAC; S2N_NC_ENTRY_TAC]) (asl,w)
            else NO_TAC (asl,w));
         (* F4 (D1b-vi): the event of the message in flight is the event of *)
         (* the sender                                                      *)
         REWRITE_TAC[tls_ev_event; tls_opt_map; s2n_hsl_send_ev] THEN
         ASM_REWRITE_TAC[tls_opt_map]];;

(* Postcondition: the complete tactic *)
let HSSH_HRR_AF_RQ1_TAC =
  HSSH_AF_KEEPN S2N_HSSH_AGREE8 HSSH_NOVLIST `word_add (conn:int64) (word (1920
    + 1))`
    `read (memory :> bytes8 (word_add (conn:int64) (word (1920 + 1)))) s =
      rq1`;;

let HSSH_HRR_AF_SUITE_TAC =
  W(fun (asl,_) ->
    let k1 = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 176))) s' = secure` in
    let k2 = hssh_find_exact asl `read (memory :> bytes64 (secure:int64)) s' =
      cs` in
    let k3 = hssh_find_exact asl `read (memory :> bytes8 (word_add (cs:int64)
      (word 24))) s' = cb0` in
    let k4 = hssh_find_exact asl `read (memory :> bytes8 (word_add (cs:int64)
      (word 25))) s' = cb1` in
    SUBGOAL_THEN `s2n_conn_suite conn s' = word(256 * val(cb0:byte) +
      val(cb1:byte)):int16` ASSUME_TAC THENL
     [REWRITE_TAC[s2n_conn_suite; s2n_rd_be16; WORD_ADD_0; GSYM WORD_ADD_ASSOC;
       GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[k1; k2; k3; k4];
      ALL_TAC]);;

let HSSH_HRR_AF_KEEPS2_TAC =
  HSSH_AF_KEEPN S2N_HSSH_AGREE64 HSSH_NOVLIST `word_add (conn:int64) (word
    176)`
    `read (memory :> bytes64 (word_add (conn:int64) (word 176))) s = secure`
      THEN
  HSSH_AF_KEEPN S2N_HSSH_AGREE64 HSSH_NOVLIST `secure:int64`
    `read (memory :> bytes64 (secure:int64)) s = cs` THEN
  HSSH_AF_KEEPN S2N_HSSH_AGREE8 HSSH_CS_NOVLIST `word_add (cs:int64) (word 24)`
    `read (memory :> bytes8 (word_add (cs:int64) (word 24))) s = cb0` THEN
  HSSH_AF_KEEPN S2N_HSSH_AGREE8 HSSH_CS_NOVLIST `word_add (cs:int64) (word 25)`
    `read (memory :> bytes8 (word_add (cs:int64) (word 25))) s = cb1` THEN
  HSSH_AF_KEEPN S2N_HSSH_AGREE64 HSSH_NOVLIST `word_add (conn:int64) (word
    1912)`
    `read (memory :> bytes64 (word_add (conn:int64) (word 1912))) s = hs`;;

let HSSH_HRR_AFTER_Q_TAC =
  HSSH_HRR_AF_HEAP_TAC THEN
  HSSH_HRR_AF_Q1_TAC THEN HSSH_HRR_AF_Q2_TAC THEN
  HSSH_HRR_AF_EXTS_TAC THEN HSSH_HRR_AF_AGREE_TAC THEN
  HSSH_HRR_AF_DEC_TAC THEN HSSH_HRR_AF_BLIND_TAC THEN
  HSSH_HRR_AF_KEEPS_TAC THEN HSSH_HRR_AF_BODY_TAC THEN
  HSSH_HRR_AF_LEN_TAC THEN HSSH_HRR_AF_KEEPS2_TAC THEN
  HSSH_HRR_AF_RQ1_TAC THEN HSSH_HRR_AF_RQ_TAC THEN
  HSSH_HRR_AF_KEEPS3_TAC THEN
  HSSH_HRR_AF_SUITE_TAC THEN HSSH_HRR_AF_PRE_TAC THEN
  HSSH_HRR_AF_TABLE_TAC THEN
  HSSH_HRR_AF_HASHES_TAC THEN HSSH_HRR_AF_ABS_TAC THEN
  HSSH_HRR_AF_KEXEQ_TAC THEN HSSH_HRR_AF_SLOTS_TAC THEN
  HSSH_HRR_AF_BIT4_TAC THEN HSSH_HRR_AF_BIT0_TAC THEN
  HSSH_HRR_AF_CORE_TAC THEN HSSH_HRR_AF_HDR_TAC THEN
  HSSH_HRR_AF_IO_TAC THEN HSSH_HRR_AF_KEEPO_TAC THEN
  HSSH_HRR_AF_HIO_TAC THEN HSSH_HRR_AF_FINAL_TAC;;

let HSSH_HRR_AFTER_TAC =
  HSSH_HRR_AFTER_INTRO_TAC THEN HSSH_HRR_AF_SIMP_TAC THEN
  HSSH_HRR_AF_FRAME_FACTS_TAC THEN
  CONJ_TAC THENL [HSSH_HRR_AFTER_Q_TAC; HSSH_HRR_AF_FRAME_TAC];;
