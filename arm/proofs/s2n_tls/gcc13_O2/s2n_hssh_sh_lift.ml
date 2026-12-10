(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lift of s2n_server_hello_send to the contract of the handlers of the  *)
(* messages that the server sends (s2n_hs_send_contract_rep of               *)
(* s2n_hsl_defs.ml) for the ServerHello (message type server_hello, sh = T): *)
(* the tactics of the proof of S2N_HSSH_SH_SEND_CONTRACT in                  *)
(* s2n_contracts_discharged_hssh_sh.ml.                                      *)
(*                                                                           *)
(* The theorem of the handler is the fair key-carrying statement of          *)
(* s2n_hssh_sh_fair_spec.ml (the statement of                                *)
(* s2n_hssh_server_hello_send_kx_spec.ml with the random generator fair, see *)
(* its header), for the callbacks of the list of the ServerHello with the    *)
(* KEM parameters of the connection kept (S2N_HSSH_SH_KEM_KEEP of            *)
(* s2n_hssh_sh_kem_keep_spec.ml: the lemma of                                *)
(* s2n_hssh_server_hello_send_kx_callbacks_spec.ml with the clause of        *)
(* s2n_hssh_kem_kept in the relation of the callbacks); the allocator model  *)
(* of the contract has the blocks of the connection and of its handshake     *)
(* buffer carved out (s2n_hsee_carve.ml), since the handler allocates and    *)
(* frees only objects of AWS-LC's region. It is instantiated at the ghosts   *)
(* that the invariant fixes (the connection, the secure parameters, the      *)
(* suite, the stuffer handshake.io, the tables of the image), and            *)
(* HSL_LIFT_TAC (s2n_hsl_lift.ml) leaves two goals:                          *)
(*                                                                           *)
(*  - the antecedent (HSSH_SH_ANT_TAC): the precondition of the contract     *)
(*    gives that of the theorem: the callbacks (HSSH_SH_CB_TAC), the facts   *)
(*    about the connection (HSSH_SH_CONN_TAC), the blocks of the allocator,  *)
(*    the tables and the data of the image;                                  *)
(*  - the consequent (HSSH_SH_AFTER_TAC): the postcondition and the frame of *)
(*    the theorem give those of the contract. The failure of the handler (X0 *)
(*    = -1) is the frame and the heap only (HSSH_SH_AF_FAIL_TAC); the        *)
(*    success is the agreement of the final state with the entry state       *)
(*    outside the footprint (HSSH_SH_AF_AGR_TAC), the key pair of the        *)
(*    handler (HSSH_SH_AF_JKS_TAC, HSSH_SH_AF_JKS2_TAC: the relation of the  *)
(*    callback of the key share), the blindness of the foot to the regions   *)
(*    written (s2n_hssh_sh_blind, HSSH_SH_AF_BLIND_TAC; the decoders of AWS- *)
(*    LC's region are those of the entry by the ties of the environment),    *)
(*    the bytes of the message, the cursors and the stuffer                  *)
(*    (HSSH_SH_AF_BODY_TAC, HSSH_SH_AF_STF_TAC, HSSH_SH_AF_IO_TAC), the      *)
(*    abstract invariant (S2N_HSSH_INV_ABS_SH), the rest of the invariant    *)
(*    (S2N_HSSH_REST_NK_SH) and the key exchange (S2N_HSSH_KEX_SH), the      *)
(*    heap, and the frame of the contract from that of the theorem           *)
(*    (HSSH_SH_AF_FRAME2_TAC).                                               *)
(*                                                                           *)
(* The part of the invariant that mentions the region (ka,kl) of AWS-LC is   *)
(* the one that the handler changes (it creates the key pair and updates the *)
(* digest contexts): s2n_hssh_sh_foot (s2n_hssh_sh_defs.ml) states the       *)
(* blindness of the rest of the invariant to the regions written up to the   *)
(* decoders that the handler keeps.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_server_hello_send_kx_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_kem_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;


(* ------------------------------------------------------------------------- *)
(* The lift of s2n_server_hello_send: the instantiated theorem               *)
(* ------------------------------------------------------------------------- *)


let S2N_HSSH_ENV_SLOTS_SH = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 0xf86e8))) s =
     (word (pc + 0x2f1d4):int64) /\
     read (memory :> bytes64(word(pc + 0xf8708))) s =
     (word (pc + 0x2ef20):int64) /\
     read (memory :> bytes64(word(pc + 0xf8728))) s =
     (word (pc + 0x2ef20):int64) /\
     read (memory :> bytes64(word(pc + 0xf8748))) s =
     (word (pc + 0x2ef20):int64) /\
     read (memory :> bytes64(word(pc + 0xfb0a0))) s =
     (word (pc + 0xfb410):int64) /\
     read (memory :> bytes64(word(pc + 0xfb0a8))) s =
     (word (pc + 0xfb2f8):int64) /\
     read (memory :> bytes64(word(pc + 0xfb0b0))) s =
     (word (pc + 0xfb348):int64) /\
     read (memory :> bytes64(word(pc + 0xfb300))) s =
     (word (pc + 0x47eb0):int64) /\
     read (memory :> bytes64(word(pc + 0xfb310))) s =
     (word (pc + 0x45920):int64) /\
     read (memory :> bytes64(word(pc + 0xfb350))) s =
     (word (pc + 0x48830):int64) /\
     read (memory :> bytes64(word(pc + 0xfb360))) s =
     (word (pc + 0x48670):int64) /\
     read (memory :> bytes64(word(pc + 0xfb418))) s =
     (word (pc + 0x49340):int64) /\
     read (memory :> bytes64(word(pc + 0xfb428))) s =
     (word (pc + 0x45940):int64) /\
     read (memory :> bytes64(word(pc + 0xff658))) s =
     (imp "EVP_PKEY_CTX_free":int64) /\
     read (memory :> bytes64(word(pc + 0xff690))) s =
     (imp "EVP_PKEY_kem_new_raw_public_key":int64) /\
     read (memory :> bytes64(word(pc + 0xff698))) s =
     (imp "EVP_PKEY_CTX_new":int64) /\
     read (memory :> bytes64(word(pc + 0xff6b0))) s =
     (imp "EVP_PKEY_keygen":int64) /\
     read (memory :> bytes64(word(pc + 0xff830))) s =
     (imp "EVP_PKEY_get1_tls_encodedpoint":int64) /\
     read (memory :> bytes64(word(pc + 0xff8c0))) s =
     (imp "RAND_public_bytes":int64) /\
     read (memory :> bytes64(word(pc + 0xff9f0))) s =
     (imp "EVP_PKEY_CTX_new_id":int64) /\
     read (memory :> bytes64(word(pc + 0xffa90))) s =
     (imp "EVP_PKEY_paramgen_init":int64) /\
     read (memory :> bytes64(word(pc + 0xffad0))) s =
     (imp "EVP_PKEY_encapsulate":int64) /\
     read (memory :> bytes64(word(pc + 0xffae8))) s =
     (imp "EVP_PKEY_free":int64) /\
     read (memory :> bytes64(word(pc + 0xffb08))) s =
     (imp "malloc":int64) /\
     read (memory :> bytes64(word(pc + 0xffb20))) s =
     (imp "EVP_PKEY_paramgen":int64) /\
     read (memory :> bytes64(word(pc + 0xffb48))) s =
     (imp "EVP_PKEY_CTX_set_ec_paramgen_curve_nid":int64) /\
     read (memory :> bytes64(word(pc + 0xffc38))) s =
     (imp "EVP_PKEY_keygen_init":int64) /\
     read (memory :> bytes64(word(pc + 0xffcb8))) s =
     (imp "free":int64) /\
     read (memory :> bytes64(word(pc + 0xffd28))) s =
     (imp "memmove":int64) /\
     read (memory :> bytes64(word(pc + 0xffd30))) s =
     (imp "__tls_get_addr":int64) /\
     read (memory :> bytes64(word(pc + 0xffd38))) s =
     (imp "OPENSSL_free":int64) /\
     read (memory :> bytes64(word(pc + 0xffdd0))) s =
     (imp "memset":int64) /\
     read (memory :> bytes64(word(pc + 0xffe50))) s =
     (word (pc + 0xf8690):int64) /\
     read (memory :> bytes64(word(pc + 0x100168))) s =
     (word (pc + 0xfb0a0):int64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xf86e8; 0xf8708; 0xf8728; 0xf8748; 0xfb0a0;
             0xfb0a8; 0xfb0b0; 0xfb300; 0xfb310; 0xfb350;
             0xfb360; 0xfb418; 0xfb428; 0xff658; 0xff690;
             0xff698; 0xff6b0; 0xff830; 0xff8c0; 0xff9f0;
             0xffa90; 0xffad0; 0xffae8; 0xffb08; 0xffb20;
             0xffb48; 0xffc38; 0xffcb8; 0xffd28; 0xffd30;
             0xffd38; 0xffdd0; 0xffe50; 0x100168]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* the ghosts of the entry state of the ServerHello lift, the instantiated
   theorem, the setup *)
let hssh_sh_ghosts = [
  `secure:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_connection__secure)))`;
  `cs:int64`, `read (memory :> bytes64 (secure:int64))`;
  `sv:byte`, `read (memory :> bytes8 (word_add (conn:int64) (word
    s2n_connection__server_protocol_version)))`;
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
  `cc:num`, `read (memory :> bytes(conn:int64,s2n_connection_size))`;
  `sm:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__state_machine)))`;
  `htype:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__handshake_type)))`;
  `mn:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_connection__handshake__message_number)))`;
  `curve:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_ecdhe_server_curve)))`;
  `ciana:int16`, `read (memory :> bytes16 (curve:int64))`;
  `cnid:int32`, `read (memory :> bytes32 (word_add (curve:int64) (word 4)))`;
  `ccs:byte`, `read (memory :> bytes8 (word_add (curve:int64) (word 16)))`;
  `cgk:int64`, `read (memory :> bytes64 (word_add (curve:int64) (word 24)))`;
  `ccurve:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_ecdhe_client_curve)))`;
  `cpkey:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_ecdhe_client_pkey)))`;
  `skem:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_kss_pq_skem)))`;
  `ckg:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_kss_pq_ckg)))`;
  `ckem:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_kss_pq_ckem)))`;
  `cpkdata:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_kss_pq_cpkdata)))`;
  `cpksz:int32`, `read (memory :> bytes32 (word_add (conn:int64) (word
    s2n_kss_pq_cpksz)))`;
  `hcurve:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_kss_hpe_curve)))`;
  `pklen:int16`, `read (memory :> bytes16 (word_add (ckem:int64) (word
    s2n_kem__public_key_length)))`;
  `hnid:int32`, `read (memory :> bytes32 (word_add (hcurve:int64) (word 4)))`;
  `hcs:byte`, `read (memory :> bytes8 (word_add (hcurve:int64) (word 16)))`;
  `hgk:int64`, `read (memory :> bytes64 (word_add (hcurve:int64) (word 24)))`;
  `config:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_connection__config)))`;
  `override:int64`, `read (memory :> bytes64 (word_add (conn:int64) (word
    s2n_connection__security_policy_override)))`;
  `cpolicy:int64`, `read (memory :> bytes64 (word_add (config:int64) (word
    s2n_config__security_policy)))`;
  `eprefs:int64`, `read (memory :> bytes64 (word_add (if (override:int64) =
    word 0 then (cpolicy:int64) else override) (word
    s2n_security_policy__ecc_preferences)))`;
  `kprefs:int64`, `read (memory :> bytes64 (word_add (if (override:int64) =
    word 0 then (cpolicy:int64) else override) (word
    s2n_security_policy__kem_preferences)))`;
  `cnt:byte`, `read (memory :> bytes8 (word_add (kprefs:int64) (word
    s2n_kem_preferences__tls13_kem_group_count)))`;
  `groups:int64`, `read (memory :> bytes64 (word_add (kprefs:int64) (word
    s2n_kem_preferences__tls13_kem_groups)))`;
  `xv:num`, `read (memory :> bytes(config:int64,s2n_config_size))`;
  `m:num`, `read (memory :> bytes(ka:int64,kl))`;
  `dv:num`, `read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))`;
  `cont:int64#num->num`, `\s:armstate. \blk:int64#num. read (memory :> bytes
    blk) s`];;

let HSSH_SH_GHOSTS_TAC =
  EVERY (map (fun (v,f) -> HSSH_GHOST_TAC v f) hssh_sh_ghosts);;

(* the instantiated theorem of the ServerHello handler *)
let hssh_sh_bl =
  `[conn:int64,s2n_connection_size; bdata:int64,val(bsize:int32)]`;;

let hssh_sh_thm =
  let th = S2N_HSSH_SH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  SPECL
   [`conn:int64`; `secure:int64`; `cs:int64`; `sv:byte`; `av:byte`;
    `sidlen:byte`; `sid:byte list`;
    `word(256 * val (cb0:byte) + val (cb1:byte)):int16`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `cc:num`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `3`;
    `word(pc + data_tls13_server_hello_extensions):int64`;
    `\j. word(pc + EL j [data_s2n_server_supported_versions_extension;
                         data_s2n_server_key_share_extension;
                         data_s2n_server_psk_extension]):int64`;
    `\j. EL j [word 43; word 51; word 41]:int16`;
    `\j. EL j [word 1; word 1; word 1]:byte`;
    `\j. EL j [word 0; word 34; word 34]:int16`;
    `\j. s2n_shsc_send_gcc13_O2 pc j`;
    `\j. s2n_shsc_should_gcc13_O2 pc j`;
    `\j. s2n_shsc_b_gcc13_O2 cc j`;
    `\j. s2n_shsc_ps_gcc13_O2
          (s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey skem ckg ckem
            cpkdata cpksz hcurve) j`;
    `\j. s2n_shsc_l_gcc13_O2 cc ccs j`;
    `\j. s2n_shsc_d_gcc13_O2 cc ciana cnid ccs pub j`;
    `s2n_shkx_JK_gcc13_O2 kv pkv pub ciana cnid ccs`;
    `rcv:num`; `snt:num`; `h:H`;
    `s2n_hsee_carves_live (live:H->(int64#num)list)
      [conn:int64,s2n_connection_size;
                                bdata:int64,val(bsize:int32)] h`;
    `cont:int64#num->num`; `pc:num`; `ra:int64`; `sp:int64`;
    `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
    `imp "memset":int64`; `imp "RAND_public_bytes":int64`; `sk:num`;
    `rko:num->R`; `kko:num->M`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `config:int64`; `s2n_config_size:num`; `xv:num`; `dv:num`;
    `ka:int64`; `kl:num`; `m:num`;
    `s2n_hsee_carves [conn:int64,s2n_connection_size;
                      bdata:int64,val(bsize:int32)] (regions:(int64#num)list)`;
    `align:num`;
    `s2n_hsee_carves_repr (heap_repr:H->armstate->bool)
      (live:H->(int64#num)list) [conn:int64,s2n_connection_size;
                                          bdata:int64,val(bsize:int32)]`;
    `s2n_hsee_carves_live (live:H->(int64#num)list)
      [conn:int64,s2n_connection_size;
                                bdata:int64,val(bsize:int32)]`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] th;;

let HSSH_SH_SETUP_TAC =
  HSSH_HRR_INTRO_TAC THEN HSSH_SH_GHOSTS_TAC THEN HSL_LIFT_TAC hssh_sh_thm THEN
  CONJ_TAC;;


(* ------------------------------------------------------------------------- *)
(* The lift of s2n_server_hello_send: the antecedent                         *)
(* ------------------------------------------------------------------------- *)


(* the antecedent goal: the facts of the entry state *)
let hssh_find p asl = snd(find (fun (_,th) -> p th) asl);;

let HSSH_SH_ANT0_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC;;

let HSSH_SH_FACTS0_TAC =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_hssh_sh_foot" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_sh_foot] th)
    else NO_TAC) THEN
  W(fun (asl,_) ->
    let inv = snd(find (fun (_,th) -> hsl_is_app "s2n_srv_inv_send_in" th &&
                 not(is_forall(concl th))) asl) in
    let hyps = filter (fun (_,th) -> is_forall(concl th) &&
                 hsl_is_app "s2n_srv_inv_send_in" th) asl in
    let reg = snd(find (fun (_,th) -> hsl_is_app "s2n_hssh_regions" th) hyps)
    and hinv = snd(find (fun (_,th) -> hsl_is_app "s2n_hssh_sh_inv" th) hyps)
    and hpeer = snd(find (fun (_,th) -> hsl_is_app "s2n_hssh_sh_peer" th) hyps)
    in
    let g0 = `TlsGhost ss tr [] ri ro R rest S inp` in
    let sp3 th = SPECL [`h:H`; g0; `s:armstate`] th in
    let pos = snd(find (fun (_,th) -> hsl_is_app "s2n_hssh_sh_pos" th) asl) in
    MP_TAC(MP (sp3 reg) inv) THEN
    MP_TAC(MP (sp3 hinv) (CONJ inv pos)) THEN
    MP_TAC(MP (sp3 hpeer) (CONJ inv pos)) THEN
    STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC);;

let HSSH_SH_FACTS1_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_inv_send_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[S2N_HSL_INV_SPLIT; S2N_HSSH_REST_SPLIT;
        s2n_hssh_rest_nh; S2N_HSSH_CORE_SPLIT] th) else NO_TAC);;

let HSSH_SH_FACTS2_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_mem_in" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_mem_in] th) else NO_TAC) THEN
  W(fun (asl,_) ->
    let env = hssh_find (fun th -> hsl_is_app "s2n_srv_env" th &&
                                   not(is_forall(concl th))) asl in
    let hd_ = hssh_find (fun th -> is_forall(concl th) &&
                  hsl_is_app "s2n_hssh_data" th) asl in
    let hd2 = hssh_find (fun th -> is_forall(concl th) &&
                  hsl_is_app "s2n_hssh_sh_data" th) asl in
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSSH_ENV_SLOTS_SH env) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_data]
      (MP (SPEC `s:armstate` hd_) env)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_sh_data]
      (MP (SPEC `s:armstate` hd2) env)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env] env)) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_regions" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_regions; LET_DEF; LET_END_DEF] th)
     else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_sh_peer" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_sh_peer; LET_DEF; LET_END_DEF;
        tls_g_tr] th)
     else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_sh_inv" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_sh_inv; LET_DEF; LET_END_DEF;
        tls_g_tr] th)
     else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_cfg_apart" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_cfg_apart; LET_DEF; LET_END_DEF]
       th)
     else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_sh_pos" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_sh_pos; tls_g_tr] th)
     else NO_TAC);;

let HSSH_SH_FACTS3_TAC =
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_lib_prims" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_lib_prims; s2n_lib_digest] th)
     else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_tr; tls_g_ri; tls_g_rest; tls_g_fl;
                              tls_g_ss; tls_g_ro; tls_g_R; tls_g_S;
                              tls_g_inp]);;

(* the antecedent goal: blocks, stack, and the goals one by one *)
let HSSH_SH_FACTS6_TAC =
  SUBGOAL_THEN
   `contained (word_sub (sp:int64) (word 65888),65888)
              (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = `65888 <= sk + n` then ACCEPT_TAC th
                            else NO_TAC);
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      FIRST_ASSUM(fun th -> if concl th = `sk + n <= val(sp:int64)` then
                              MP_TAC th else NO_TAC) THEN ARITH_TAC];
    ALL_TAC];;

let HSSH_SH_STACK_FACTS_TAC =
  W(fun (asl,_) ->
    let cth = snd(find (fun (_,th) -> concl th =
      `contained (word_sub (sp:int64) (word 65888),65888)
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

let HSSH_SH_BLK_TAC =
  HSSH_HRR_BLOCKS_TAC THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_bd
    (HSSH_NEQ_PTR `conn:int64` `bdata:int64`) THEN
  HSSH_PAIR_NOV_TAC hssh_b_conn hssh_b_sec HSSH_NEQ_SIZES THEN
  HSSH_PAIR_NOV_TAC hssh_b_sec hssh_b_bd
    (HSSH_NEQ_PTR `secure:int64` `bdata:int64`) THEN
  HSSH_SH_STACK_FACTS_TAC;;

(* the goals of the antecedent, the easy ones *)
let HSSH_SH_G0 = hssh_arith [`sk + n <= val(sp:int64)`; `65888 <= sk + n`];;

let HSSH_SH_G1 = ARITH_TAC;;

let HSSH_SH_G3 = GEN_TAC THEN DISCH_THEN ACCEPT_TAC;;

let HSSH_SH_G4 = hssh_arith [`sk + 352 <= 65536`];;

let HSSH_SH_G14 =
  REWRITE_TAC[S2N_HSSH_BYTELIST2; S2N_HSSH_TLS_U16] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[];;

let HSSH_SH_G15 =
  REWRITE_TAC[s2n_server_extensions_list_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[] THEN HSSH_NORM_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let HSSH_SH_G16 = HSSH_SH_G15;;

let HSSH_SH_G17 =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[GSYM WORD_ADD; WORD_ADD_0] THEN
  CONV_TAC(DEPTH_CONV(HSSH_PC_NORM_CONV ORELSEC NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_shsc_send_gcc13_O2; s2n_shsc_should_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
  CONV_TAC(DEPTH_CONV HSSH_PC_NORM_CONV) THEN REWRITE_TAC[];;

let HSSH_SH_G19 =
  REWRITE_TAC[GSYM ALL_MEM] THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `(\blk. read (memory :> bytes blk) s) =
      (cont:int64#num->num)`
    then SUBST1_TAC(SYM th) else NO_TAC) THEN
  REWRITE_TAC[];;

(* frozen reads: a region contained in a frozen one is read the same *)
let S2N_HSSH_FRZ64 = prove
 (`!(a:int64) (r:int64) n (s:armstate) (s':armstate).
     contained (a,8) (r,n) /\
     read (memory :> bytes(r,n)) s' = read (memory :> bytes(r,n)) s
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES64] THEN
  MP_TAC(SPECL [`a:int64`; `8`; `r:int64`; `n:num`; `s:armstate`;
                `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_HSSH_FRZ32 = prove
 (`!(a:int64) (r:int64) n (s:armstate) (s':armstate).
     contained (a,4) (r,n) /\
     read (memory :> bytes(r,n)) s' = read (memory :> bytes(r,n)) s
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES32] THEN
  MP_TAC(SPECL [`a:int64`; `4`; `r:int64`; `n:num`; `s:armstate`;
                `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_HSSH_FRZ16 = prove
 (`!(a:int64) (r:int64) n (s:armstate) (s':armstate).
     contained (a,2) (r,n) /\
     read (memory :> bytes(r,n)) s' = read (memory :> bytes(r,n)) s
     ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSSH_READ_BYTES16] THEN
  MP_TAC(SPECL [`a:int64`; `2`; `r:int64`; `n:num`; `s:armstate`;
                `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_HSSH_FRZ8 = prove
 (`!(a:int64) (r:int64) n (s:armstate) (s':armstate).
     contained (a,1) (r,n) /\
     read (memory :> bytes(r,n)) s' = read (memory :> bytes(r,n)) s
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN
  MP_TAC(SPECL [`a:int64`; `1`; `r:int64`; `n:num`; `s:armstate`;
                `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* an offset window of a contained region, and a prefix of it *)
let S2N_HSSH_FZ_OFF = prove
 (`!(x:int64) m (r:int64) n j k.
     contained (x,m) (r,n) /\ j + k <= m /\ m < 2 EXP 64
     ==> contained (word_add x (word j),k) (r,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
  MAP_EVERY EXISTS_TAC [`x:int64`; `m:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_FZ_HEAD = prove
 (`!(x:int64) m (r:int64) n k.
     contained (x,m) (r,n) /\ k <= m /\ m < 2 EXP 64
     ==> contained (x,k) (r,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:int64`; `m:num`; `r:int64`; `n:num`; `0`; `k:num`]
               S2N_HSSH_FZ_OFF) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* the four static curves lie in the data *)
let S2N_HSSH_CURVE_FACTS32 = prove
 (`!pc (curve:int64).
     MEM curve [word(pc + data_s2n_ecc_curve_x25519);
                word(pc + data_s2n_ecc_curve_secp521r1);
                word(pc + data_s2n_ecc_curve_secp384r1);
                word(pc + data_s2n_ecc_curve_secp256r1)] /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64
     ==> contained (curve,32) (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC);;

let S2N_HSSH_VAL_BYTES64 = prove
 (`!(a:int64) (s:armstate).
     val(read (memory :> bytes64 a) s) = read (memory :> bytes(a,8)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES64; VAL_WORD;
                                  DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `read memory (s:armstate)`]
                READ_BYTES_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN ACCEPT_TAC);;

let S2N_HSSH_CC_VAL64 = prove
 (`!(conn:int64) (cc:num) off (x:int64) (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\ off + 8 <= 4280 /\
     read (memory :> bytes64 (word_add conn (word off))) s = x
     ==> s2n_extension_send_bytes_gcc13_O2 cc off 8 = val x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_HSSH_VAL_BYTES64] THEN
  MP_TAC(SPECL [`conn:int64`; `cc:num`; `off:num`; `8`; `s:armstate`]
               S2N_HSSH_CC_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let S2N_HSSH_SLOT32 = prove
 (`!(x:int64) i j n (s:armstate) (s':armstate).
     i <= j /\ j + 4 <= i + n /\ i + n < 2 EXP 64 /\
     read (memory :> bytes(word_add x (word i),n)) s' =
     read (memory :> bytes(word_add x (word i),n)) s
     ==> read (memory :> bytes32 (word_add x (word j))) s' =
         read (memory :> bytes32 (word_add x (word j))) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES32] THEN
  MP_TAC(SPECL [`word_add (x:int64) (word j)`; `4`;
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

(* the policy has no TLS 1.3 KEM group: from the configuration relation *)
let S2N_HSSH_CFG_KEM0 = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> (let config = read (memory :> bytes64 (word_add conn
                        (word s2n_connection__config))) s
          and override = read (memory :> bytes64 (word_add conn
                        (word s2n_connection__security_policy_override))) s in
          let cpolicy = read (memory :> bytes64 (word_add config
                        (word s2n_config__security_policy))) s in
          let policy = if override = word 0 then cpolicy else override in
          let kprefs = read (memory :> bytes64 (word_add policy
                         (word s2n_security_policy__kem_preferences))) s in
          ~(kprefs = word 0)
          ==> read (memory :> bytes8 (word_add kprefs
                (word s2n_kem_preferences__tls13_kem_group_count))) s =
              word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_rel; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_MESON_TAC[]);;

let S2N_HSSH_ROOM_SH = prove
 (`!cc (ccs:byte).
     s2n_elsg_room_gcc13_O2 (\j. s2n_shsc_l_gcc13_O2 cc ccs j) 3 =
     (4 + 2) + (4 + 4 + val ccs) + (4 + 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`;
              s2n_elsg_room_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[s2n_shsc_l_gcc13_O2; EL; HD; TL; s2n_shsc_sv_gcc13_O2;
              s2n_shsc_psk_gcc13_O2; LENGTH_TLS_U16;
              tls_supported_versions_server] THEN
  ARITH_TAC);;

(* the static curves: the share size of the curve of the connection is not
   0 and its key generation function is one of the two functions *)
let S2N_HSSH_CURVE_CASES = prove
 (`!pc (curve:int64) (ccs:byte) (cgk:int64) (s:armstate).
     MEM curve [word(pc + 1017552); word(pc + 1017584);
                word(pc + 1017616); word(pc + 1017648)] /\
     read (memory :> bytes8 (word_add curve (word 16))) s = ccs /\
     read (memory :> bytes64 (word_add curve (word 24))) s = cgk /\
     read (memory :> bytes8 (word(pc + 1017568))) s = word 32 /\
     read (memory :> bytes8 (word(pc + 1017600))) s = word 133 /\
     read (memory :> bytes8 (word(pc + 1017632))) s = word 97 /\
     read (memory :> bytes8 (word(pc + 1017664))) s = word 65 /\
     read (memory :> bytes64 (word(pc + 1017576))) s = word(pc + 0x2f1d4) /\
     read (memory :> bytes64 (word(pc + 1017608))) s = word(pc + 0x2ef20) /\
     read (memory :> bytes64 (word(pc + 1017640))) s = word(pc + 0x2ef20) /\
     read (memory :> bytes64 (word(pc + 1017672))) s = word(pc + 0x2ef20)
     ==> ~(ccs = word 0) /\
         (~(cgk = word 0)
          ==> cgk = word(pc + 0x2f1d4) \/ cgk = word(pc + 0x2ef20))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `curve:int64` with Failure _ -> false)) THEN
  RULE_ASSUM_TAC(fun th ->
    try HSSH_NORM_RULE(REWRITE_RULE[GSYM WORD_ADD] th) with Failure _ -> th)
  THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rhs(concl th) = `ccs:byte` then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rhs(concl th) = `cgk:int64` then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[]);;

(* the connection and the buffer carved out of the allocator model *)
let hssh_sh_blm = "[conn:int64,4280; bdata:int64,val(bsize:int32)]";;

let hssh_sh_carved_nov rstr reg_tac =
  SUBGOAL_THEN
    (parse_term ("ALL (nonoverlapping " ^ rstr ^ ") (s2n_hsee_carves " ^
                 hssh_sh_blm ^ " (regions:(int64#num)list))"))
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; reg_tac]];
    ALL_TAC];;

let hssh_sh_carved_block rstr =
  SUBGOAL_THEN
    (parse_term ("ALL (nonoverlapping " ^ rstr ^ ") (s2n_hsee_carves " ^
                 hssh_sh_blm ^ " (regions:(int64#num)list))"))
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_CARVES_BLOCK THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[MEM; PAIR_EQ] THEN CONV_TAC TAUT];
    ALL_TAC];;

let hssh_sh_in_data =
  MATCH_MP_TAC S2N_HSSH_ALL_NOV_CONTAINED THEN
  EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let HSSH_SH_NOWRAP x =
  hsl_with_asm (hsl_asm_is `ALL (\(a:int64,n:num). val a + n < 2 EXP 64)
                              (regions:(int64#num)list)`) (fun allr ->
  W(fun (asl,_) ->
    let ex = snd(find (fun (_,th) -> hsl_is_ex_contained x th) asl) in
    MATCH_ACCEPT_TAC (MATCH_MP S2N_HSL_EX_NOWRAP (CONJ ex allr))));;

let HSSH_SH_CARVE_TAC =
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,1))
                  (regions:(int64#num)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`word 0:int64`; `0`; `1`; `4096`] S2N_HSL_CONTAINED_OFF)
       THEN REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(`s2n_hsee_carves_ok`, hssh_sh_bl)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsee_carves_ok; FST; SND] THEN
    REPEAT CONJ_TAC THEN
    FIRST [ARITH_TAC; HSSH_SH_NOWRAP `conn:int64`;
           HSSH_SH_NOWRAP `bdata:int64`;
           hssh_arith [`1024 <= val(bsize:int32)`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (parse_term ("ALL (nonoverlapping (ea:int64,el:num)) " ^ hssh_sh_blm))
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  W(fun (asl,_) ->
    let find_th p = snd(find (fun (_,th) -> p th) asl) in
    let am = find_th (fun th -> concl th =
      `allocator_model (regions:(int64#num)list) align
         (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
         (alloc:H->num->int64#H) (free:H->int64->H)`) in
    let mc = find_th (fun th -> hsl_is_app "malloc_contract_ib" th &&
                                not(is_forall(concl th))) in
    let fc = find_th (fun th -> hsl_is_app "free_contract_ib" th &&
                                not(is_forall(concl th))) in
    let n0 = find_th (fun th -> concl th =
      `ALL (nonoverlapping (word 0:int64,1)) (regions:(int64#num)list)`) in
    let ok = find_th (fun th -> concl th = mk_comb(`s2n_hsee_carves_ok`,
                                                    hssh_sh_bl)) in
    let ne = find_th (fun th -> concl th = parse_term
      ("ALL (nonoverlapping (ea:int64,el:num)) " ^ hssh_sh_blm)) in
    let th = MATCH_MP S2N_HSEE_CARVES_MODEL
               (end_itlist CONJ [am; mc; fc; n0; ok; ne]) in
    let m = CONJUNCT1 th and ib = CONJUNCT1(CONJUNCT2 th)
    and fi = CONJUNCT2(CONJUNCT2 th) in
    MAP_EVERY ASSUME_TAC
      [m; ib; fi; MATCH_MP ALLOC_IB_MALLOC_OLD (CONJ m ib);
                  MATCH_MP ALLOC_IB_FREE_OLD (CONJ m fi)]) THEN
  (* the regions that the callees and the frames avoid are apart from the
     carved ones *)
  hssh_sh_carved_nov "(word 0:int64,4096)" (FIRST_ASSUM ACCEPT_TAC) THEN
  hssh_sh_carved_nov "(word pc:int64,846976)" (FIRST_ASSUM ACCEPT_TAC) THEN
  hssh_sh_carved_nov "(word(pc + 1016080):int64,205832)"
    (FIRST_ASSUM ACCEPT_TAC) THEN
  hssh_sh_carved_nov "(ea:int64,el:num)" (FIRST_ASSUM ACCEPT_TAC) THEN
  hssh_sh_carved_nov "(config:int64,552)" (FIRST_ASSUM ACCEPT_TAC) THEN
  hssh_sh_carved_nov "(tlsb:int64,36)" (FIRST_ASSUM ACCEPT_TAC) THEN
  hssh_sh_carved_nov "(ka:int64,kl:num)" (FIRST_ASSUM ACCEPT_TAC) THEN
  hssh_sh_carved_nov "(word_sub (sp:int64) (word 65888),65888)"
    (MATCH_MP_TAC S2N_HSSH_ALL_NOV_CONTAINED THEN
     EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
  hssh_sh_carved_nov "(word(pc + 1028256):int64,8 * 3)" hssh_sh_in_data THEN
  hssh_sh_carved_nov "(word(pc + 1029136):int64,40)" hssh_sh_in_data THEN
  hssh_sh_carved_nov "(word(pc + 1028856):int64,40)" hssh_sh_in_data THEN
  hssh_sh_carved_nov "(word(pc + 1028936):int64,40)" hssh_sh_in_data THEN
  hssh_sh_carved_block "(conn:int64,4280)" THEN
  hssh_sh_carved_block "(bdata:int64,val(bsize:int32))";;

(* the callbacks of the list: the instance of the key-carrying lemma *)
let hssh_sh_cb_args =
  let blm = hssh_sh_blm in
  ["pc:num";
   "imp \"__tls_get_addr\":int64"; "imp \"memmove\":int64";
   "imp \"memset\":int64";
   "tlsb:int64"; "ea:int64"; "el:num"; "ev:num";
   "config:int64"; "s2n_config_size:num"; "xv:num"; "dv:num";
   "ka:int64"; "kl:num";
   "s2n_hsee_carves " ^ blm ^ " (regions:(int64#num)list)";
   "align:num";
   "s2n_hsee_carves_repr (heap_repr:H->armstate->bool) \
    (live:H->(int64#num)list) " ^ blm;
   "s2n_hsee_carves_live (live:H->(int64#num)list) " ^ blm;
   "alloc:H->num->int64#H"; "free:H->int64->H";
   "conn:int64"; "cc:num"; "curve:int64"; "sm:int32"; "htype:int32";
   "mn:int32"; "hs12:num";
   "config:int64"; "override:int64"; "cpolicy:int64"; "eprefs:int64";
   "ccurve:int64"; "cpkey:int64"; "ciana:int16"; "cnid:int32"; "ccs:byte";
   "cgk:int64"; "skem:int64"; "kprefs:int64"; "cnt:byte"; "groups:int64";
   "\\j:num. read (memory :> bytes64 (word_add (groups:int64) \
    (word(8 * j)))) (s:armstate)";
   "\\j:num. read (memory :> bytes16 (word_add (read (memory :> bytes64 \
    (word_add (groups:int64) (word(8 * j)))) (s:armstate)) \
    (word s2n_kem_group__iana_id))) s";
   "ckg:int64"; "ckem:int64"; "pklen:int16"; "cpkdata:int64";
   "cpksz:int32"; "hcurve:int64"; "hnid:int32"; "hcs:byte"; "hgk:int64";
   "imp \"malloc\":int64"; "imp \"free\":int64"; "sk:num";
   "imp \"EVP_PKEY_CTX_new_id\":int64";
   "imp \"EVP_PKEY_paramgen_init\":int64";
   "imp \"EVP_PKEY_CTX_set_ec_paramgen_curve_nid\":int64";
   "imp \"EVP_PKEY_paramgen\":int64";
   "imp \"EVP_PKEY_CTX_new\":int64";
   "imp \"EVP_PKEY_keygen_init\":int64";
   "imp \"EVP_PKEY_keygen\":int64";
   "imp \"EVP_PKEY_free\":int64";
   "imp \"EVP_PKEY_CTX_free\":int64";
   "imp \"EVP_PKEY_get1_tls_encodedpoint\":int64";
   "imp \"OPENSSL_free\":int64";
   "imp \"EVP_PKEY_kem_new_raw_public_key\":int64";
   "imp \"EVP_PKEY_encapsulate\":int64";
   "kv:num->int64->kex_obj option"; "kko:num->M"; "pub:tls_pubf";
   "kct:num->byte list->num->byte list";
   "kss:num->byte list->num->byte list";
   "pkv:num->int64->num option"];;

let hssh_sh_cb_inst () =
  ISPECL (map parse_term hssh_sh_cb_args) S2N_HSSH_SH_KEM_KEEP;;

(* facts before the instance: the key exchange contracts, the curve *)
let HSSH_SH_CB_PRE_TAC =
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_lib_kex" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_lib_kex] th) else NO_TAC) THEN
  HSSH_HRR_CB_NZ_CURVE THEN
  FIRST_ASSUM(fun th ->
    if concl th = `MEM (curve:int64) [word(pc + data_s2n_ecc_curve_x25519);
                word(pc + data_s2n_ecc_curve_secp521r1);
                word(pc + data_s2n_ecc_curve_secp384r1);
                word(pc + data_s2n_ecc_curve_secp256r1)]` then
      FIRST_ASSUM(fun th2 ->
        if concl th2 = `pc + libs2n_data + libs2n_data_size <= 2 EXP 64` then
          ASSUME_TAC(MATCH_MP S2N_HSSH_CURVE_FACTS32 (CONJ th th2))
        else NO_TAC)
    else NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`; `curve:int64`; `ccs:byte`; `cgk:int64`;
                `s:armstate`] S2N_HSSH_CURVE_CASES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* the antecedent of the callbacks instance, conjunct by conjunct *)
let HSSH_SH_CB_VAL64 off x =
  MP_TAC(SPECL [`conn:int64`; `cc:num`; off; x; `s:armstate`]
               S2N_HSSH_CC_VAL64) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                            else NO_TAC);
      CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC];;

let hssh_sh_asm_is tm = FIRST_ASSUM(fun th ->
  if concl th = tm then ACCEPT_TAC th else NO_TAC);;

(* an implication whose antecedent contradicts a case fact *)
let hssh_sh_vacuous eq_tm =
  DISCH_THEN(fun th ->
    FIRST_ASSUM(fun e -> if concl e = eq_tm then
                  MP_TAC(REWRITE_RULE[e] th) else NO_TAC)) THEN
  REWRITE_TAC[];;

let hssh_sh_data_r = `word(pc + libs2n_data):int64`
and hssh_sh_data_n = `libs2n_data_size:num`;;

(* containment of a window of a base x inside the region of a fact *)
let hssh_sh_cont0 : tactic = fun (asl,w) ->
  let (a,k),(r,n) =
    let c1 = rator w and r2 = rand w in
    dest_pair(rand c1), dest_pair r2 in
  let base,off =
    match a with
      Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),j)) -> x,j
    | _ -> a,`0` in
  let facts = filter (fun (_,th) ->
      try let c = concl th in
          fst(dest_const(rator(rator c))) = "contained" &&
          fst(dest_pair(rand(rator c))) = base &&
          rand c = mk_pair(r,n)
      with _ -> false) asl in
  let (_,th) = hd facts in
  let m = snd(dest_pair(rand(rator(concl th)))) in
  if off = `0` then
    (MP_TAC(SPECL [base; m; r; n; k] S2N_HSSH_FZ_HEAD) THEN ANTS_TAC THENL
      [CONJ_TAC THENL [ACCEPT_TAC th; CONJ_TAC THENL
         [FIRST [ARITH_TAC; hssh_arith [`val(cnt:byte) < 256`]];
          FIRST [ARITH_TAC; hssh_arith [`val(cnt:byte) < 256`]]]];
       DISCH_THEN ACCEPT_TAC]) (asl,w)
  else
    (MP_TAC(SPECL [base; m; r; n; off; k] S2N_HSSH_FZ_OFF) THEN ANTS_TAC THENL
      [CONJ_TAC THENL [ACCEPT_TAC th; CONJ_TAC THENL
         [FIRST [ARITH_TAC; hssh_arith [`val(cnt:byte) < 256`; `j <
           val(cnt:byte)`]];
          FIRST [ARITH_TAC; hssh_arith [`val(cnt:byte) < 256`]]]];
       DISCH_THEN ACCEPT_TAC]) (asl,w);;

let hssh_sh_cont = FIRST [FIRST_ASSUM ACCEPT_TAC; hssh_sh_cont0];;

let hssh_sh_frz_of w =
  match fst(dest_const(rator(rand(rand(rator(lhs w)))))) with
    "bytes64" -> S2N_HSSH_FRZ64 | "bytes32" -> S2N_HSSH_FRZ32
  | "bytes16" -> S2N_HSSH_FRZ16 | "bytes8" -> S2N_HSSH_FRZ8
  | _ -> failwith "hssh_sh_frz_of";;

(* a read at s' of a window of the region (r,n): the read at s *)
let HSSH_SH_FZ r n cont_tac : tactic = fun (asl,w) ->
  let frz = hssh_sh_frz_of w in
  let a = rand(rand(rand(rator(lhs w)))) in
  (MP_TAC(SPECL [a; r; n; `s:armstate`; `s':armstate`] frz) THEN
   ANTS_TAC THENL [CONJ_TAC THENL [cont_tac; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC]
   THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   TRY(FIRST_ASSUM ACCEPT_TAC)) (asl,w);;

let HSSH_SH_FZD = HSSH_SH_FZ hssh_sh_data_r hssh_sh_data_n
   (FIRST [hssh_sh_cont; (MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC)]);;

let HSSH_SH_FZPC = HSSH_SH_FZ hssh_sh_data_r hssh_sh_data_n
   (MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC);;

let HSSH_SH_FZC = HSSH_SH_FZ `config:int64` `552`
   (FIRST [hssh_sh_cont; (REWRITE_TAC[CONTAINED_REFL])]);;

(* the big conjunct: facts at any state with the same data and config *)
let HSSH_SH_CB_FORALL =
  X_GEN_TAC `s':armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "D") (CONJUNCTS_THEN2 (LABEL_TAC "X")
                                         (K ALL_TAC)))) THEN
  SUBGOAL_THEN `read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
    s' =
                read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                  s`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read (memory :> bytes(word (pc +
     1016080),205832)) s = dv` then
        USE_THEN "D" (fun d -> ACCEPT_TAC(TRANS d (SYM th))) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(config:int64,552)) s' =
                read (memory :> bytes(config:int64,552)) s`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read (memory :>
     bytes(config:int64,552)) s = xv` then
        USE_THEN "X" (fun d -> ACCEPT_TAC(TRANS d (SYM th))) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (config:int64,552) (config,552)` ASSUME_TAC THENL
   [REWRITE_TAC[CONTAINED_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `val(cnt:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `cnt:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT CONJ_TAC;;

let HSSH_SH_TABLE x k =
  MP_TAC(SPECL [x; k; hssh_sh_data_r; hssh_sh_data_n; `s:armstate`;
                `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;;

let hssh_sh_kprefs_tac =
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(kprefs:int64 = word 0)` &&
       has_const_named "contained" (rand(concl th))
    then ASSUME_TAC(MP th (ASSUME `~(kprefs:int64 = word 0)`)) else NO_TAC)
      THEN
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(kprefs:int64 = word 0)` &&
       rand(concl th) = `cnt:byte = word 0`
    then ASSUME_TAC(MP th (ASSUME `~(kprefs:int64 = word 0)`)) else NO_TAC)
      THEN
  REPEAT CONJ_TAC THENL
   [HSSH_SH_FZD; HSSH_SH_FZD;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if concl th = `cnt:byte = word 0` then
                    SUBST_ALL_TAC th else NO_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `j < val(word 0:byte)`)) THEN
    REWRITE_TAC[VAL_WORD_0; LT]];;

(* the callbacks: the whole tactic *)
let hssh_sh_cb_first = [
 hssh_sh_asm_is `allocator_model (s2n_hsee_carves [conn:int64,4280;
   bdata:int64,val(bsize:int32)] (regions:(int64#num)list)) align
   (s2n_hsee_carves_repr (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) [conn:int64,4280; bdata:int64,val(bsize:int32)])
   (s2n_hsee_carves_live live [conn:int64,4280; bdata:int64,val(bsize:int32)])
   (alloc:H->num->int64#H) (free:H->int64->H)`;
 FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 FIRST_ASSUM(fun th -> if concl th = `s2n_conn_message_type_gcc13_O2 (sm:int32)
   (hs12:num) (val(htype:int32)) (val(mn:int32)) = 1` then REWRITE_TAC[th] THEN
   CONV_TAC NUM_REDUCE_CONV else NO_TAC);
 FIRST_ASSUM ACCEPT_TAC;
 hssh_arith [`val(mn:int32) < 30`];
 FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
 HSSH_HRR_CB_VAL32 `2060` `sm:int32`;
 HSSH_HRR_CB_VAL32 `2028` `htype:int32`;
 HSSH_HRR_CB_VAL32 `2032` `mn:int32`;
 HSSH_SH_CB_VAL64 `8` `config:int64`;
 HSSH_SH_CB_VAL64 `16` `override:int64`;
 HSSH_HRR_G6;
 REWRITE_TAC[MEM] THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN DISJ1_TAC THEN
   FIRST_ASSUM ACCEPT_TAC;
 hssh_sh_vacuous `ckem:int64 = word 0`;
 DISCH_TAC THEN DISJ2_TAC THEN REWRITE_TAC[CONTAINED_REFL];
 DISCH_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let hssh_sh_cb_forall_list =
  [HSSH_SH_FZD; HSSH_SH_FZD; HSSH_SH_FZD; HSSH_SH_FZD;
   DISCH_TAC THEN CONJ_TAC THENL
    [HSSH_SH_FZC; DISCH_TAC THEN CONJ_TAC THENL [HSSH_SH_FZD; HSSH_SH_FZD]];
   hssh_sh_vacuous `ckem:int64 = word 0`;
   hssh_sh_kprefs_tac;
   hssh_sh_vacuous `hcurve:int64 = word 0`;
   HSSH_SH_TABLE `word(pc + data_tls13_handshakes):int64` `32768`;
   HSSH_SH_TABLE `word(pc + data_handshakes):int64` `32768`] @
  map (fun i -> HSSH_SH_FZPC) (1--19);;

let HSSH_SH_CB_TAC =
  MP_TAC (hssh_sh_cb_inst ()) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
      (hssh_sh_cb_first @ [HSSH_SH_CB_FORALL THENL hssh_sh_cb_forall_list]);
    DISCH_TAC];;

(* the remaining goals of the antecedent *)
let HSSH_SH_CTR =
  X_GEN_TAC `j:num` THEN X_GEN_TAC `r:byte list` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       has_const_named "s2n_extension_send_send_jcontract_gcc13_O2"
         (concl th) &&
       can (find_term (fun t -> t = `LENGTH(r':byte list) = 32`)) (concl th)
          || (is_forall(concl th) &&
       has_const_named "s2n_extension_send_send_jcontract_gcc13_O2"
         (concl th))
    then
      MP_TAC(SPECL [`r:byte list`;
        `s2n_els_snt_gcc13_O2 (\j:num. EL j [word 43; word 51; word 41]:int16)
           (\j:num. EL j [word 1; word 1; word 1]:byte)
           (\j:num. EL j [word 0; word 34; word 34]:int16)
           (\j:num. s2n_shsc_b_gcc13_O2 cc j) (av:byte) (rcv:num) (snt:num)
           (j:num)`] th)
    else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let HSSH_SH_MONO =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         has_const_named "s2n_extension_send_send_jcontract_gcc13_O2"
           (concl th)
      then
        MP_TAC(SPECL [`REPLICATE 32 (word 0:byte)`; `0`] th)
      else NO_TAC) THEN
    ANTS_TAC THENL [REWRITE_TAC[LENGTH_REPLICATE]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    HSSH_HRR_CB_J3 (REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM]);
    HSSH_HRR_CB_J3 HSSH_HRR_CB_NZ;
    HSSH_HRR_CB_J3 (REWRITE_TAC[s2n_shsc_should_gcc13_O2] THEN
             CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
             HSSH_HRR_CB_NZ);
    HSSH_HRR_CB_J3 (REWRITE_TAC[s2n_shsc_send_gcc13_O2] THEN
             CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
             HSSH_HRR_CB_NZ)];;

let hssh_sh_slot_tac : tactic = fun (asl,w) ->
  let a = rand(rand(rand(rator(lhs w)))) in
  let k = rand(rand a) in
  let big = fst(dest_const(rator(rand(rand(rator(lhs w)))))) = "bytes64" in
  let lem = if big then S2N_HSSH_SLOT64 else S2N_HSSH_SLOT32 in
  (MP_TAC(SPECL [`conn:int64`; `592`; k; `440`; `s:armstate`; `s':armstate`]
                lem) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL [ARITH_TAC; ARITH_TAC; ARITH_TAC;
                            FIRST_ASSUM ACCEPT_TAC];
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     FIRST_ASSUM ACCEPT_TAC]) (asl,w);;

let HSSH_SH_KEX0 =
  REWRITE_TAC[s2n_shsc_ps_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[COND_CLAUSES; s2n_kssg_kex_gcc13_O2] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `cc:num`; `592`; `440`; `s:armstate`]
               S2N_HSSH_CC_SLICE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                            else NO_TAC);
      ARITH_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add (conn:int64) (word 592),440)) s' =
    read (memory :> bytes(word_add (conn:int64) (word 592),440)) s`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th1 ->
      if is_eq(concl th1) &&
         rhs(concl th1) = `s2n_extension_send_bytes_gcc13_O2 cc 592 440` &&
         free_in `s':armstate` (concl th1)
      then
        FIRST_ASSUM(fun th2 ->
          if is_eq(concl th2) &&
             rhs(concl th2) = `s2n_extension_send_bytes_gcc13_O2 cc 592 440`
             && free_in `s:armstate` (lhs(concl th2)) &&
             not(free_in `s':armstate` (concl th2))
          then ACCEPT_TAC(TRANS th1 (SYM th2)) else NO_TAC)
      else NO_TAC);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN hssh_sh_slot_tac;;

let HSSH_SH_SK = hssh_arith [`sk + 352 <= 65536`];;

(* the facts of the configuration apart from the frames, one by one *)
let HSSH_SH_CFGF_TAC =
  FIRST_ASSUM(fun th ->
    let ok = (try let c = concl th in
        fst(dest_const(rator(rator c))) = "ALL" &&
        rand(rator c) = `nonoverlapping (config:int64,552)` &&
        can dest_list (rand c)
      with _ -> false) in
    if ok then STRIP_ASSUME_TAC(REWRITE_RULE[ALL] th) else NO_TAC);;

let HSSH_SH_ROOM_LT =
  REWRITE_TAC[S2N_HSSH_ROOM_SH] THEN
  MP_TAC(ISPEC `ccs:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC;;

let HSSH_SH_ROOM =
  REWRITE_TAC[S2N_HSSH_ROOM_SH] THEN
  SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `wc:int32 = word 4` then
       (SUBST1_TAC th THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV) else NO_TAC);
    ALL_TAC] THEN
  MP_TAC(ISPEC `ccs:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  hssh_arith [`val(wc:int32) = 4`; `val(sidlen:byte) <= 32`;
              `1024 <= val(bsize:int32)`];;

let HSSH_SH_CONN_TAC =
  DISCH_TAC THEN HSSH_HRR_FACTS10_TAC THEN
  REPEAT CONJ_TAC THENL
   [HSSH_SH_NOWRAP `conn:int64`;
    FIRST_ASSUM ACCEPT_TAC;
    hssh_arith [`val(mn:int32) < 30`];
    REWRITE_TAC[ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    HSSH_NOVLIST;
    HSSH_NOVLIST;
    HSSH_J3 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; HSSH_NOVLIST]);
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(SPEC `pc:num` S2N_HSSH_CS_NOWRAP) THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      HSSH_NOVLIST;
      HSSH_CS_NOVLIST;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      HSSH_SH_ROOM;
      HSSH_SH_ROOM_LT;
      HSSH_SH_NOWRAP `bdata:int64`;
      FIRST_ASSUM ACCEPT_TAC;
      HSSH_NOVLIST;
      HSSH_J3 HSSH_NOVLIST]];;

let HSSH_SH_REPR =
  MP_TAC(SPECL [hssh_sh_bl; `heap_repr:H->armstate->bool`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`]
               S2N_HSEE_CARVES_REPR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN
    FIRST_ASSUM(fun th -> if concl th = `~(bdata:int64 = conn)` then
                  MP_TAC th else NO_TAC) THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let HSSH_SH_KEM0_TAC =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_cfg_rel" th && not(is_forall(concl th)) &&
       not(is_imp(concl th))
    then ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]
           (MATCH_MP S2N_HSSH_CFG_KEM0 th))
    else NO_TAC) THEN HSSH_HRR_FACTS4_TAC;;

(* the whole antecedent tactic *)
let HSSH_SH_ANT_TAC =
  HSSH_SH_ANT0_TAC THEN
  HSSH_SH_FACTS0_TAC THEN HSSH_SH_FACTS1_TAC THEN HSSH_SH_FACTS2_TAC THEN
  HSSH_SH_FACTS3_TAC THEN
  HSSH_HRR_FACTS4_TAC THEN HSSH_HRR_FACTS5_TAC THEN
  HSSH_SH_FACTS6_TAC THEN
  HSSH_HRR_FACTS7_TAC THEN HSSH_HRR_FACTS8_TAC THEN HSSH_HRR_FACTS9_TAC THEN
  HSSH_SH_BLK_TAC THEN HSSH_SH_CFGF_TAC THEN HSSH_SH_CARVE_TAC THEN
  HSSH_SH_KEM0_TAC THEN HSSH_SH_CB_PRE_TAC THEN HSSH_SH_CB_TAC THEN
  REPEAT CONJ_TAC THEN TRY HSSH_HRR_EASY_TAC THENL
   [HSSH_SH_G0; HSSH_SH_G1; HSSH_SH_G3; HSSH_SH_SK;
    HSSH_SH_CTR; HSSH_SH_MONO; HSSH_SH_KEX0; HSSH_HRR_G6;
    REWRITE_TAC[ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    HSSH_HRR_NOV5; HSSH_HRR_NOV; HSSH_HRR_NOV;
    HSSH_SH_CONN_TAC;
    HSSH_SH_G14; HSSH_SH_G15; HSSH_SH_G15; HSSH_SH_G17;
    HSSH_SH_REPR; HSSH_SH_G19];;


(* ------------------------------------------------------------------------- *)
(* The lift of s2n_server_hello_send: the postcondition (lemmas)             *)
(* ------------------------------------------------------------------------- *)


let S2N_HSSH_MAYCHANGE_APPEND = prove
 (`!(l1:((armstate,num)component)list) (l2:((armstate,num)component)list).
     MAYCHANGE (APPEND l1 l2) = MAYCHANGE l1 ,, MAYCHANGE l2`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; MAYCHANGE_LID] THEN
  ASM_REWRITE_TAC[MAYCHANGE; GSYM SEQ_ASSOC]);;

(* the frame of the theorem as the frame of the regions W *)
let hssh_sh_frame_w =
  `[word_sub (sp:int64) (word 65888),65888;
    word_add (conn:int64) (word 1506),32;
    word_add conn (word 165),1;
    word_add (bdata:int64) (word(val(wc:int32))),
      val(bsize:int32) - val(wc:int32);
    word_add conn (word 1896),13; word_add conn (word 80),3;
    word_add conn (word 592),440; ka:int64,kl:num; tlsb:int64,36]`;;

let S2N_HSSH_SH_AGREE = prove
 (`!(a:int64) (live:H->(int64#num)list) (h:H) (bl:(int64#num)list)
    (regions:(int64#num)list) (w:(int64#num)list) (W:(int64#num)list)
    (s:armstate) (s':armstate).
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r)
                     (APPEND w (s2n_hsee_carves bl regions)))) s s' /\
     ALL (nonoverlapping (a,1)) W /\
     (ALL (nonoverlapping (a,1)) W ==> ALL (nonoverlapping (a,1)) w) /\
     ALL (nonoverlapping (word 0:int64,1)) regions /\ s2n_hsee_carves_ok bl /\
     (!x. MEM x bl ==> ALL (nonoverlapping x) (s2n_hsee_carves bl regions)) /\
     PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h) /\
     ALL (\x. MEM x (live h)) bl /\
     ALL (\blk. read (memory :> bytes blk) s' = read (memory :> bytes blk) s)
         (s2n_hsee_carves_live live bl h) /\
     (EX (contained (a,1)) (live h) \/ ALL (nonoverlapping (a,1)) regions)
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast (CONJUNCTS th)) THEN
                       MP_TAC (last (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (a,1)) (s2n_hsee_carves bl regions)
    ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`
   ASSUME_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP)) THEN
    EXISTS_TAC `APPEND (w:(int64#num)list) (s2n_hsee_carves bl regions)` THEN
    REWRITE_TAC[ALL_APPEND] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `MEM (FST(b:int64#num)) (MAP FST (bl:(int64#num)list))` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "MAP" (concl th) && has_const_named "MEM" (concl th)))
      THEN
      REWRITE_TAC[MEM_MAP] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:int64#num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `b:int64#num = x` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC S2N_HSSH_PAIRWISE_NE THEN
        EXISTS_TAC `(live:H->(int64#num)list) (h:H)` THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC S2N_HSSH_ALL_NOV_CONTAINED THEN
        EXISTS_TAC `x:int64#num` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `MEM (b:int64#num) (s2n_hsee_carves_live (live:H->(int64#num)list)
                             (bl:(int64#num)list) (h:H))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[S2N_HSEE_CARVES_LIVE]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "ALL" (concl th) &&
        has_const_named "s2n_hsee_carves_live" (concl th))) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `1`; `FST(b:int64#num)`; `SND(b:int64#num)`;
                    `s:armstate`; `s':armstate`] S2N_HSSH_CONTAINED_READ) THEN
      REWRITE_TAC[PAIR] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN
      REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN ASM_REWRITE_TAC[]]);;

(* the extensions of the ServerHello list: the flags of the three types *)
let S2N_HSSH_SH_FLAGS = prove
 (`!cc rcv.
     word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)):byte =
     word 34 /\
     word(cc DIV 2 EXP (8 * s2n_connection__psk_params__chosen_psk)):int64 =
     word 0 /\
     ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 43)) /\
     ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 51))
     ==> s2n_els_sent_gcc13_O2 (word 43) (word 1) (word 0)
          (s2n_shsc_b_gcc13_O2 cc 0) (word 34) rcv /\
         s2n_els_sent_gcc13_O2 (word 51) (word 1) (word 34)
          (s2n_shsc_b_gcc13_O2 cc 1) (word 34) rcv /\
         ~s2n_els_sent_gcc13_O2 (word 41) (word 1) (word 34)
          (s2n_shsc_b_gcc13_O2 cc 2) (word 34) rcv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_shsc_b_gcc13_O2 cc 0` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_shsc_b_gcc13_O2; s2n_connection_protocol_version_gcc13_O2]
     THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC WORD_RED_CONV ORELSEC NUM_RED_CONV))
      THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_shsc_b_gcc13_O2 cc 1` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_shsc_b_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s2n_shsc_b_gcc13_O2 cc 2)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_shsc_b_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_els_sent_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[ARITH]);;

let S2N_HSSH_KEM_KEPT_REFL = prove
 (`!kx. s2n_hssh_kem_kept kx kx`,
  REWRITE_TAC[s2n_hssh_kem_kept]);;

let S2N_HSSH_ELSJ_SH = prove
 (`!kv pkv pub ciana cnid ccs d (b:num->bool) av rcv kx m kx' m'.
     s2n_els_sent_gcc13_O2 (word 43) (word 1) (word 0) (b 0) av rcv /\
     s2n_els_sent_gcc13_O2 (word 51) (word 1) (word 34) (b 1) av rcv /\
     ~s2n_els_sent_gcc13_O2 (word 41) (word 1) (word 34) (b 2) av rcv
     ==> (s2n_elsj_gcc13_O2 (s2n_shkx_JK_gcc13_O2 kv pkv pub ciana cnid ccs)
            (\j. EL j [word 43; word 51; word 41])
            (\j. EL j [word 1; word 1; word 1])
            (\j. EL j [word 0; word 34; word 34]) b d av rcv 3 kx m kx' m' <=>
          s2n_hssh_jks kv pkv pub ciana cnid ccs (d 1) kx kx' m m' /\
          s2n_hssh_kem_kept kx kx')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[num_CONV `2`; num_CONV `1`]) THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`;
              s2n_elsj_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[EL; HD; TL] THEN
  ASM_REWRITE_TAC[s2n_shkx_JK_gcc13_O2; s2n_shkx_J_gcc13_O2; NOT_SUC;
                  SUC_INJ; ARITH] THEN
  REWRITE_TAC[NOT_SUC; SUC_INJ] THEN
  MESON_TAC[S2N_HSSH_KEM_KEPT_REFL]);;

let S2N_HSSH_SH_EXTS = prove
 (`!d (b:num->bool) (av:byte) rcv.
     s2n_els_sent_gcc13_O2 (word 43) (word 1) (word 0) (b 0) av rcv /\
     s2n_els_sent_gcc13_O2 (word 51) (word 1) (word 34) (b 1) av rcv /\
     ~s2n_els_sent_gcc13_O2 (word 41) (word 1) (word 34) (b 2) av rcv
     ==> s2n_server_extensions_gcc13_O2
           (s2n_els_exts_gcc13_O2 (\j. EL j [word 43; word 51; word 41])
             (\j. EL j [word 1; word 1; word 1])
             (\j. EL j [word 0; word 34; word 34]) b d av rcv 3) =
         SOME [word 43,d 0; word 51,d 1]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[num_CONV `2`; num_CONV `1`]) THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`;
              s2n_els_exts_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[EL; HD; TL] THEN
  ASM_REWRITE_TAC[APPEND; s2n_server_extensions_gcc13_O2; NOT_CONS_NIL]);;

let S2N_HSSH_CC_WORD64 = prove
 (`!(conn:int64) (cc:num) off (x:int64) (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\ off + 8 <= 4280 /\
     read (memory :> bytes64 (word_add conn (word off))) s = x
     ==> word(cc DIV 2 EXP (8 * off)):int64 = x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES64] THEN
  MP_TAC(SPECL [`conn:int64`; `cc:num`; `off:num`; `8`; `s:armstate`]
               S2N_HSSH_CC_SLICE) THEN
  ASM_REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the nid of the group of the negotiated curve: the static descriptors *)
let S2N_HSSH_CURVE_NID = prove
 (`!pc (curve:int64) (ciana:int16) (cnid:int32) (s:armstate).
     MEM curve [word(pc + 1017552); word(pc + 1017584);
                word(pc + 1017616); word(pc + 1017648)] /\
     read (memory :> bytes16 curve) s = ciana /\
     read (memory :> bytes32 (word_add curve (word 4))) s = cnid /\
     read (memory :> bytes16 (word(pc + 1017552))) s = word 29 /\
     read (memory :> bytes32 (word(pc + 1017556))) s = word 948 /\
     read (memory :> bytes16 (word(pc + 1017584))) s = word 25 /\
     read (memory :> bytes32 (word(pc + 1017588))) s = word 716 /\
     read (memory :> bytes16 (word(pc + 1017616))) s = word 24 /\
     read (memory :> bytes32 (word(pc + 1017620))) s = word 715 /\
     read (memory :> bytes16 (word(pc + 1017648))) s = word 23 /\
     read (memory :> bytes32 (word(pc + 1017652))) s = word 415
     ==> tls_group_nid ciana = val cnid /\ ~(tls_group_nid ciana = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `curve:int64` with Failure _ -> false)) THEN
  RULE_ASSUM_TAC(fun th ->
    try HSSH_NORM_RULE(REWRITE_RULE[GSYM WORD_ADD] th) with Failure _ -> th)
  THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rhs(concl th) = `ciana:int16` then SUBST_ALL_TAC(SYM th) else NO_TAC)
        THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rhs(concl th) = `cnid:int32` then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  ASM_REWRITE_TAC[tls_group_nid] THEN
  CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* frames: a list of regions inside another list *)
let S2N_HSSH_ID_SUB = prove
 (`!(L:(int64#num)list).
     (=) subsumed MAYCHANGE (MAP (\r. memory :> bytes r) L)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE; SUBSUMED_REFL] THEN
  MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV);;

let S2N_HSSH_MAYCHANGE_SUB = prove
 (`!(L2:(int64#num)list) (L1:(int64#num)list).
     ALL (\r. EX (contained r) L2) L1
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) L1) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP; MAYCHANGE] THENL
   [MATCH_ACCEPT_TAC S2N_HSSH_ID_SUB; ALL_TAC] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(SPEC `L2:(int64#num)list` MAYCHANGE_REGIONS_IDEMPOT)] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSSH_MAYCHANGE_MAP_APPEND = prove
 (`!(L1:(int64#num)list) (L2:(int64#num)list).
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND L1 L2)) =
     MAYCHANGE (MAP (\r. memory :> bytes r) L1) ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; MAP; MAYCHANGE; SEQ_ID] THEN
  ASM_REWRITE_TAC[SEQ_ASSOC]);;

let S2N_HSSH_EX_APPEND = prove
 (`!(P:A->bool) l1 l2. EX P (APPEND l1 l2) <=> EX P l1 \/ EX P l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; EX] THEN
  ASM_REWRITE_TAC[DISJ_ASSOC] THEN CONV_TAC TAUT);;

(* the slots of the key exchange region at the state after the handler *)
let S2N_HSSH_KX_SLOT = prove
 (`!(conn:int64) (kx:num) off (s:armstate).
     read (memory :> bytes(word_add conn (word 592),440)) s = kx /\
     592 <= off /\ off + 8 <= 592 + 440
     ==> s2n_hssh_slot kx off =
         read (memory :> bytes64 (word_add conn (word off))) s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `kx:num`)) THEN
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

(* D1b-xv (item 4): the ranges of the key exchange region (the 72 bytes of  *)
(* the blobs of the KEM parameters) at the state after the handler and at    *)
(* the entry                                                                 *)
let S2N_HSSH_KX_RANGE = prove
 (`!(conn:int64) (kx:num) off n (s:armstate).
     read (memory :> bytes(word_add conn (word 592),440)) s = kx /\
     592 <= off /\ off + n <= 592 + 440
     ==> s2n_hssh_range kx off n =
         read (memory :> bytes (word_add conn (word off),n)) s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `kx:num`)) THEN
  REWRITE_TAC[s2n_hssh_range; READ_COMPONENT_COMPOSE; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `word_add (word_add conn (word 592)) (word(off - 592)):int64 =
                word_add conn (word off)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MIN (440 - (off - 592)) n = n` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_HSSH_CC_RANGE = prove
 (`!(conn:int64) (cc:num) off n (v:num) (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\
     592 <= off /\ off + n <= 592 + 440 /\
     read (memory :> bytes (word_add conn (word off),n)) s = v
     ==> s2n_hssh_range (s2n_extension_send_bytes_gcc13_O2 cc 592 440) off n =
         v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `cc:num`; `592`; `440`; `s:armstate`]
               S2N_HSSH_CC_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `v:num`)) THEN
  MATCH_MP_TAC S2N_HSSH_KX_RANGE THEN ASM_REWRITE_TAC[]);;

(* agreement outside the footprint, for the reads of the live blocks *)
let S2N_HSSH_AGREE_LIVE_BYTES = prove
 (`!(W:(int64#num)list) (live:H->(int64#num)list) (h:H)
    (regions:(int64#num)list) (x:int64) k (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W /\
          (EX (contained (a,1)) (live h) \/
           ALL (nonoverlapping (a,1)) regions)
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (x,k)) W /\ k < 2 EXP 64 /\
     (EX (contained (x,k)) (live h) \/ ALL (nonoverlapping (x,k)) regions)
     ==> read (memory :> bytes(x,k)) s' = read (memory :> bytes(x,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  (SUBGOAL_THEN
   `read (memory :> bytes8 (word_add x (word i))) s' =
    read (memory :> bytes8 (word_add x (word i))) s` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `word_add (x:int64) (word i)` o
      check (fun th -> is_forall(concl th))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC S2N_HSSH_ALL_NOV_SUB THEN EXISTS_TAC `k:num` THEN
        ASM_REWRITE_TAC[];
        FIRST
         [DISJ1_TAC THEN
          MP_TAC(ISPECL [`(word_add (x:int64) (word i),1)`; `(x:int64,k:num)`;
                         `(live:H->(int64#num)list) (h:H)`]
                        S2N_HSL_EX_CONTAINED_SUB) THEN
          ANTS_TAC THENL
           [CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_ARITH_TAC];
            ALL_TAC] THEN
          DISCH_THEN ACCEPT_TAC;
          DISJ2_TAC THEN MATCH_MP_TAC S2N_HSSH_ALL_NOV_SUB THEN
          EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[S2N_HSSH_BYTE8_MEM]]));;

let S2N_HSSH_AGREE_LIVE64 = prove
 (`!(W:(int64#num)list) (live:H->(int64#num)list) (h:H)
    (regions:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W /\
          (EX (contained (a,1)) (live h) \/
           ALL (nonoverlapping (a,1)) regions)
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (a,8)) W /\
     (EX (contained (a,8)) (live h) \/ ALL (nonoverlapping (a,8)) regions)
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let [a;b;c] = CONJUNCTS th in
    MP_TAC(SPECL [`W:(int64#num)list`; `live:H->(int64#num)list`; `h:H`;
                  `regions:(int64#num)list`; `a:int64`; `8`; `s:armstate`;
                  `s':armstate`] S2N_HSSH_AGREE_LIVE_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ACCEPT_TAC a;
        CONJ_TAC THENL
         [ACCEPT_TAC b;
          CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC c]]];
      ALL_TAC]) THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES64] THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_AGREE_LIVE32 = prove
 (`!(W:(int64#num)list) (live:H->(int64#num)list) (h:H)
    (regions:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W /\
          (EX (contained (a,1)) (live h) \/
           ALL (nonoverlapping (a,1)) regions)
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (a,4)) W /\
     (EX (contained (a,4)) (live h) \/ ALL (nonoverlapping (a,4)) regions)
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let [a;b;c] = CONJUNCTS th in
    MP_TAC(SPECL [`W:(int64#num)list`; `live:H->(int64#num)list`; `h:H`;
                  `regions:(int64#num)list`; `a:int64`; `4`; `s:armstate`;
                  `s':armstate`] S2N_HSSH_AGREE_LIVE_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ACCEPT_TAC a;
        CONJ_TAC THENL
         [ACCEPT_TAC b;
          CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC c]]];
      ALL_TAC]) THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES32] THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_AGREE_LIVE16 = prove
 (`!(W:(int64#num)list) (live:H->(int64#num)list) (h:H)
    (regions:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W /\
          (EX (contained (a,1)) (live h) \/
           ALL (nonoverlapping (a,1)) regions)
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (a,2)) W /\
     (EX (contained (a,2)) (live h) \/ ALL (nonoverlapping (a,2)) regions)
     ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let [a;b;c] = CONJUNCTS th in
    MP_TAC(SPECL [`W:(int64#num)list`; `live:H->(int64#num)list`; `h:H`;
                  `regions:(int64#num)list`; `a:int64`; `2`; `s:armstate`;
                  `s':armstate`] S2N_HSSH_AGREE_LIVE_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ACCEPT_TAC a;
        CONJ_TAC THENL
         [ACCEPT_TAC b;
          CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC c]]];
      ALL_TAC]) THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_HSSH_READ_BYTES16] THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_AGREE_LIVE8 = prove
 (`!(W:(int64#num)list) (live:H->(int64#num)list) (h:H)
    (regions:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     (!a. ALL (nonoverlapping (a,1)) W /\
          (EX (contained (a,1)) (live h) \/
           ALL (nonoverlapping (a,1)) regions)
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (nonoverlapping (a,1)) W /\
     (EX (contained (a,1)) (live h) \/ ALL (nonoverlapping (a,1)) regions)
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  MESON_TAC[]);;

(* the size of the share of the curves of the image *)
let S2N_HSSH_CURVE_CCS = prove
 (`!pc (curve:int64) (ccs:byte) (s:armstate).
     MEM curve [word(pc + 1017552); word(pc + 1017584);
                word(pc + 1017616); word(pc + 1017648)] /\
     read (memory :> bytes8 (word_add curve (word 16))) s = ccs /\
     read (memory :> bytes8 (word(pc + 1017568))) s = word 32 /\
     read (memory :> bytes8 (word(pc + 1017600))) s = word 133 /\
     read (memory :> bytes8 (word(pc + 1017632))) s = word 97 /\
     read (memory :> bytes8 (word(pc + 1017664))) s = word 65
     ==> 1 <= val ccs /\ val ccs <= 133`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `curve:int64` with Failure _ -> false)) THEN
  RULE_ASSUM_TAC(fun th ->
    try HSSH_NORM_RULE(REWRITE_RULE[GSYM WORD_ADD] th) with Failure _ -> th)
  THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rhs(concl th) = `ccs:byte` then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSSH_CONTAINED_HEAD = prove
 (`!(x:int64) k n. k <= n ==> contained (x,k) (x,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC);;

(* the random of the ServerHello is the one of the generator when the     *)
(* connection is TLS 1.3 (no downgrade sentinel)                          *)
let S2N_HSSH_SH_RND = prove
 (`!(rnd:byte list).
     s2n_server_hello_random_gcc13_O2 (word 34) (word 34) rnd = rnd`,
  GEN_TAC THEN REWRITE_TAC[s2n_server_hello_random_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[]);;

let S2N_HSSH_SH_STUFFER = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s':armstate) (bdata:int64)
    (bsize:int32) (hwm:int32) (sidlen:byte) (len:num).
     val sidlen <= 32 /\ len <= 256 /\ 1024 <= val bsize /\
     val hwm <= val bsize /\
     MEM (bdata,val bsize) (live h) /\
     read (memory :> bytes64 (word_add conn (word 1872))) s' = bdata /\
     read (memory :> bytes32 (word_add conn (word 1880))) s' = bsize /\
     read (memory :> bytes32 (word_add conn (word 1896))) s' = word 0 /\
     read (memory :> bytes32 (word_add conn (word 1900))) s' =
       word (58 + val sidlen + len) /\
     read (memory :> bytes32 (word_add conn (word 1904))) s' =
       word (MAX (val hwm) (58 + val sidlen + len))
     ==> s2n_int_stuffer (word_add conn (word 1872)) live h s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word (58 + val(sidlen:byte) + len):int32) =
                58 + val sidlen + len` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word (MAX (val(hwm:int32)) (58 + val(sidlen:byte) + len)):
                int32) = MAX (val hwm) (58 + val sidlen + len)` ASSUME_TAC
                  THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN
  REPEAT CONJ_TAC THEN ASM_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The lift of s2n_server_hello_send: the postcondition (tactics)            *)
(* ------------------------------------------------------------------------- *)


(* the trace is the first ClientHello alone *)
let HSSH_SH_SUBST_TR =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `tr:tls_ev list` with Failure _ -> false));;

(* the postcondition: the facts at the entry state *)
let HSSH_SH_AFTER_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  HSSH_SH_FACTS0_TAC THEN HSSH_SH_FACTS1_TAC THEN HSSH_SH_FACTS2_TAC THEN
  HSSH_SH_FACTS3_TAC THEN HSSH_SH_SUBST_TR THEN
  HSSH_HRR_FACTS4_TAC THEN HSSH_HRR_FACTS5_TAC THEN
  HSSH_SH_FACTS6_TAC THEN
  HSSH_HRR_FACTS7_TAC THEN HSSH_HRR_FACTS8_TAC THEN HSSH_HRR_FACTS9_TAC THEN
  HSSH_SH_BLK_TAC THEN HSSH_SH_CFGF_TAC THEN HSSH_SH_CARVE_TAC THEN
  HSSH_SH_KEM0_TAC;;

(* the postcondition, success branch: the frame as the frame of regions, *)
(* the agreement of the final state with the entry state, the blindness  *)
let hssh_sh_w_tm = hssh_sh_frame_w;;

let hssh_sh_bigW =
 `[word_sub (sp:int64) (word(sk + n)),sk + n; tlsb:int64,36; ka:int64,kl:num;
   bdata:int64,val(bsize:int32);
   word_add (conn:int64) (word 1506),32;
   word_add conn (word 165),1;
   word_add conn (word 1896),13;
   word_add conn (word 80),3;
   word_add conn (word 592),440]`;;

let HSSH_SH_AF_FRAME_TAC =
  SUBGOAL_THEN
   (subst [hssh_sh_w_tm,`w:(int64#num)list`;
           hssh_sh_bl,`bl:(int64#num)list`]
     `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r)
        (APPEND w (s2n_hsee_carves bl (regions:(int64#num)list))))) s s'`)
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_frame_between `s:armstate` `s':armstate` th &&
         has_const_named "s2n_hsee_carves" (concl th) then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[MAP; MAP_APPEND; S2N_HSSH_MAYCHANGE_APPEND; MAYCHANGE;
                SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC];;

(* the agreement of s' with s outside the footprint W and the free space *)
let hssh_sh_cont_tac =
  (* a region of the frame inside an element of W, for the nonoverlapping *)
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  FIRST [EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
         EXISTS_TAC `(bdata:int64,val(bsize:int32))` THEN
         CONJ_TAC THENL
          [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THENL
            [hssh_arith [`val(wc:int32) <= val(hwm:int32)`;
                         `val(hwm:int32) <= val(bsize:int32)`];
             MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
             REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC];
           FIRST_ASSUM ACCEPT_TAC]];;

let hssh_sh_cont_eq_tac =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) || not(has_const_named "ALL" (concl th)) ||
       not(has_const_named "s2n_hsee_carves_live" (concl th)) ||
       not(free_in `cont:int64#num->num` (concl th)) then NO_TAC
    else
      FIRST_ASSUM(fun eq ->
        if concl eq = `(\blk:int64#num. read (memory :> bytes blk) s) =
                        (cont:int64#num->num)` then
          MP_TAC th THEN REWRITE_TAC[GSYM eq] THEN
          CONV_TAC(DEPTH_CONV BETA_CONV) THEN TRY(DISCH_THEN ACCEPT_TAC)
        else NO_TAC));;

let HSSH_SH_AF_AGR_TAC =
  SUBGOAL_THEN
   (subst [hssh_sh_bigW,`W:(int64#num)list`]
    `!a:int64. ALL (nonoverlapping (a,1)) W /\
               (EX (contained (a,1)) ((live:H->(int64#num)list) (h:H)) \/
                ALL (nonoverlapping (a,1)) (regions:(int64#num)list))
               ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`)
   ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(SPECL [`a:int64`; `live:H->(int64#num)list`; `h:H`;
                  hssh_sh_bl; `regions:(int64#num)list`; hssh_sh_w_tm;
                  hssh_sh_bigW; `s:armstate`; `s':armstate`]
                 S2N_HSSH_SH_AGREE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        (* W covers the frame regions *)
        REWRITE_TAC[ALL] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC; hssh_sh_cont_tac];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        (* the blocks are apart from the carved regions *)
        REWRITE_TAC[MEM] THEN GEN_TAC THEN
        DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        hssh_sh_cont_eq_tac;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the stuffer facts at the entry, keeping the folded ones *)
let HSSH_SH_FACTS10B_TAC =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_int_stuffer" th && hssh_has_1872 th &&
       not(is_forall(concl th)) then
      STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                      GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_io_msg" th && not(is_forall(concl th)) then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_io_msg; LENGTH;
        ARITH_RULE `SUC(SUC(SUC(SUC 0))) = 4`] th)
    else NO_TAC) THEN
  HSSH_HRR_FACTS4_TAC;;

(* the theorem's postcondition: the branches *)
let hssh_is_post_if th =
  try is_cond(concl th) && has_const_named "s2n_elsj_gcc13_O2" (concl th)
  with Failure _ -> false;;

let HSSH_SH_AF_POST_TAC =
  FIRST_X_ASSUM(fun th ->
     if hssh_is_post_if th then
       MP_TAC(REWRITE_RULE[ASSUME `~(conn:int64 = word 0)`; COND_CLAUSES] th)
     else NO_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `rnd:byte list` (X_CHOOSE_THEN `d:num->byte list`
       (X_CHOOSE_THEN `m1:num` STRIP_ASSUME_TAC)))
    ASSUME_TAC);;

(* the slots of the connection as read from the bytes cc *)
let HSSH_SH_CC_WORD8 off x =
  SUBGOAL_THEN
   (parse_term ("word(cc DIV 2 EXP (8 * " ^ off ^ ")):byte = " ^ x))
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_CC_WORD8 THEN EXISTS_TAC `conn:int64` THEN
    EXISTS_TAC `s:armstate` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                            else NO_TAC);
      CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC];;

let HSSH_SH_AF_FLAGS_TAC =
  HSSH_SH_CC_WORD8 "s2n_connection__actual_protocol_version" "av:byte" THEN
  HSSH_SH_CC_WORD8 "s2n_connection__server_protocol_version" "sv:byte" THEN
  SUBGOAL_THEN `word(cc DIV 2 EXP (8 *
    s2n_connection__psk_params__chosen_psk)):int64 = word 0` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_CC_WORD64 THEN EXISTS_TAC `conn:int64` THEN
    EXISTS_TAC `s:armstate` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                            else NO_TAC);
      CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC];;

let HSSH_SH_AF_JKS_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `av:byte` with Failure _ -> false)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `sv:byte` with Failure _ -> false)) THEN
  MP_TAC(SPECL [`cc:num`; `rcv:num`] S2N_HSSH_SH_FLAGS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun flags ->
    ASSUME_TAC flags THEN
    FIRST_X_ASSUM(fun th ->
      if has_const_named "s2n_elsj_gcc13_O2" (concl th) &&
         not(is_forall(concl th)) then
        let inst = SPEC_ALL(CONV_RULE(DEPTH_CONV BETA_CONV)
          (SPECL [`kv:num->int64->kex_obj option`;
                  `pkv:num->int64->num option`; `pub:tls_pubf`;
                  `ciana:int16`; `cnid:int32`; `ccs:byte`;
                  `d:num->byte list`;
                  `\j. s2n_shsc_b_gcc13_O2 cc j`; `word 34:byte`;
                  `rcv:num`] S2N_HSSH_ELSJ_SH)) in
        STRIP_ASSUME_TAC(REWRITE_RULE[MP inst flags] th)
      else NO_TAC));;

(* the heap after the handler: the carved blocks are live again *)
let HSSH_SH_AF_HEAP_TAC =
  MP_TAC(SPECL [hssh_sh_bl; `heap_repr:H->armstate->bool`;
                `live:H->(int64#num)list`; `h':H`; `s':armstate`]
               S2N_HSEE_CARVES_REPR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    FIRST_ASSUM(fun th -> if concl th = `~(bdata:int64 = conn)` then
                            MP_TAC th else NO_TAC) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun iff ->
    FIRST_X_ASSUM(fun th ->
      if concl th = lhs(concl iff) then
        STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (EQ_MP iff th))
      else NO_TAC)) THEN
  MP_TAC(SPECL [`live:H->(int64#num)list`; `h:H`; `h':H`; hssh_sh_bl]
               S2N_HSSH_LIVE_SUPER) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC];;

(* the region of AWS-LC after the handler gets a name *)
let HSSH_SH_AF_NAME_TAC =
  ABBREV_TAC `m' = read (memory :> bytes(ka:int64,kl:num)) s'`;;

(* the decoders of the region after the handler: the ties of the library *)
let hssh_sh_dec_tm =
 `(mdr:num->int64->num->byte list->bool) m' = mdr m /\
  (aeadv:num->int64->(num#byte list)option) m' = aeadv m /\
  (blkv:num->int64->num option) m' = blkv m /\
  (cipv:num->int64->C option) m' = cipv m /\
  (kv:num->int64->kex_obj option) (m1:num) = kv m /\
  (pkv:num->int64->num option) (m1:num) = pkv m`;;

let HSSH_SH_AF_DEC_TAC =
  W(fun (asl,_) ->
    let ties = REWRITE_RULE[s2n_lib_ties]
      (hssh_find (fun th -> hsl_is_app "s2n_lib_ties" th) asl) in
    let cs = CONJUNCTS ties in
    let kt = el 2 cs and rt = el 6 cs in
    let a27 = hssh_find_exact asl
      `(kko:num->M) (m':num) = kko (m1:num)` in
    let a28 = hssh_find_exact asl
      `(rko:num->R) (m1:num) = rko (m:num)` in
    let d1 = CONJUNCTS (MP (SPECL [`m':num`; `m1:num`] kt) a27)
    and d2 = CONJUNCTS (MP (SPECL [`m1:num`; `m:num`] rt) a28) in
    let tr i j = TRANS (el i d1) (el j d2) in
    ASSUME_TAC (end_itlist CONJ
      [tr 0 0; tr 1 1; tr 2 2; tr 3 3; el 4 d2; el 5 d2]));;

(* the choice of the connection: the suite and the group are legal *)
let HSSH_SH_AF_CHOICE_TAC =
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_hssh_core_nh" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_core_nh; tls_g_tr; tls_g_fl;
        tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
        tls_g_inp] th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_int_choice" th && not(is_forall(concl th)) then
      let th1 = REWRITE_RULE[APPEND_NIL; tls_ev_msgs] th in
      let nn = EQT_ELIM(REWRITE_CONV[NOT_CONS_NIL] `~([m1:byte list] = [])`)
        in
      MP_TAC(MATCH_MP S2N_HSSH_CHOICE_CH (CONJ th1 nn))
    else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `ch2:tls_client_hello` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(fun th -> if concl th =
      `tls_ms_ch (tls_ev_msgs [EvMsg T m1]) = SOME (ch:tls_client_hello)` then
      ASSUME_TAC(REWRITE_RULE[tls_ev_msgs] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th2 ->
    if concl th2 = `tls_ms_ch [m1:byte list] = SOME (ch2:tls_client_hello)`
    then
      FIRST_ASSUM(fun th1 ->
        if concl th1 = `tls_ms_ch [m1:byte list] = SOME (ch:tls_client_hello)`
        then SUBST_ALL_TAC(REWRITE_RULE[option_INJ] (TRANS (SYM th2) th1))
        else NO_TAC)
    else NO_TAC) THEN
  SUBGOAL_THEN `tls_msg_ch m1 = SOME (ch:tls_client_hello)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_ms_ch [m1:byte list] = SOME (ch:tls_client_hello)`
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[tls_ms_ch; tls_last_dec; tls_orelse];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `tls_msg_ch m1 = SOME (ch:tls_client_hello)` then
      STRIP_ASSUME_TAC(MATCH_MP S2N_HSSH_MSG_CH th) else NO_TAC);;

(* the slots of the key exchange region, before and after the handler *)
let HSSH_SH_KXS_TAC off =
  SUBGOAL_THEN
   (parse_term ("s2n_hssh_slot kx' " ^ off ^ " =
     read (memory :> bytes64 (word_add conn (word " ^ off ^ "))) s'"))
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `kx':num`; parse_term off; `s':armstate`]
                 S2N_HSSH_KX_SLOT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th =
          `read (memory :> bytes (word_add conn (word 592),440)) s' = kx'`
          then ACCEPT_TAC th else NO_TAC);
        CONJ_TAC THENL [ARITH_TAC; ARITH_TAC]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let HSSH_SH_CCS_TAC off v =
  SUBGOAL_THEN
   (parse_term ("s2n_hssh_slot (s2n_extension_send_bytes_gcc13_O2 cc 592 440) "
                ^ off ^ " = " ^ v))
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `cc:num`; parse_term off;
                  parse_term v; `s:armstate`] S2N_HSSH_CC_SLOT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                              else NO_TAC);
        CONJ_TAC THENL [ARITH_TAC; CONJ_TAC THENL [ARITH_TAC;
          FIRST_ASSUM ACCEPT_TAC]]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hssh_is_slot_rule th =
  try let c = concl th in
      is_eq c && fst(dest_const(fst(strip_comb(lhs c)))) = "s2n_hssh_slot" &&
      not(has_const_named "s2n_hssh_slot" (rhs c))
  with Failure _ -> false;;

(* the key pair of the handler: unfold the relation of the callback *)
let HSSH_SH_AF_JKS2_TAC =
  FIRST_ASSUM(fun th -> if concl th =
     `read (memory :> bytes (word_add conn (word 592),440)) s' = kx'` then
       RULE_ASSUM_TAC(fun th2 ->
         if hsl_is_app "s2n_hssh_jks" th2 || hsl_is_app "s2n_hssh_kem_kept" th2
         then REWRITE_RULE[th] th2 else th2)
     else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_jks" th then
    X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC
      (REWRITE_RULE[s2n_hssh_jks; LET_DEF; LET_END_DEF] th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_hssh_kem_kept" th then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hssh_kem_kept] th) else NO_TAC) THEN
  HSSH_SH_KXS_TAC "600" THEN HSSH_SH_KXS_TAC "648" THEN
  HSSH_SH_KXS_TAC "656" THEN HSSH_SH_KXS_TAC "608" THEN
  HSSH_SH_CCS_TAC "600" "curve:int64" THEN
  HSSH_SH_CCS_TAC "648" "ccurve:int64" THEN
  HSSH_SH_CCS_TAC "656" "cpkey:int64" THEN
  W(fun (asl,_) ->
    let rules = filter hssh_is_slot_rule (map snd asl) in
    RULE_ASSUM_TAC(fun th ->
      if has_const_named "s2n_hssh_slot" (concl th) &&
         not(hssh_is_slot_rule th)
      then REWRITE_RULE rules th else th)) THEN
  ABBREV_TAC `pk = read (memory :> bytes64 (word_add conn (word 608))) s'` THEN
  W(fun (asl,_) ->
    let dec = hssh_find_exact asl hssh_sh_dec_tm in
    let [_;_;_;_; d_kv; d_pkv] = CONJUNCTS dec in
    RULE_ASSUM_TAC(fun th ->
      if free_in `pk:int64` (concl th) && free_in `m1:num` (concl th) &&
         (has_const_named "kv" (concl th) || true) &&
         not(is_eq(concl th) && lhs(concl th) = `kv (m1:num) = kv (m:num)`)
      then (try REWRITE_RULE[d_kv; d_pkv] th with Failure _ -> th)
      else th));;

(* the slots of the kex_params that the part without the key exchange reads *)
(* are kept: read at s' = read at s (the condition K of the blindness)       *)
let HSSH_SH_CCR_TAC off =
  let v = "read (memory :> bytes64 (word_add (conn:int64) (word " ^ off ^
          "))) s" in
  SUBGOAL_THEN
   (parse_term ("s2n_hssh_slot (s2n_extension_send_bytes_gcc13_O2 cc 592 440) "
                ^ off ^ " = " ^ v))
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `cc:num`; parse_term off; parse_term v;
                  `s:armstate`] S2N_HSSH_CC_SLOT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                              else NO_TAC);
        CONJ_TAC THENL [ARITH_TAC; CONJ_TAC THENL [ARITH_TAC; REFL_TAC]]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hssh_sh_slot_eq off th =
  try let c = concl th in
      is_eq c && lhs c = parse_term ("s2n_hssh_slot kx' " ^ off) &&
      has_const_named "s2n_hssh_slot" (rhs c)
  with Failure _ -> false;;

let HSSH_SH_KEPT_NEW off =
  HSSH_SH_KXS_TAC off THEN HSSH_SH_CCR_TAC off THEN
  W(fun (asl,_) ->
    let a = hssh_find_exact asl
      (parse_term ("s2n_hssh_slot kx' " ^ off ^
       " = read (memory :> bytes64 (word_add (conn:int64) (word " ^ off ^
       "))) s'")) in
    let b = hssh_find_exact asl
      (parse_term ("s2n_hssh_slot (s2n_extension_send_bytes_gcc13_O2 cc 592 \
440) " ^ off ^ " = read (memory :> bytes64 (word_add (conn:int64) (word " ^
       off ^ "))) s")) in
    let c = hssh_find (hssh_sh_slot_eq off) asl in
    ASSUME_TAC(TRANS (SYM a) (TRANS c b)));;

(* the range of the key exchange region (D1b-xv, item 4) *)
let HSSH_SH_KXR_TAC off n =
  SUBGOAL_THEN
   (parse_term ("s2n_hssh_range kx' " ^ off ^ " " ^ n ^ " =
     read (memory :> bytes (word_add conn (word " ^ off ^ ")," ^ n ^ ")) s'"))
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `kx':num`; parse_term off; parse_term n;
                  `s':armstate`] S2N_HSSH_KX_RANGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th =
          `read (memory :> bytes (word_add conn (word 592),440)) s' = kx'`
          then ACCEPT_TAC th else NO_TAC);
        CONJ_TAC THENL [ARITH_TAC; ARITH_TAC]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let HSSH_SH_CCR_RANGE_TAC off n =
  let v = "read (memory :> bytes (word_add (conn:int64) (word " ^ off ^ ")," ^
          n ^ ")) s" in
  SUBGOAL_THEN
   (parse_term ("s2n_hssh_range (s2n_extension_send_bytes_gcc13_O2 cc 592 \
440) " ^ off ^ " " ^ n ^ " = " ^ v))
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `cc:num`; parse_term off; parse_term n;
                  parse_term v; `s:armstate`] S2N_HSSH_CC_RANGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th = hssh_cc_fact then ACCEPT_TAC th
                              else NO_TAC);
        CONJ_TAC THENL [ARITH_TAC; CONJ_TAC THENL [ARITH_TAC; REFL_TAC]]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hssh_sh_range_eq off n th =
  try let c = concl th in
      is_eq c && lhs c = parse_term ("s2n_hssh_range kx' " ^ off ^ " " ^ n) &&
      has_const_named "s2n_hssh_range" (rhs c)
  with Failure _ -> false;;

let HSSH_SH_KEPT_RANGE off n =
  HSSH_SH_KXR_TAC off n THEN HSSH_SH_CCR_RANGE_TAC off n THEN
  W(fun (asl,_) ->
    let a = hssh_find_exact asl
      (parse_term ("s2n_hssh_range kx' " ^ off ^ " " ^ n ^ " = read (memory \
:> bytes (word_add (conn:int64) (word " ^ off ^ ")," ^ n ^ ")) s'")) in
    let b = hssh_find_exact asl
      (parse_term ("s2n_hssh_range (s2n_extension_send_bytes_gcc13_O2 cc 592 \
440) " ^ off ^ " " ^ n ^ " = read (memory :> bytes (word_add (conn:int64) \
(word " ^ off ^ ")," ^ n ^ ")) s")) in
    let c = hssh_find (hssh_sh_range_eq off n) asl in
    ASSUME_TAC(TRANS (SYM a) (TRANS c b)));;

let HSSH_SH_KEPT_OLD off v =
  W(fun (asl,_) ->
    let a = hssh_find_exact asl
      (parse_term ("read (memory :> bytes64 (word_add (conn:int64) (word " ^
       off ^ "))) s' = " ^ v)) in
    let b = hssh_find_exact asl
      (parse_term ("read (memory :> bytes64 (word_add (conn:int64) (word " ^
       off ^ "))) s = " ^ v)) in
    ASSUME_TAC(TRANS a (SYM b)));;

let HSSH_SH_AF_KEPT_TAC =
  HSSH_SH_KEPT_OLD "600" "curve:int64" THEN
  HSSH_SH_KEPT_OLD "648" "ccurve:int64" THEN
  HSSH_SH_KEPT_OLD "656" "cpkey:int64" THEN
  HSSH_SH_KEPT_NEW "616" THEN HSSH_SH_KEPT_NEW "624" THEN
  HSSH_SH_KEPT_NEW "632" THEN HSSH_SH_KEPT_NEW "640" THEN
  HSSH_SH_KEPT_NEW "664" THEN HSSH_SH_KEPT_NEW "672" THEN
  HSSH_SH_KEPT_NEW "752" THEN HSSH_SH_KEPT_NEW "768" THEN
  HSSH_SH_KEPT_NEW "776" THEN HSSH_SH_KEPT_NEW "856" THEN
  HSSH_SH_KEPT_NEW "760" THEN HSSH_SH_KEPT_NEW "864" THEN
  HSSH_SH_KEPT_RANGE "680" "72" THEN HSSH_SH_KEPT_RANGE "784" "72";;

(* the part of the invariant that the handler does not describe, at s' *)
let HSSH_SH_AF_BLIND_TAC =
  W(fun (asl,_) ->
    let agree = hssh_find (fun th -> is_forall(concl th) &&
      has_const_named "EX" (concl th) && has_const_named "bytes8" (concl th) &&
      free_in `s':armstate` (concl th)) asl in
    let bth = hssh_find (fun th -> hsl_is_app "s2n_hssh_sh_blind" th) asl in
    let dec = hssh_find_exact asl hssh_sh_dec_tm in
    let [d_mdr; d_aead; d_blk; d_cip; d_kv; d_pkv] = CONJUNCTS dec in
    let a_m' = hssh_find_exact asl
      `read (memory :> bytes(ka:int64,kl:num)) s' = m'` in
    let a_m = hssh_find_exact asl
      `read (memory :> bytes(ka:int64,kl:num)) s = m` in
    let dtac d = REWRITE_TAC[a_m'; a_m; d] in
    let f1 = REWRITE_RULE[s2n_hssh_pkv_kv]
      (hssh_find_exact asl `s2n_hssh_pkv_kv kv pkv`) in
    let f2 = hssh_find_exact asl
      `!q:int64. ~(q = word 0) /\ ~(q = pk)
                 ==> (kv:num->int64->kex_obj option) m' q = kv m q /\
                     (pkv:num->int64->num option) m' q = pkv m q` in
    let f5 = hssh_find_exact asl
      `(kv:num->int64->kex_obj option) m pk = NONE` in
    let pkv_tac = REWRITE_TAC[a_m'; a_m] THEN MESON_TAC[f1; f2; f5] in
    MP_TAC(SPEC `s':armstate` (REWRITE_RULE[s2n_hssh_sh_blind] bth)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ACCEPT_TAC agree; dtac d_mdr; dtac d_aead; dtac d_blk; dtac d_cip;
        pkv_tac;
        REWRITE_TAC[s2n_hssh_sh_slots; ALL] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(fun th -> STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
        th))]);;

(* the curve of the connection: the group number and the size of the share *)
let HSSH_SH_AF_CURVE_TAC =
  MP_TAC(SPECL [`pc:num`; `curve:int64`; `ciana:int16`; `cnid:int32`;
                `s:armstate`] S2N_HSSH_CURVE_NID) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`pc:num`; `curve:int64`; `ccs:byte`; `s:armstate`]
               S2N_HSSH_CURVE_CCS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN STRIP_ASSUME_TAC;;

(* the suite and the group of the connection are legal for the hello *)
let HSSH_SH_AF_L0 =
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes8 (word_add (cs:int64) (word (24 +
      1)))) s = (cb1:byte)` then
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th) else NO_TAC);;

let HSSH_SH_AF_L1 =
  SUBGOAL_THEN `s2n_conn_suite conn s = word(256 * val(cb0:byte) +
    val(cb1:byte)):int16` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_conn_suite; s2n_rd_be16; WORD_ADD_0;
                GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let HSSH_SH_AF_L2 =
  SUBGOAL_THEN `tls_suite_legal cfg ch (word(256 * val(cb0:byte) +
    val(cb1:byte)):int16)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_suite_legal cfg ch (s2n_conn_suite conn s)` then
        MP_TAC th else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `s2n_conn_suite conn s = word(256 * val(cb0:byte) +
        val(cb1:byte)):int16` then REWRITE_TAC[th] else NO_TAC);
    ALL_TAC];;

let HSSH_SH_AF_L3 =
  SUBGOAL_THEN `tls_group_legal cfg ch (ciana:int16)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if has_const_named "tls_group_legal" (concl th) &&
         free_in `ch:tls_client_hello` (concl th) &&
         free_in `s:armstate` (concl th) then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[ADD_0] THEN
    FIRST_ASSUM(fun th -> if concl th =
      `read (memory :> bytes64 (word_add (conn:int64) (word 600))) s = curve`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th -> if concl th =
      `read (memory :> bytes16 (curve:int64)) s = ciana`
      then REWRITE_TAC[th] else NO_TAC);
    ALL_TAC];;

let HSSH_SH_AF_L4 =
  SUBGOAL_THEN `LENGTH(sid:byte list) = val(sidlen:byte)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
      check (fun th -> concl th = `read (memory :> bytelist
        (word_add (conn:int64) (word 128),val(sidlen:byte))) s = sid`)) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC];;

let HSSH_SH_AF_L5 =
  SUBGOAL_THEN `tls_ch_sid ch = (sid:byte list)` ASSUME_TAC THENL
   [W(fun (asl,_) ->
      let a_sid = hssh_find (fun th -> hsl_is_app "s2n_int_sid" th &&
                               not(is_forall(concl th))) asl in
      let a_ms = hssh_find_exact asl `tls_ms_ch [m1:byte list] =
        SOME (ch:tls_client_hello)` in
      let a_sidlen = hssh_find_exact asl `read (memory :> bytes8 (word_add
        (conn:int64) (word 160))) s = sidlen` in
      let a_sidb = hssh_find_exact asl `read (memory :> bytelist (word_add
        (conn:int64) (word 128),val(sidlen:byte))) s = sid` in
      MP_TAC a_sid THEN
      REWRITE_TAC[s2n_int_sid; tls_ev_msgs; APPEND_NIL; NOT_CONS_NIL; a_ms;
                  tls_opt_all; a_sidlen] THEN
      DISCH_THEN(fun th ->
        let [l;b] = CONJUNCTS th in
        let b' = REWRITE_RULE[GSYM l] b in
        ACCEPT_TAC (TRANS (SYM b') a_sidb)));
    ALL_TAC];;

let HSSH_SH_AF_L6 =
  SUBGOAL_THEN `LENGTH(sid:byte list) <= 32` ASSUME_TAC THENL
   [hssh_arith [`LENGTH(sid:byte list) = val(sidlen:byte)`;
                `val(sidlen:byte) <= 32`]; ALL_TAC];;

let HSSH_SH_AF_LEGAL_TAC =
  HSSH_SH_AF_L0 THEN HSSH_SH_AF_L1 THEN HSSH_SH_AF_L2 THEN HSSH_SH_AF_L3 THEN
    HSSH_SH_AF_L4 THEN
  HSSH_SH_AF_L5 THEN HSSH_SH_AF_L6;;

(* reads of s' that the handler does not change: the agreement of the foot *)
let hssh_sh_agree_fact asl =
  hssh_find (fun th -> is_forall(concl th) &&
    has_const_named "EX" (concl th) && has_const_named "bytes8" (concl th) &&
    free_in `s':armstate` (concl th)) asl;;

let HSSH_SH_KEEP lemma a_tm ghost_tm novl disj =
  W(fun (asl,_) ->
    let ag = hssh_sh_agree_fact asl in
    SUBGOAL_THEN (mk_eq(subst [`s':armstate`,`s:armstate`] (lhs ghost_tm),
                        rhs ghost_tm)) ASSUME_TAC THENL
     [MP_TAC(SPECL [hssh_sh_bigW; `live:H->(int64#num)list`; `h:H`;
                    `regions:(int64#num)list`; a_tm; `s:armstate`;
                    `s':armstate`] lemma) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ACCEPT_TAC ag; CONJ_TAC THENL [novl; disj]];
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* the relational form: read a s' = read a s *)
let HSSH_SH_KEEPR lemma a_tm novl disj =
  W(fun (asl,_) ->
    let ag = hssh_sh_agree_fact asl in
    MP_TAC(SPECL [hssh_sh_bigW; `live:H->(int64#num)list`; `h:H`;
                  `regions:(int64#num)list`; a_tm; `s:armstate`;
                  `s':armstate`] lemma) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ACCEPT_TAC ag; CONJ_TAC THENL [novl; disj]];
      DISCH_TAC]);;

(* the regions: a field of the connection, the secure parameters, the suite *)
let hssh_sh_disj_conn =
  DISJ1_TAC THEN MATCH_MP_TAC S2N_HSSH_EX_LIVE THEN
  EXISTS_TAC `(conn:int64,4280)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC];;

let hssh_sh_disj_sec =
  DISJ1_TAC THEN MATCH_MP_TAC S2N_HSSH_EX_LIVE THEN
  EXISTS_TAC `(secure:int64,952)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HSSH_CONTAINED_HEAD THEN ARITH_TAC];;

let hssh_sh_disj_cs =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_HSSH_ALL_NOV_CONTAINED THEN
  EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size:num)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_CS_CONTAINED THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
    FIRST_ASSUM ACCEPT_TAC];;

let HSSH_SH_AF_KEEPS_TAC =
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1884)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE8 `word_add (conn:int64) (word 1888)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEP S2N_HSSH_AGREE_LIVE64 `word_add (conn:int64) (word 1872)`
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s = bdata`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEP S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1880)`
    `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s = bsize`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEP S2N_HSSH_AGREE_LIVE64 `word_add (conn:int64) (word 176)`
    `read (memory :> bytes64 (word_add (conn:int64) (word 176))) s = secure`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEP S2N_HSSH_AGREE_LIVE64 `secure:int64`
    `read (memory :> bytes64 (secure:int64)) s = cs`
    HSSH_NOVLIST hssh_sh_disj_sec THEN
  HSSH_SH_KEEP S2N_HSSH_AGREE_LIVE8 `word_add (cs:int64) (word 24)`
    `read (memory :> bytes8 (word_add (cs:int64) (word 24))) s = cb0`
    HSSH_CS_NOVLIST hssh_sh_disj_cs THEN
  HSSH_SH_KEEP S2N_HSSH_AGREE_LIVE8 `word_add (cs:int64) (word 25)`
    `read (memory :> bytes8 (word_add (cs:int64) (word 25))) s = cb1`
    HSSH_CS_NOVLIST hssh_sh_disj_cs;;

(* the fields of the output stuffer out are kept (they are outside the      *)
(* footprint of the handler): s2n_hsl_keepo conn s' = kepto                  *)
let HSSH_SH_AF_KEEPO_TAC =
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE64 `word_add (conn:int64) (word 1752)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1760)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1764)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE8 `word_add (conn:int64) (word 1768)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1776)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1780)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1784)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE8 `word_add (conn:int64) (word 1788)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 2028)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 2032)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 2060)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1660)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE64 `word_add (conn:int64) (word 1712)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1736)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1740)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1696)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1792)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE64 `word_add (conn:int64) (word 1672)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  HSSH_SH_KEEPR S2N_HSSH_AGREE_LIVE32 `word_add (conn:int64) (word 1700)`
    HSSH_NOVLIST hssh_sh_disj_conn THEN
  hssh_keepo_conclude;;

(* the suite at s' *)
let HSSH_SH_AF_SUITE_TAC =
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

(* the extensions of the ServerHello: the data of the two extensions *)
let HSSH_SH_AF_D0_TAC =
  SUBGOAL_THEN `(d 0):byte list = tls_u16 (word 772:int16)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
      is_forall(concl th) && has_const_named "s2n_shsc_d_gcc13_O2" (concl th)))
        THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
    ASM_REWRITE_TAC[s2n_shsc_d_gcc13_O2; s2n_shsc_sv_gcc13_O2;
                    tls_supported_versions_server] THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC BETA_CONV ORELSEC WORD_RED_CONV ORELSEC
                        NUM_RED_CONV)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let hssh_sh_exts_tm =
 `s2n_els_exts_gcc13_O2 (\j. EL j [word 43; word 51; word 41])
    (\j. EL j [word 1; word 1; word 1])
    (\j. EL j [word 0; word 34; word 34])
    (\j. s2n_shsc_b_gcc13_O2 cc j) d (word 34) rcv 3`;;

let hssh_sh_kx_tm =
  `(pub:num->num->byte list) (val(cnid:int32)) k`;;

let HSSH_SH_AF_EXTS_TAC =
  W(fun (asl,_) ->
    let flags = hssh_find (fun th -> try is_conj(concl th) &&
      has_const_named "s2n_els_sent_gcc13_O2" (concl th) with Failure _ ->
        false) asl in
    let d0 = hssh_find_exact asl `(d 0):byte list = tls_u16 (word 772:int16)`
      in
    let d1 = hssh_find (fun th -> try concl th =
      mk_eq(`(d 1):byte list`,
            `tls_key_share_server (ciana:int16,
               (pub:num->num->byte list) (val(cnid:int32)) k)`)
      with Failure _ -> false) asl in
    let inst = CONV_RULE(DEPTH_CONV BETA_CONV)
      (SPECL [`d:num->byte list`; `\j. s2n_shsc_b_gcc13_O2 cc j`;
              `word 34:byte`; `rcv:num`] S2N_HSSH_SH_EXTS) in
    let th = REWRITE_RULE[d0; d1] (MP inst flags) in
    ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP S2N_HSSH_EXTS_SOME th));;

let hssh_sh_c_tm = `word(256 * val(cb0:byte) + val(cb1:byte)):int16`;;

let hssh_sh_shtm =
 `s2n_hssh_sh_sh (rnd:byte list) (sid:byte list)
    (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16)
    ((pub:num->num->byte list) (val(cnid:int32)) k)`;;

(* the bytes written, the cursor and the high water mark, in terms of the *)
(* message of the abstract machine                                          *)
let HSSH_SH_AF_BODY_TAC =
  W(fun (asl,_) ->
    let e1 = hssh_find (fun th -> try
      rand(rator(concl th)) = mk_comb(`s2n_server_extensions_gcc13_O2`,
                                      hssh_sh_exts_tm)
      with Failure _ -> false) asl in
    let e2 = hssh_find_exact asl (mk_eq(hssh_sh_exts_tm,
      `[word 43,tls_u16 (word 772);
        word 51,tls_key_share_server (ciana:int16,
          (pub:num->num->byte list) (val(cnid:int32)) k)]:tls_exts`)) in
    let rnd_eq = SPEC `rnd:byte list` S2N_HSSH_SH_RND in
    let b0 = hssh_find (fun th -> try
      let l = lhs(concl th) in
      has_const_named "bytelist" l && free_in `bdata:int64` l &&
      has_const_named "tls_server_hello" (concl th) &&
      free_in `s':armstate` l with Failure _ -> false) asl in
    let w0 = hssh_find (fun th -> try
      lhs(concl th) = `read (memory :> bytes32 (word_add conn (word 1900))) s'`
      && has_const_named "tls_server_hello" (concl th) with Failure _ -> false)
      asl in
    let h0 = hssh_find (fun th -> try
      lhs(concl th) = `read (memory :> bytes32 (word_add conn (word 1904))) s'`
      && has_const_named "tls_extensions" (concl th) with Failure _ -> false)
      asl in
    let der target th =
      SUBGOAL_THEN target ASSUME_TAC THENL
       [REWRITE_TAC[s2n_hssh_sh_sh] THEN ACCEPT_TAC th; ALL_TAC] in
    der `read (memory :> bytelist (word_add bdata (word (val(wc:int32))),
           LENGTH (tls_server_hello (s2n_hssh_sh_sh rnd sid
             (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16)
             ((pub:num->num->byte list) (val(cnid:int32)) k))))) s' =
         tls_server_hello (s2n_hssh_sh_sh rnd sid
             (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16)
             ((pub:num->num->byte list) (val(cnid:int32)) k))`
      (hssh_norm_th (REWRITE_RULE[e1; rnd_eq] b0)) THEN
    der `read (memory :> bytes32 (word_add conn (word 1900))) s' =
         word (val(wc:int32) + LENGTH (tls_server_hello (s2n_hssh_sh_sh rnd sid
             (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16)
             ((pub:num->num->byte list) (val(cnid:int32)) k))))`
      (hssh_norm_th (REWRITE_RULE[e1; rnd_eq] w0)) THEN
    SUBGOAL_THEN `read (memory :> bytes32 (word_add conn (word 1904))) s' =
      word (MAX (val(hwm:int32)) (val(wc:int32) + 38 + val(sidlen:byte) +
        LENGTH (tls_extensions [word 43,tls_u16 (word 772);
          word 51,tls_key_share_server (ciana:int16,
            (pub:num->num->byte list) (val(cnid:int32)) k)])))` ASSUME_TAC
              THENL
     [ACCEPT_TAC(REWRITE_RULE[e2] h0); ALL_TAC]);;

let hssh_sh_msg_tm =
 `tls_handshake (tls_msg_server_hello,
    tls_server_hello (s2n_hssh_sh_sh (rnd:byte list) (sid:byte list)
      (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16)
      ((pub:num->num->byte list) (val(cnid:int32)) k)))`;;

let hssh_sh_sht_tm =
 `s2n_hssh_sh_sh (rnd:byte list) (sid:byte list)
      (word(256 * val(cb0:byte) + val(cb1:byte)):int16) (ciana:int16)
      ((pub:num->num->byte list) (val(cnid:int32)) k)`;;

let hssh_sh_ss_tm =
 `tls_p_dh P (tls_group_nid (ciana:int16)) k
    (s2n_kex_pub ((kv:num->int64->kex_obj option) m (cpkey:int64)))`;;

let HSSH_SH_AF_PRE_TAC =
  SUBGOAL_THEN `1 <= LENGTH ((pub:num->num->byte list) (val(cnid:int32)) k)`
    ASSUME_TAC THENL
   [hssh_arith [`LENGTH ((pub:num->num->byte list) (val(cnid:int32)) k) =
                 val(ccs:byte)`; `1 <= val(ccs:byte)`]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH ((pub:num->num->byte list) (val(cnid:int32)) k) <= 256`
    ASSUME_TAC THENL
   [hssh_arith [`LENGTH ((pub:num->num->byte list) (val(cnid:int32)) k) =
                 val(ccs:byte)`; `val(ccs:byte) <= 133`]; ALL_TAC] THEN
  W(fun (asl,_) ->
    let pth = hssh_find (fun th -> try lhs(concl th) = `P:tls_prims`
      with Failure _ -> false) asl in
    SUBGOAL_THEN `tls_p_pub P = (pub:tls_pubf)` ASSUME_TAC THENL
     [REWRITE_TAC[pth; s2n_prims_of; tls_p_pub]; ALL_TAC]) THEN
  SUBGOAL_THEN `(pub:tls_pubf) (val(cnid:int32)) k =
                tls_p_pub P (tls_group_nid (ciana:int16)) k` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
      `tls_group_nid (ciana:int16) = val(cnid:int32)` then
        REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th -> if concl th = `tls_p_pub P = (pub:tls_pubf)` then
        REWRITE_TAC[th] else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_srv_next_event [EvMsg T m1]
                  (HandshakeEvent SendServerHello)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
      `tls_srv_next_event [EvMsg T m1] (s2n_hsl_send_ev tls_msg_server_hello
        T)`
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_hsl_send_ev];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (subst [hssh_sh_ss_tm,`SS:byte list`]
     `tls_opt_all (\ks. EX (\(h,cx). h = (ciana:int16) /\
                 SS = tls_p_dh P (tls_group_nid ciana) k
                         (tls_p_pt P (tls_group_nid ciana) cx)) ks)
                  (tls_ch_shares (ch:tls_client_hello))`)
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
       `tls_ch_shares (ch:tls_client_hello) =
        SOME (ks:(int16#(byte list))list)` then REWRITE_TAC[th] else NO_TAC)
          THEN
    MATCH_MP_TAC(SPECL [`P:tls_prims`;
                        `kv:num->int64->kex_obj option`; `m:num`;
                        `cpkey:int64`; `ks:(int16#(byte list))list`; `k:num`;
                        `ciana:int16`] S2N_HSSH_SHARES_DH) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* the facts about the message of the handler *)
let HSSH_SH_AF_MSG_TAC =
  MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; hssh_sh_c_tm;
                `ciana:int16`; hssh_sh_kx_tm] S2N_HSSH_SH_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [hssh_sh_msg_tm; hssh_sh_sht_tm] S2N_HSSH_NOT_HRR_MSG) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC;;

(* the hashes with the message in flight *)
let HSSH_SH_AF_HASHES_TAC =
  W(fun (asl,_) ->
    let hh = hssh_find (fun th -> hsl_is_app "s2n_int_hashes" th &&
      free_in `s':armstate` (concl th)) asl in
    let hh' = REWRITE_RULE[tls_ev_msgs] hh in
    MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                  `mdr:num->int64->num->byte list->bool`; `ka:int64`;
                  `kl:num`; `P:tls_prims`; `conn:int64`; `m1:byte list`;
                  hssh_sh_msg_tm; `s':armstate`] S2N_HSSH_HASHES_SH) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ACCEPT_TAC hh'; CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_TAC]);;

(* the abstract invariant with the ServerHello in flight *)
let HSSH_SH_AF_ABS_TAC =
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`; hssh_sh_ss_tm;
                `m1:byte list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `inp:byte list`; `ch:tls_client_hello`; `rnd:byte list`;
                `sid:byte list`; hssh_sh_c_tm; `ciana:int16`; hssh_sh_kx_tm;
                `k:num`] S2N_HSSH_INV_ABS_SH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC;;

(* the part of the invariant that the handler does not describe, with the *)
(* message in flight                                                       *)
let hssh_sh_is_dec th =
  try is_eq(concl th) && has_const_named "tls_dec_typed" (concl th) &&
      free_in `rnd:byte list` (concl th)
  with Failure _ -> false;;

let HSSH_SH_AF_REST_TAC =
  W(fun (asl,_) ->
    let jrest = hssh_find (fun th -> hsl_is_app "s2n_hssh_rest_nk" th &&
      free_in `s':armstate` (concl th)) asl in
    let abs = hssh_find_exact asl `tls_inv_abs P cfg (TlsGhost ss [EvMsg T m1]
      [] ri ro R rest S inp)` in
    let ro_nil = MATCH_MP S2N_HSSH_RO_NIL_HRR abs in
    let live_mono = hssh_find_exact asl
      `!b:int64#num. MEM b ((live:H->(int64#num)list) (h:H)) ==>
                     MEM b (live (h':H))` in
    let suite = hssh_find_exact asl `s2n_conn_suite conn s' = word(256 *
      val(cb0:byte) + val(cb1:byte)):int16` in
    let dec = hssh_find hssh_sh_is_dec asl in
    let nhrr = hssh_find (fun th -> try
      is_neg(concl th) && has_const_named "tls_sh_is_hrr" (concl th) &&
      free_in `rnd:byte list` (concl th) with Failure _ -> false) asl in
    let nm1 = hssh_find_exact asl `~(m1:byte list = [])` in
    let hm1 = hssh_find_exact asl `HD (m1:byte list) = tls_msg_client_hello` in
    let nmsg = hssh_find (fun th -> try
      is_neg(concl th) && is_eq(rand(concl th)) &&
      rand(rand(concl th)) = `[]:byte list` &&
      has_const_named "tls_handshake" (concl th) with Failure _ -> false) asl
        in
    MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                  `pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                  `blkv:num->int64->num option`;
                  `aeadv:num->int64->(num#byte list)option`;
                  `cipv:num->int64->C option`; `P:tls_prims`; `cfg:tls_cfg`;
                  `conn:int64`; `recvf:int64`; `sendf:int64`; `rctx:int64`;
                  `sctx:int64`; `io:int64`; `iol:num`;
                  `inpf:num->byte list`; `outpf:num->byte list`;
                  `live:H->(int64#num)list`; `h:H`; `h':H`; `ss:byte list`;
                  hssh_sh_ss_tm; `m1:byte list`; `ri:tls_rec list`;
                  `ro:tls_rec list`; `R:byte list`; `rest:byte list`;
                  `S:byte list`; `inp:byte list`; hssh_sh_msg_tm;
                  hssh_sh_sht_tm; `s':armstate`] S2N_HSSH_REST_NK_SH) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ACCEPT_TAC jrest; ACCEPT_TAC live_mono; ACCEPT_TAC ro_nil;
        ACCEPT_TAC nm1; ACCEPT_TAC hm1; ACCEPT_TAC nmsg;
        REWRITE_TAC[tls_handshake; HD; S2N_HSSH_SH_NE_CH];
        REWRITE_TAC[tls_handshake; HD; S2N_HSSH_SH_NE_CERT];
        ACCEPT_TAC dec;
        ACCEPT_TAC nhrr;
        REWRITE_TAC[s2n_hssh_sh_sh; tls_sh_suite] THEN
        ACCEPT_TAC(SYM suite)];
      DISCH_TAC]);;

(* a ServerHello is in flight: the protocol version established (the byte   *)
(* the handler sets, D1b-xii) is claimed only with a ServerHello among the   *)
(* messages                                                                  *)
let HSSH_SH_AF_APV_TAC =
  W(fun (asl,_) ->
    let dec = hssh_find hssh_sh_is_dec asl in
    let nhrr = hssh_find (fun th -> try
      is_neg(concl th) && has_const_named "tls_sh_is_hrr" (concl th) &&
      free_in `rnd:byte list` (concl th) with Failure _ -> false) asl in
    ASSUME_TAC(MATCH_MP (SPEC `m1:byte list` S2N_HSSH_SENT_SH_NEW)
                        (CONJ dec nhrr)));;

(* the key exchange of the connection at s': the pair and the peer's key *)
let hssh_sh_ms_tm = subst [hssh_sh_msg_tm,`msg0:byte list`]
  `[m1:byte list; msg0]`;;

let hssh_sh_ms_eq_tm = subst [hssh_sh_msg_tm,`msg0:byte list`]
  `tls_ms_ch [m1:byte list; msg0] = SOME (ch:tls_client_hello)`;;

let hssh_sh_nhd = prove(subst [hssh_sh_msg_tm,`msg0:byte list`]
  `~(HD (msg0:byte list) = tls_msg_client_hello)`,
  REWRITE_TAC[tls_handshake; HD; S2N_HSSH_SH_NE_CH]);;

let hssh_sh_ks_dec_tm = subst [hssh_sh_sht_tm,`sh0:tls_server_hello`]
  `tls_sh_ext_decode tls_get_key_share_server sh0 tls_ext_key_share =
   SOME (ciana:int16, tls_p_pub P (tls_group_nid ciana) k)`;;

let hssh_sh_is_ex th =
  try is_comb(concl th) && has_const_named "EX" (concl th) &&
      has_const_named "Evp_pkey_public" (concl th) &&
      free_in `ks:(int16#(byte list))list` (concl th)
  with Failure _ -> false;;

let HSSH_SH_AF_KEXF_TAC =
  SUBGOAL_THEN `(kv:num->int64->kex_obj option) m' pk =
     SOME (Kex_pkey (Evp_pkey_pair (tls_group_nid (ciana:int16)) k))`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
      `tls_group_nid (ciana:int16) = val(cnid:int32)` then REWRITE_TAC[th]
      else NO_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(cpkey:int64 = pk)` ASSUME_TAC THENL
   [W(fun (asl,_) ->
      let ex = hssh_find hssh_sh_is_ex asl in
      let nn = MP (SPECL [`P:tls_prims`; `kv:num->int64->kex_obj option`;
                          `m:num`; `cpkey:int64`;
                          `ks:(int16#(byte list))list`; `ciana:int16`]
                         S2N_HSSH_SHARES_NN) ex in
      let none = hssh_find_exact asl
        `(kv:num->int64->kex_obj option) m pk = NONE` in
      MP_TAC nn THEN MP_TAC none THEN MESON_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(kv:num->int64->kex_obj option) m' cpkey = kv m cpkey`
    ASSUME_TAC THENL
   [W(fun (asl,_) ->
      let j4 = hssh_find_exact asl
        `!q:int64. ~(q = word 0) /\ ~(q = pk)
                   ==> (kv:num->int64->kex_obj option) m' q = kv m q /\
                       (pkv:num->int64->num option) m' q = pkv m q` in
      let c0 = hssh_find_exact asl `~(cpkey:int64 = word 0)` in
      let c1 = hssh_find_exact asl `~(cpkey:int64 = pk)` in
      ACCEPT_TAC(CONJUNCT1(MP (SPEC `cpkey:int64` j4) (CONJ c0 c1))));
    ALL_TAC] THEN
  SUBGOAL_THEN hssh_sh_ms_eq_tm ASSUME_TAC THENL
   [W(fun (asl,_) ->
      let nmsg = hssh_find (fun th -> try
        is_neg(concl th) && is_eq(rand(concl th)) &&
        rand(rand(concl th)) = `[]:byte list` &&
        has_const_named "tls_handshake" (concl th) with Failure _ -> false)
        asl in
      let a_ms = hssh_find_exact asl `tls_ms_ch [m1:byte list] =
        SOME (ch:tls_client_hello)` in
      let th = REWRITE_RULE[APPEND]
        (MP (SPECL [`[m1:byte list]`; hssh_sh_msg_tm] S2N_HSSH_MS_CH_HRR)
            (CONJ nmsg hssh_sh_nhd)) in
      ACCEPT_TAC(TRANS th a_ms));
    ALL_TAC] THEN
  SUBGOAL_THEN hssh_sh_ks_dec_tm ASSUME_TAC THENL
   [W(fun (asl,_) ->
      let kxeq = hssh_find_exact asl `(pub:tls_pubf) (val(cnid:int32)) k =
        tls_p_pub P (tls_group_nid (ciana:int16)) k` in
      let b1 = hssh_find_exact asl `1 <= LENGTH ((pub:num->num->byte list)
        (val(cnid:int32)) k)` in
      let b2 = hssh_find_exact asl `LENGTH ((pub:num->num->byte list)
        (val(cnid:int32)) k) <= 256` in
      let th = MP (SPECL [`rnd:byte list`; `sid:byte list`; hssh_sh_c_tm;
                          `ciana:int16`; hssh_sh_kx_tm] S2N_HSSH_SH_KS_DEC)
                  (CONJ b1 b2) in
      REWRITE_TAC[GSYM kxeq] THEN ACCEPT_TAC th);
    ALL_TAC] THEN
  W(fun (asl,_) ->
    let ex = hssh_find hssh_sh_is_ex asl in
    let k2 = hssh_find_exact asl
      `(kv:num->int64->kex_obj option) m' cpkey = kv m cpkey` in
    ASSUME_TAC(REWRITE_RULE[GSYM k2] ex));;

let HSSH_SH_AF_KEX_TAC =
  MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (SPECL [`P:tls_prims`; `ka:int64`; `kl:num`;
            `kv:num->int64->kex_obj option`; `conn:int64`; hssh_sh_ms_tm;
            hssh_sh_msg_tm; hssh_sh_sht_tm; `ciana:int16`; `k:num`;
            `ch:tls_client_hello`; `ks:(int16#(byte list))list`; `pk:int64`;
            `cpkey:int64`; `m':num`; `s':armstate`] S2N_HSSH_KEX_SH)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  W(fun (asl,_) ->
    let k2 = hssh_find_exact asl
      `(kv:num->int64->kex_obj option) m' cpkey = kv m cpkey` in
    DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE[k2] th)));;

(* lengths: the cursor and the high water mark after the handler *)
let hssh_sh_tm_len_tm = subst [hssh_sh_sht_tm,`sh0:tls_server_hello`]
  `LENGTH (tls_server_hello sh0)`;;

let hssh_sh_exts2_tm =
 `tls_extensions [word 43,tls_u16 (word 772);
    word 51,tls_key_share_server (ciana:int16,
      (pub:num->num->byte list) (val(cnid:int32)) k)]`;;

let hssh_sh_wc1_tm = subst [hssh_sh_tm_len_tm,`ll:num`]
  `val(wc:int32) + ll = 58 + val(sidlen:byte) + val(ccs:byte)`;;

let hssh_sh_hw1_tm = subst [hssh_sh_exts2_tm,`xx:byte list`]
  `val(wc:int32) + 38 + val(sidlen:byte) + LENGTH (xx:byte list) =
   58 + val(sidlen:byte) + val(ccs:byte)`;;

let HSSH_SH_AF_LEN_TAC =
  SUBGOAL_THEN (mk_eq(hssh_sh_tm_len_tm,
    `54 + LENGTH (sid:byte list) + LENGTH ((pub:num->num->byte list)
       (val(cnid:int32)) k)`)) ASSUME_TAC THENL
   [MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; hssh_sh_c_tm;
                  `ciana:int16`; hssh_sh_kx_tm] S2N_HSSH_SH_SH_LEN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `wc:int32 = word 4` then
       (SUBST1_TAC th THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN hssh_sh_wc1_tm ASSUME_TAC THENL
   [W(fun (asl,_) ->
      let l1 = hssh_find (fun th -> try
        is_eq(concl th) && lhs(concl th) = hssh_sh_tm_len_tm with Failure _ ->
          false) asl in
      MP_TAC l1 THEN
      hssh_arith [`val(wc:int32) = 4`;
                  `LENGTH (sid:byte list) = val(sidlen:byte)`;
                  `LENGTH ((pub:num->num->byte list) (val(cnid:int32)) k) =
                   val(ccs:byte)`]);
    ALL_TAC] THEN
  SUBGOAL_THEN hssh_sh_hw1_tm ASSUME_TAC THENL
   [MP_TAC(SPECL [`ciana:int16`; hssh_sh_kx_tm] S2N_HSSH_SH_EXTS_LEN) THEN
    hssh_arith [`val(wc:int32) = 4`;
                `LENGTH ((pub:num->num->byte list) (val(cnid:int32)) k) =
                 val(ccs:byte)`];
    ALL_TAC];;

let hssh_sh_apw_tm = subst [hssh_sh_frame_w,`w:(int64#num)list`;
                            hssh_sh_bl,`bl:(int64#num)list`]
  `APPEND w (s2n_hsee_carves bl (regions:(int64#num)list))`;;

let HSSH_SH_AF_CUR_TAC =
  W(fun (asl,_) ->
    let w0 = hssh_find (fun th -> try
      lhs(concl th) = `read (memory :> bytes32 (word_add conn (word 1900))) s'`
      && has_const_named "tls_server_hello" (concl th) with Failure _ -> false)
      asl in
    let h0 = hssh_find (fun th -> try
      lhs(concl th) = `read (memory :> bytes32 (word_add conn (word 1904))) s'`
      && has_const_named "tls_extensions" (concl th) with Failure _ -> false)
      asl in
    let wc1 = hssh_find_exact asl hssh_sh_wc1_tm in
    let hw1 = hssh_find_exact asl hssh_sh_hw1_tm in
    let a22 = hssh_find_exact asl `read (memory :> bytes32 (word_add
      (conn:int64) (word 1896))) s' = rc` in
    let a10 = hssh_find_exact asl `rc:int32 = word 0` in
    ASSUME_TAC(REWRITE_RULE[wc1] w0) THEN
    ASSUME_TAC(REWRITE_RULE[hw1] h0) THEN
    ASSUME_TAC(REWRITE_RULE[a10] a22));;

(* the four bytes of the header are those of the entry state: the frame *)
let HSSH_SH_AF_HDR_TAC =
  SUBGOAL_THEN
   (subst [hssh_sh_apw_tm,`LL:(int64#num)list`]
     `!a:int64. ALL (nonoverlapping (a,1)) LL
                ==> read (memory :> bytes8 a) s' =
                    read (memory :> bytes8 a) s`) ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [hssh_sh_apw_tm; `a:int64`; `s:armstate`; `s':armstate`]
                 (CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th ->
          if is_frame_between `s:armstate` `s':armstate` th &&
             has_const_named "APPEND" (concl th) &&
             has_const_named "s2n_hsee_carves" (concl th) &&
             has_const_named "MAP" (concl th) then ACCEPT_TAC th
          else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [hssh_sh_apw_tm,`LL:(int64#num)list`]
     `ALL (nonoverlapping (bdata:int64,4)) LL`) ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
       [HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0;
        REWRITE_TAC[ASSUME `val(wc:int32) = 4`] THEN
        MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        DISCH_TAC THEN NONOVERLAPPING_TAC;
        HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0; HSSH_ATOM0];
      MATCH_MP_TAC S2N_HSSH_ALL_NOV_CONTAINED THEN
      EXISTS_TAC `(bdata:int64,val(bsize:int32))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_HSSH_CONTAINED_HEAD THEN
        hssh_arith [`1024 <= val(bsize:int32)`];
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  W(fun (asl,_) ->
    let keep = hssh_find (fun th -> try
      is_forall(concl th) && has_const_named "ALL" (concl th) &&
      has_const_named "bytes8" (concl th) && free_in `s':armstate` (concl th)
      && has_const_named "APPEND" (concl th) with Failure _ -> false) asl in
    let nov = hssh_find (fun th -> try
      is_comb(concl th) && has_const_named "ALL" (concl th) &&
      has_const_named "APPEND" (concl th) &&
      free_in `bdata:int64` (concl th) &&
      not(is_forall(concl th)) &&
      not(has_const_named "bytes8" (concl th)) with Failure _ -> false) asl in
    let a129 = hssh_find_exact asl `read (memory :> bytelist (bdata:int64,4)) s
      = [tls_msg_server_hello; word 0; word 0; word 0]` in
    SUBGOAL_THEN `read (memory :> bytelist (bdata:int64,4)) s' =
      [tls_msg_server_hello; word 0; word 0; word 0]` ASSUME_TAC THENL
     [MP_TAC(SPECL [hssh_sh_apw_tm; `bdata:int64`; `4`; `s:armstate`;
                    `s':armstate`] S2N_HSSH_AGREE_BYTES) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ACCEPT_TAC keep; CONJ_TAC THENL
          [ACCEPT_TAC nov; ARITH_TAC]];
        ALL_TAC] THEN
      DISCH_THEN(fun ag ->
        REWRITE_TAC[READ_BYTELIST_EQ_BYTES; ag] THEN
        ACCEPT_TAC (REWRITE_RULE[READ_BYTELIST_EQ_BYTES] a129));
      ALL_TAC]);;

(* the stuffer handshake.io after the handler *)
let HSSH_SH_AF_STF_TAC =
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h':H`;
                `s':armstate`; `bdata:int64`; `bsize:int32`; `hwm:int32`;
                `sidlen:byte`; `val(ccs:byte)`] S2N_HSSH_SH_STUFFER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           hssh_arith [`val(ccs:byte) <= 133`]];
    ALL_TAC] THEN
  DISCH_TAC;;

(* the message in the stuffer *)
let HSSH_SH_AF_IO_TAC =
  W(fun (asl,_) ->
    let f_hdr = hssh_find_exact asl `read (memory :> bytelist (bdata:int64,4))
      s' = [tls_msg_server_hello; word 0; word 0; word 0]` in
    let f_body = hssh_find (fun th -> try
      lhs(concl th) = subst [hssh_sh_tm_len_tm,`ll:num`]
        `read (memory :> bytelist (word_add (bdata:int64)
           (word (val(wc:int32))), ll)) s'` with Failure _ -> false) asl in
    let a8 = hssh_find_exact asl `val(wc:int32) = 4` in
    let f_rc = hssh_find_exact asl `read (memory :> bytes32 (word_add
      (conn:int64) (word 1896))) s' = word 0` in
    let f_wc = hssh_find_exact asl `read (memory :> bytes32 (word_add
      (conn:int64) (word 1900))) s' = word (58 + val(sidlen:byte) +
      val(ccs:byte))` in
    let f_data = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 1872))) s' = bdata` in
    let l1 = hssh_find (fun th -> try
      is_eq(concl th) && lhs(concl th) = hssh_sh_tm_len_tm with Failure _ ->
        false) asl in
    let body = subst [hssh_sh_sht_tm,`sh0:tls_server_hello`]
      `tls_server_hello sh0` in
    SUBGOAL_THEN (subst [body,`bd0:byte list`]
      `s2n_srv_io_hmsg conn tls_msg_server_hello bd0 s'`) ASSUME_TAC THENL
     [REWRITE_TAC[s2n_srv_io_hmsg; s2n_srv_io_msg] THEN
      REPEAT CONJ_TAC THENL
       [ACCEPT_TAC f_rc;
        REWRITE_TAC[f_wc; LENGTH_APPEND; hssh_len4] THEN AP_TERM_TAC THEN
        MP_TAC l1 THEN
        hssh_arith [`LENGTH (sid:byte list) = val(sidlen:byte)`;
                    `LENGTH ((pub:num->num->byte list) (val(cnid:int32)) k) =
                     val(ccs:byte)`];
        REWRITE_TAC[f_data; LENGTH_APPEND; hssh_len4] THEN
        MP_TAC(ISPECL [`bdata:int64`;
                       `[tls_msg_server_hello; word 0; word 0; word 0]`;
                       body; `s':armstate`] S2N_HSSH_BYTELIST_APPEND) THEN
        REWRITE_TAC[hssh_len4] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL
         [ACCEPT_TAC f_hdr; ACCEPT_TAC (REWRITE_RULE[a8] f_body)]];
      ALL_TAC]);;

(* the success branch: the witnesses and the invariant *)
let HSSH_SH_AF_FINAL_TAC =
  CONJ_TAC THENL [FIRST_ASSUM(fun th -> if concl th = `read PC s' = ra` then
                    ACCEPT_TAC th else NO_TAC); ALL_TAC] THEN
  EXISTS_TAC `h':H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ2_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read X0 s' = word 0` then
                  ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `s2n_hsl_keepo (conn:int64) s' = kepto`
                  then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  EXISTS_TAC hssh_sh_ss_tm THEN
  EXISTS_TAC (subst [hssh_sh_sht_tm,`sh0:tls_server_hello`]
                `tls_server_hello sh0`) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_HSL_INV_SPLIT; S2N_HSSH_REST_SPLIT; S2N_HSSH_REST_NH_KEX;
              tls_g_tr; tls_g_fl; tls_g_ss; APPEND; tls_ev_msgs] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         DISCH_THEN(K ALL_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
         (* F5 (D1b-xv): the trace [m1; ServerHello] has no HelloRetry-     *)
         (* Request with a cookie: the ServerHello is not a HelloRetry-     *)
         (* Request (its event is SendServerHello)                          *)
         (fun (asl,w) ->
            if has_const_named "tls_hrr_nocookie" w then
              (MATCH_MP_TAC S2N_NC_PAIR THEN
               MATCH_MP_TAC S2N_NC_NONHRR_OF_EV THEN
               EXISTS_TAC `SendServerHello` THEN CONJ_TAC THENL
                [FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
                 REWRITE_TAC[distinctness "tls_server_event"]]) (asl,w)
            else NO_TAC (asl,w));
         (* F4 (D1b-vi): the event of the message in flight is the event of *)
         (* the sender                                                      *)
         REWRITE_TAC[tls_ev_event; tls_opt_map; s2n_hsl_send_ev] THEN
         ASM_REWRITE_TAC[tls_opt_map]];;

(* the frame of the contract from the frame of the theorem *)
let hssh_sh_L1 = hssh_sh_apw_tm;;

let hssh_sh_L2 =
 `APPEND [word_sub (sp:int64) (word (sk + n)),sk + n; tlsb:int64,36;
          ka:int64,kl:num; eloc:int64,4] (regions:(int64#num)list)`;;

let hssh_sh_mcmap l =
  subst [l,`LL:(int64#num)list`]
   `MAYCHANGE (MAP (\r. memory :> bytes r) LL)`;;

let hssh_sh_fr l = subst [hssh_sh_mcmap l,`CC:armstate->armstate->bool`]
  `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, CC)
     (s:armstate) (s':armstate)`;;

let hssh_sh_frsub l1 l2 =
  subst [hssh_sh_mcmap l1,`C1:armstate->armstate->bool`;
         hssh_sh_mcmap l2,`C2:armstate->armstate->bool`]
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     (C1:armstate->armstate->bool)) subsumed
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     (C2:armstate->armstate->bool))`;;

let hssh_sh_all_tm = subst [hssh_sh_L2,`L2:(int64#num)list`;
                            hssh_sh_L1,`L1:(int64#num)list`]
  `ALL (\r:int64#num. EX (contained r) L2) L1`;;

let rec hssh_sh_disj_tac : tactic = fun g ->
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_ACCEPT_TAC CONTAINED_REFL;
         (DISJ1_TAC THEN hssh_sh_disj_tac);
         (DISJ2_TAC THEN hssh_sh_disj_tac)] g;;

(* a region inside a block of the allocator's regions is inside them *)
let hssh_sh_ex_sub small big =
  SUBGOAL_THEN (subst [small,`SM:int64#num`]
                  `EX (contained SM) (regions:(int64#num)list)`) ASSUME_TAC
                    THENL
   [MP_TAC(ISPECL [small; big; `regions:(int64#num)list`]
             S2N_HSL_EX_CONTAINED_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let HSSH_SH_FR_A =
  hssh_sh_ex_sub `(word_add (conn:int64) (word 1506),32)` `(conn:int64,4280)`
    THEN
  hssh_sh_ex_sub `(word_add (conn:int64) (word 165),1)` `(conn:int64,4280)`
    THEN
  hssh_sh_ex_sub `(word_add (conn:int64) (word 1896),13)` `(conn:int64,4280)`
    THEN
  hssh_sh_ex_sub `(word_add (conn:int64) (word 80),3)` `(conn:int64,4280)` THEN
  hssh_sh_ex_sub `(word_add (conn:int64) (word 592),440)` `(conn:int64,4280)`
    THEN
  SUBGOAL_THEN `EX (contained (word_add (bdata:int64) (word(val(wc:int32))),
                               val(bsize:int32) - val(wc:int32)))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(word_add (bdata:int64) (word(val(wc:int32))),
                      val(bsize:int32) - val(wc:int32))`;
                   `(bdata:int64,val(bsize:int32))`;
                   `regions:(int64#num)list`] S2N_HSL_EX_CONTAINED_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
        MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32]
          THEN
        hssh_arith [`val(wc:int32) <= val(hwm:int32)`;
                    `val(hwm:int32) <= val(bsize:int32)`]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let HSSH_SH_FR_B =
  SUBGOAL_THEN hssh_sh_all_tm ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[ALL; S2N_HSSH_EX_APPEND; EX] THEN
      REPEAT CONJ_TAC THEN hssh_sh_disj_tac;
      MATCH_MP_TAC ALL_IMP THEN
      EXISTS_TAC `\r:int64#num. EX (contained r) (regions:(int64#num)list)`
        THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
       [REWRITE_TAC[S2N_HSSH_EX_APPEND] THEN MESON_TAC[];
        MP_TAC(SPECL [hssh_sh_bl; `regions:(int64#num)list`]
                 S2N_HSEE_CARVES_ALL_EX) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC];;

let HSSH_SH_FR_C =
  SUBGOAL_THEN (hssh_sh_frsub hssh_sh_L1 hssh_sh_L2) ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
    MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
    MATCH_MP_TAC S2N_HSSH_MAYCHANGE_SUB THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let HSSH_SH_FR_D =
  W(fun (asl,_) ->
    let fr = hssh_find_exact asl (hssh_sh_fr hssh_sh_L1) in
    let sb = hssh_find_exact asl (hssh_sh_frsub hssh_sh_L1 hssh_sh_L2) in
    MP_TAC(MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ fr sb)) THEN
    REWRITE_TAC[S2N_HSSH_MAYCHANGE_MAP_APPEND; MAP; MAYCHANGE; SEQ_ID;
                GSYM SEQ_ASSOC]);;

let HSSH_SH_AF_FRAME2_TAC =
  HSSH_SH_FR_A THEN HSSH_SH_FR_B THEN HSSH_SH_FR_C THEN HSSH_SH_FR_D;;

(* the failure branch: the heap and the frame only *)
let HSSH_SH_AF_FAIL_Q_TAC =
  CONJ_TAC THENL [FIRST_ASSUM(fun th -> if concl th = `read PC s' = ra` then
                    ACCEPT_TAC th else NO_TAC); ALL_TAC] THEN
  EXISTS_TAC `h':H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ1_TAC THEN
  FIRST_ASSUM(fun th -> if concl th = `read X0 s' = word 4294967295` then
                ACCEPT_TAC th else NO_TAC);;

(* the stuffer handshake.io after the handler keeps its blob and its flags: *)
(* s2n_int_hio at the new heap *)
let HSSH_SH_AF_HIO_TAC =
  W(fun (asl,_) ->
    let e2 = hssh_find_exact asl (mk_eq(hssh_sh_exts_tm,
      `[word 43,tls_u16 (word 772);
        word 51,tls_key_share_server (ciana:int16,
          (pub:num->num->byte list) (val(cnid:int32)) k)]:tls_exts`)) in
    let flg = hssh_find (fun th -> try lhs(concl th) =
      `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s'`
      with Failure _ -> false) asl in
    let flg' = REWRITE_RULE[e2; NOT_CONS_NIL; COND_CLAUSES] flg in
    let fl0 = hssh_find_exact asl `read (memory :> bytes8 (word_add
      (conn:int64) (word 1908))) s = fl` in
    let mono = hssh_find_exact asl
      `!b:int64#num. MEM b ((live:H->(int64#num)list) (h:H)) ==>
                     MEM b (live (h':H))` in
    let da1 = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 1872))) s' = bdata` in
    let da0 = hssh_find_exact asl `read (memory :> bytes64 (word_add
      (conn:int64) (word 1872))) s = bdata` in
    let sz1 = hssh_find_exact asl `read (memory :> bytes32 (word_add
      (conn:int64) (word 1880))) s' = bsize` in
    let sz0 = hssh_find_exact asl `read (memory :> bytes32 (word_add
      (conn:int64) (word 1880))) s = bsize` in
    SUBGOAL_THEN `s2n_int_hio (conn:int64) (live:H->(int64#num)list) (h':H)
      (tls_ev_msgs [EvMsg T m1]) s'`
      (fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[tls_ev_msgs] th))
     THENL
     [MP_TAC(ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`; `h':H`;
                     `tls_ev_msgs [EvMsg T m1]`; `s:armstate`; `s':armstate`]
                    S2N_HSSH_INT_HIO_MONO) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               REWRITE_TAC[da1; da0] THEN NO_TAC;
               REWRITE_TAC[sz1; sz0] THEN NO_TAC;
               REWRITE_TAC[fl0; flg'] THEN
               MP_TAC(SPEC `fl:byte` S2N_HSSH_BIT_AND251) THEN MESON_TAC[]];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC]);;

(* the postcondition of the lift: the two branches of the theorem *)
let HSSH_SH_AF_SUCC_TAC =
  HSSH_SH_AF_FRAME_TAC THEN HSSH_SH_FACTS10B_TAC THEN HSSH_SH_AF_AGR_TAC THEN
  HSSH_SH_AF_FLAGS_TAC THEN HSSH_SH_AF_JKS_TAC THEN
  HSSH_SH_AF_HEAP_TAC THEN HSSH_SH_AF_NAME_TAC THEN HSSH_SH_AF_DEC_TAC THEN
  HSSH_SH_AF_CHOICE_TAC THEN HSSH_SH_AF_JKS2_TAC THEN
  HSSH_SH_AF_KEPT_TAC THEN HSSH_SH_AF_BLIND_TAC THEN
  HSSH_SH_AF_CURVE_TAC THEN HSSH_SH_AF_LEGAL_TAC THEN
  HSSH_SH_AF_KEEPS_TAC THEN HSSH_SH_AF_KEEPO_TAC THEN
  HSSH_SH_AF_SUITE_TAC THEN
  HSSH_SH_AF_D0_TAC THEN HSSH_SH_AF_EXTS_TAC THEN HSSH_SH_AF_BODY_TAC THEN
  HSSH_SH_AF_PRE_TAC THEN HSSH_SH_AF_MSG_TAC THEN HSSH_SH_AF_HASHES_TAC THEN
  HSSH_SH_AF_ABS_TAC THEN HSSH_SH_AF_REST_TAC THEN HSSH_SH_AF_APV_TAC THEN
  HSSH_SH_AF_KEXF_TAC THEN
  HSSH_SH_AF_KEX_TAC THEN HSSH_SH_AF_LEN_TAC THEN HSSH_SH_AF_CUR_TAC THEN
  HSSH_SH_AF_HDR_TAC THEN HSSH_SH_AF_STF_TAC THEN HSSH_SH_AF_IO_TAC THEN
  HSSH_SH_AF_HIO_TAC THEN
  CONJ_TAC THENL [HSSH_SH_AF_FINAL_TAC; HSSH_SH_AF_FRAME2_TAC];;

let HSSH_SH_AF_FAIL_TAC =
  HSSH_SH_FACTS10B_TAC THEN HSSH_SH_AF_FRAME_TAC THEN HSSH_SH_AF_HEAP_TAC THEN
  CONJ_TAC THENL [HSSH_SH_AF_FAIL_Q_TAC; HSSH_SH_AF_FRAME2_TAC];;

let HSSH_SH_AFTER_TAC =
  HSSH_SH_AFTER_INTRO_TAC THEN HSSH_SH_AF_POST_TAC THENL
   [HSSH_SH_AF_SUCC_TAC; HSSH_SH_AF_FAIL_TAC];;
