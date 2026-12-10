(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The ENTRY part of the lift of s2n_finish_read to the invariant of the     *)
(* drivers (s2n_hsl_finish_read2_spec.ml).                                   *)
(*                                                                           *)
(* The lift instantiates the theorem of the five callees of the function     *)
(* (s2n_hsl_finish_read_glue_spec.ml) at the ghost state of the contract,    *)
(* for the two kinds of message that a receive handler leaves to the call:   *)
(* the client's Finished and the ClientHello. This file has the terms of the *)
(* instance (the ghost values read at the entry state, the blocks of the     *)
(* connection carved out of the model of the allocator, the contract of the  *)
(* server key schedule of the kind with its regions and its postcondition)   *)
(* and the tactics of the ENTRY goal, the precondition of the glue: the      *)
(* facts of the invariant at the entry state normalised with the ghosts, the *)
(* position of the connection in the tables of the state machine and the     *)
(* kind of the message, the suite, the hashes, the cipher of the record      *)
(* algorithm and the contracts of the set-key callbacks of the three suites  *)
(* of TLS 1.3, the disjointness of the regions, and the closers of the       *)
(* conjuncts of the goal (hfr_entry_close).                                  *)
(*                                                                           *)
(* The lemmas about the bytes outside the frames of the callees (the         *)
(* S2N_HFR_FRAME_BYTES lemmas) are used by the AFTER part                    *)
(* (s2n_hsl_finish_read_after.ml) too. The helper names have the prefixes    *)
(* hfr_ and S2N_HFR_.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_glue_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_schedule_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_static_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_hashes.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_set_key_cb_instances.ml";;
needs "common/tls13_server_nfin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_parts.ml";;

(* ------------------------------------------------------------------------- *)
(* The introduction of the lift: the contract unfolded.                      *)
(* ------------------------------------------------------------------------- *)

let hfr_intro_tac =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hs_finish_read_contract2] THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`; `h:H`;
                       `g:tls_ghost`; `m:byte list`] THEN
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
              tls_g_rest; tls_g_S; tls_g_inp];;

let hfr_intro2_tac =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `fl:tls_ev list = [EvMsg T m]`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `rest:byte list = []`)) THEN
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The ghost values read at the entry state.                                 *)
(* ------------------------------------------------------------------------- *)

(* the ghost values read at the entry state: (variable, function of state) *)
let hfr_ghost_pairs =
 [`actual:byte`, `read (memory :> bytes8 (word_add conn
     (word s2n_connection__actual_protocol_version)))`;
  `cv:byte`, `read (memory :> bytes8 (word_add conn
     (word s2n_connection__client_protocol_version)))`;
  `sv:byte`, `read (memory :> bytes8 (word_add conn
     (word s2n_connection__server_protocol_version)))`;
  `cmode:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__mode)))`;
  `sm:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__handshake__state_machine)))`;
  `htype:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__handshake__handshake_type)))`;
  `mn:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__handshake__message_number)))`;
  `cfl:int32`, `read (memory :> bytes32 conn)`;
  `qflags:byte`, `read (memory :> bytes8 conn)`;
  `eds:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__early_data_state)))`;
  `est:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__secrets__extract_secret_type)))`;
  `sec:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__secure)))`;
  `cs:int64`, `read (memory :> bytes64 (word_add sec (word 0)))`;
  `alg:int32`, `read (memory :> bytes32 (word_add cs
     (word s2n_cipher_suite__prf_alg)))`;
  `sb:byte list`, `read (memory :> bytelist (word_add conn
     (word s2n_tls13_secret_extract),
     EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2))`;
  `flen:byte`, `read (memory :> bytes8 (word_add conn
     (word s2n_connection__handshake__finished_len)))`;
  `iodata:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__handshake__io)))`;
  `wc:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__handshake__io__write_cursor)))`;
  `hwm:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__handshake__io__high_water_mark)))`;
  `flb:byte`, `read (memory :> bytes8 (word_add conn
     (word s2n_connection__handshake__io__alloced)))`;
  `hsize:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__handshake__io__blob__size)))`;
  `hs:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__handshake__hashes)))`;
  `ctx:num->int64`, `\s:armstate. \a:num. read (memory :> bytes64
     (word_add hs (word (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s`;
  `wa32:int32`, `read (memory :> bytes32 (word_add hs (word (440 + 8))))`;
  `wrb:byte`, `read (memory :> bytes8 (word_add hs (word (440 + 12))))`;
  `rq:num->byte`, `\s:armstate. \a:num. read (memory :> bytes8
     (word_add conn (word (s2n_connection__handshake__required_hash_algs
                           + a)))) s`;
  `mreg:num`, `read (memory :> bytes(ka,kl))`;
  `fips:byte`, `read (memory :> bytes8 (word(pc +
    data_s2n_fips_mode_enabled)))`;
  `u:byte`, `read (memory :> bytes8 (word(pc + data_s2n_in_unit_test_value)))`;
  `scb:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__secret_cb)))`;
  `scbctx:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__secret_cb_context)))`;
  `config:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__config)))`;
  `fflags:byte`, `read (memory :> bytes8 config)`;
  `kcb:int64`, `read (memory :> bytes64 (word_add config (word 392)))`;
  `kctx:int64`, `read (memory :> bytes64 (word_add config (word 400)))`;
  `cr:byte list`, `read (memory :> bytelist (word_add conn
     (word s2n_connection__client_hello__random),32))`;
  `cont:int64#num->num`, `\s:armstate. \blk:int64#num.
     read (memory :> bytes blk) s`;
  (* the ghosts of the key schedule *)
  `actxc:int64`, `read (memory :> bytes64 (word_add sec
     (word(s2n_crypto_parameters__client_key + 8))))`;
  `actxs:int64`, `read (memory :> bytes64 (word_add sec
     (word(s2n_crypto_parameters__server_key + 8))))`;
  `ra:int64`, `read (memory :> bytes64 (word_add cs
     (word s2n_cipher_suite__record_alg)))`;
  `ciph:int64`, `read (memory :> bytes64 (word_add ra
     (word s2n_record_algorithm__cipher)))`;
  `kms:byte`, `read (memory :> bytes8 (word_add ciph
     (word s2n_cipher__key_material_size)))`;
  `fdec:int64`, `read (memory :> bytes64 (word_add ciph
     (word s2n_cipher__set_decryption_key)))`;
  `fenc:int64`, `read (memory :> bytes64 (word_add ciph
     (word s2n_cipher__set_encryption_key)))`;
  `cptr0:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__client)))`;
  `sptr0:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__server)))`;
  `civ0:byte list`, `read (memory :> bytelist (word_add sec
     (word s2n_crypto_parameters__client_implicit_iv),12))`;
  `siv0:byte list`, `read (memory :> bytelist (word_add sec
     (word s2n_crypto_parameters__server_implicit_iv),12))`;
  `cseq0:int64`, `read (memory :> bytes64 (word_add sec
     (word s2n_crypto_parameters__client_sequence_number)))`;
  `sseq0:int64`, `read (memory :> bytes64 (word_add sec
     (word s2n_crypto_parameters__server_sequence_number)))`;
  `cst:int16`, `\s:armstate. s2n_conn_suite conn s`];;

let hfr_ghost_tac : tactic =
  MAP_EVERY (fun (v,f) -> GHOST_INTRO_TAC v f) hfr_ghost_pairs;;

(* ------------------------------------------------------------------------- *)
(* The instance of the glue theorem.                                         *)
(* ------------------------------------------------------------------------- *)

(* instantiation of the glue theorem: terms for the 93 variables *)
let hfr_blocks =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32)]`;;

let hfr_carve_regions =
  list_mk_icomb "s2n_hsee_carves" [hfr_blocks; `regions:(int64#num)list`];;

let hfr_carve_repr =
  list_mk_icomb "s2n_hsee_carves_repr"
    [`heap_repr:H->armstate->bool`; `live:H->(int64#num)list`; hfr_blocks];;

let hfr_carve_live =
  list_mk_icomb "s2n_hsee_carves_live"
    [`live:H->(int64#num)list`; hfr_blocks];;

let hfr_inst_terms (ik:term) (pa:term) (q:term) (nl:term) (wsl:term) =
  [`conn:int64`; `actual:byte`; `cmode:int32`; `cv:byte`; `sv:byte`;
   `word 0:int32`; `sec:int64`; `cs:int64`; `alg:int32`; `est:int32`;
   `hs:int64`; `sb:byte list`;
   `tls_ev_msgs (tr:tls_ev list)`;
   `tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg T (m:byte list)])`;
   `ctx:num->int64`;
   `\a. if a = val(alg:int32) /\ ~(tls_ev_msgs (tr:tls_ev list) = [])
        then tls_transcript ((H:tls_hashf) a) (tls_ev_msgs tr) else []`;
   `val(wa32:int32)`; `~(wrb:byte = word 0)`;
   `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `sm12:num`;
   `flen:byte`; `fips:byte`; `mds:num->int64`; `H:tls_hashf`;
   `HL:num->num`; `mreg:num`; `pc:num`; `returnaddress:int64`;
   `stackpointer:int64`;
   `imp "__tls_get_addr":int64`; `imp "EVP_MD_CTX_new":int64`;
   `imp "EVP_MD_CTX_free":int64`; `imp "EVP_DigestInit_ex":int64`;
   `imp "EVP_MD_CTX_md":int64`; `imp "EVP_DigestUpdate":int64`;
   `imp "EVP_MD_CTX_size":int64`; `imp "EVP_DigestFinal_ex":int64`;
   `imp "EVP_DigestFinalXOF":int64`; `imp "EVP_MD_CTX_copy_ex":int64`;
   `imp "memmove":int64`; `imp "memset":int64`;
   `sk:num`; `sk + 1888`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `mo:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`; `qflags:byte`; `scb:int64`;
   `scbctx:int64`; `config:int64`; `fflags:byte`; `u:byte`; `kcb:int64`;
   `kctx:int64`; `cr:byte list`; `h:H`; `cont:int64#num->num`;
   hfr_carve_regions; `align:num`;
   hfr_carve_repr;
   hfr_carve_live;
   `alloc:H->num->int64#H`; `free:H->int64->H`;
   `imp "malloc":int64`; `imp "free":int64`; `word 0:int64`; `0`;
   `eds:int32`; `iodata:int64`; `wc:int32`; `hwm:int32`; `flb:byte`;
   `m:byte list`; `rq:num->byte`; nl; wsl; ik; pa; q; `cfl:int32`;
   `sendf:int64`; `sctx:int64`; `rctx:int64`;
   `imp "setsockopt":int64`; `eloc:int64`];;

(* The contract s2n_key_schedule_contract_gcc13_O2 of
   s2n_server_key_schedule (the instance of the ws statement), built like
   S2N_SERVER_KEY_SCHEDULE_GCC13_O2_CONTRACT_STMT of
   s2n_server_key_schedule_proof.ml: the hypotheses of the statement without
   the stack, then the contract with P the precondition after x0 and Q r the
   postcondition with the result r in w0 in place of x0. *)

let S2N_HFR_KSWS_CONTRACT_STMT =
  let stmt = S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
    in
  let vs,body = strip_forall stmt in
  let hyps,ens = dest_imp body in
  let spv = `stackpointer:int64` and rav = `returnaddress:int64` in
  let stack = `word_sub (stackpointer:int64) (word(sk + 1888)),sk + 1888` in
  let rec strip tm =
    match tm with
      Comb(Comb(Const("aligned",_),_),x) when x = spv -> `T`
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
        when r = stack -> `T`
    | Comb(Comb(Const("ALL",_) as a,(Comb(Const("nonoverlapping",_),_) as p)),
           l) when is_list l ->
        mk_comb(mk_comb(a,p),
                mk_list(filter ((<>) stack) (dest_list l),type_of stack))
    | Comb(f,x) -> mk_comb(strip f,strip x)
    | Abs(v,b) -> mk_abs(v,strip b)
    | _ -> tm in
  let hyps' = rhs(concl(REWRITE_CONV[] (strip hyps))) in
  let _ = if free_in spv hyps' then failwith "KSWS_CONTRACT_STMT: stack" in
  let pre,post = match ens with
      Comb(Comb(Comb(Comb(Const("ensures",_),_),p),q),_) -> p,q
    | _ -> failwith "KSWS_CONTRACT_STMT" in
  let s,pbody = dest_abs pre in
  let rest = funpow 5 (rand) pbody in
  let s',qbody = dest_abs post in
  let rv = `r:int32` in
  let qbody' = subst [mk_eq(rv,`word 0:int32`),`read X0 s = word 0`;
                      mk_eq(rv,`word 4294967295:int32`),
                      `read X0 s = word 4294967295`] (rand qbody) in
  let nl = `APPEND [word pc,libs2n_size;
                    word(pc + libs2n_data),libs2n_data_size;
                    tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
                    conn,s2n_connection_size; sec,s2n_crypto_parameters_size;
                    cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
                    ciph,s2n_cipher_size]
                   (MAP (\(ty,d). (slot:int32->int32->int64) ty d,
                          EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2)
                        keys)`
  and ws = `[word_add (conn:int64) (word s2n_connection__client),16;
             word_add (sec:int64)
               (word s2n_crypto_parameters__client_implicit_iv),48;
             ka:int64,kl:num; tlsb:int64,libs2n_tls_size]` in
  let c = list_mk_comb(`s2n_key_schedule_contract_gcc13_O2`,
           [`word(pc + s2n_server_key_schedule):int64`; `sk + 1888`;
            `pc:num`; `conn:int64`; nl; ws; mk_abs(s,rest);
            mk_abs(rv,mk_abs(s',qbody'))]) in
  list_mk_forall(filter (fun v -> v <> spv && v <> rav) vs,
                 mk_imp(hyps',c));;

(* the assumed contract of the server key schedule of s2n_server_key_schedule_
   ws_proof.ml; it is discharged there (s2n_contracts_discharged_hsfr.ml) *)
let S2N_HFR_KSWS_CONTRACT = assume_spec S2N_HFR_KSWS_CONTRACT_STMT;;

(* the instance of the contract of the server key schedule (ws) at the ghost
   values of the lift *)
let hfr_ws_names =
  map (fun v -> fst(dest_var v))
    (fst(strip_forall S2N_HFR_KSWS_CONTRACT_STMT));;

let hfr_ws_inst is_cf =
  let tm n = match n with
    | "conn" -> `conn:int64` | "md" -> `cmode:int32` | "sm" -> `sm:int32`
    | "htype" -> `htype:int32` | "mn" -> `mn:int32` | "hs12" -> `hs12:num`
    | "actual" -> `actual:byte` | "cv" -> `cv:byte` | "sv" -> `sv:byte`
    | "keys" -> if is_cf then `[(word 3:int32,word 1:int32)]`
                else `[]:(int32#int32)list`
    | "sec" -> `sec:int64` | "cs" -> `cs:int64` | "ra" -> `ra:int64`
    | "ciph" -> `ciph:int64` | "prf" -> `alg:int32` | "kms" -> `kms:byte`
    | "est" -> `est:int32` | "fenc" -> `fenc:int64` | "fdec" -> `fdec:int64`
    | "calg" -> `tls_suite_aead (cst:int16)`
    | "actxc" -> `actxc:int64` | "actxs" -> `actxs:int64`
    | "fips" -> `fips:byte` | "mds" -> `mds:num->int64`
    | "H" -> `H:tls_hashf` | "HL" -> `HL:num->num` | "m" -> `mreg:num`
    | "slot" -> `\ty d. word_add (conn:int64)
         (word (s2n_tls13_secret_slot_gcc13_O2 (val(ty:int32))
           (val(d:int32))))`
    | "secret" -> `\(ty:int32) (d:int32).
         tls_c_ap_secret (H:tls_hashf) cst (ss:byte list)
           (tls_ms_to_sfin (tls_ev_msgs (tr:tls_ev list)))`
    | "pc" -> `pc:num`
    | "tga" -> `imp "__tls_get_addr":int64`
    | "nwf" -> `imp "EVP_MD_CTX_new":int64`
    | "fcf" -> `imp "EVP_MD_CTX_free":int64`
    | "dif" -> `imp "EVP_DigestInit_ex":int64`
    | "mdf" -> `imp "EVP_MD_CTX_md":int64`
    | "duf" -> `imp "EVP_DigestUpdate":int64`
    | "szf" -> `imp "EVP_MD_CTX_size":int64`
    | "fnf" -> `imp "EVP_DigestFinal_ex":int64`
    | "xff" -> `imp "EVP_DigestFinalXOF":int64`
    | "cpf" -> `imp "EVP_MD_CTX_copy_ex":int64`
    | "mmf" -> `imp "memmove":int64` | "msf" -> `imp "memset":int64`
    | "agf5" -> `imp "EVP_aead_aes_128_gcm_tls13":int64`
    | "agf6" -> `imp "EVP_aead_aes_256_gcm_tls13":int64`
    | "agf7" -> `imp "EVP_aead_chacha20_poly1305":int64`
    | "itf" -> `imp "EVP_AEAD_CTX_init":int64`
    | "sk" -> `sk:num` | "ka" -> `ka:int64` | "kl" -> `kl:num`
    | "mdr" -> `mdr:num->int64->num->byte list->bool`
    | "ko" -> `mo:num->K` | "aeadv" -> `aeadv:num->int64->(num#byte
      list)option`
    | "blkv" -> `blkv:num->int64->num option`
    | "cipv" -> `cipv:num->int64->C option` | "ko'" -> `ao:num->L`
    | "tlsb" -> `tlsb:int64` | "ea" -> `ea:int64` | "el" -> `el:num`
    | "ev" -> `ev:num`
    | "cptr0" -> `cptr0:int64` | "sptr0" -> `sptr0:int64`
    | "civ0" -> `civ0:byte list` | "siv0" -> `siv0:byte list`
    | "cseq0" -> `cseq0:int64` | "sseq0" -> `sseq0:int64`
    | "pkv" -> `pkv:num->int64->num option`
    | "kv" -> `kv:num->int64->kex_obj option`
    | _ -> failwith ("hfr_ws_inst: " ^ n) in
  let vs,body = strip_forall S2N_HFR_KSWS_CONTRACT_STMT in
  let args = map (fun v -> let t = tm (fst(dest_var v)) in
                  if type_of t <> type_of v then
                    failwith ("hfr_ws_inst type: " ^ fst(dest_var v) ^ " "
                              ^ string_of_type (type_of t) ^ " vs "
                              ^ string_of_type (type_of v))
                  else t) vs in
  let th = SPECL args (ASSUME S2N_HFR_KSWS_CONTRACT_STMT) in
  concl th;;

(* The terms of the glue instance that come from the key schedule: Ik (the
   state facts of the precondition of the key schedule), PA, Q, nl and ws. *)

let hfr_ct is_cf =
  let (hyps1, ct1) = dest_imp (hfr_ws_inst is_cf) in
  (hyps1, snd(strip_comb ct1));;

(* Ik: the precondition P of the contract without the region fact *)
let hfr_simp_imp =
  let rec simp t =
    match t with
      Comb(Comb(Const("==>",_),Const("T",_)),x) -> simp x
    | Comb(Comb(Const("==>",_),Const("F",_)),x) -> `T`
    | Comb(f,x) -> mk_comb(simp f, simp x)
    | Abs(v,b) -> mk_abs(v,simp b)
    | _ -> t in
  simp;;

let hfr_ik is_cf =
  let (_,args) = hfr_ct is_cf in
  let pP = el 6 args in
  let (sv,pb) = dest_abs pP in
  let regfact = `read (memory :> bytes(ka:int64,kl:num)) (s:armstate) =
    (mreg:num)` in
  let pb' = subst [`T`,regfact] pb in
  let nk = if is_cf then `~([word 3:int32,word 1:int32] = [])`
           else `~([]:(int32#int32)list = [])` in
  let pb'' = subst [(if is_cf then `T` else `F`),nk] pb' in
  mk_abs(sv,hfr_simp_imp pb'');;

let hfr_nl is_cf =
  let (_,args) = hfr_ct is_cf in
  rhs(concl(DEPTH_CONV BETA_CONV (el 4 args)));;

let hfr_ws is_cf =
  let (_,args) = hfr_ct is_cf in el 5 args;;

(* Q *)
let hfr_q is_cf =
  if not is_cf then
    `\(r:int32) (s:armstate). r = word 0 /\
       ?m'. read (memory :> bytes(ka:int64,kl:num)) s = m' /\
            s2n_hfr_pa (mdr:num->int64->num->byte list->bool) (mo:num->K)
              (ctx:num->int64) (mreg:num) m'`
  else
  let (_,args) = hfr_ct true in
  let qQ = el 7 args in
  let (rv, qb1) = dest_abs qQ in
  let (sv2, qb) = dest_abs qb1 in
  let (_,(thn,els)) = dest_cond qb in
  let (_,(thn2,els2)) = dest_cond els in
  let (mv,body) = dest_exists els2 in
  let cs0 = conjuncts body in
  let dm = `s2n_hfr_dm (mdr:num->int64->num->byte list->bool) (ctx:num->int64)
    (mreg:num) (m':num)` in
  let cs1 = (el 0 cs0) :: dm :: (tl(tl cs0)) in
  mk_abs(rv,mk_abs(sv2,mk_exists(mv,list_mk_conj cs1)));;

let hfr_pa = `s2n_hfr_pa (mdr:num->int64->num->byte list->bool) (mo:num->K)
                (ctx:num->int64) (mreg:num)`;;

(* ------------------------------------------------------------------------- *)
(* The start of the ENTRY goal.                                              *)
(* ------------------------------------------------------------------------- *)

(* ENTRY: start *)
let hfr_entry_start_tac =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* ENTRY: the facts of the invariant at the entry state, normalised with the *)
(* ghost equations                                                           *)
let hfr_is_ghost_eq th =
  let c = concl th in
  is_eq c && is_var (rand c) &&
  (let l = lhand c in
   is_abs l || l = `s2n_conn_suite conn s` ||
   (match l with
      Comb(Comb(Const("read",_),_),Var("s",_)) -> true
    | _ -> false));;

let hfr_geqs asl =
  let gs = map snd (filter (fun (_,th) -> hfr_is_ghost_eq th) asl) in
  (* the function ghosts as rewrites of the applications *)
  let bs = mapfilter (fun th ->
    let c = concl th in
    if is_abs (lhand c) && not (rand c = `cont:int64#num->num`) then
      let (v,_) = dest_abs (lhand c) in
      let a = variant (freesl (hyp th @ [c])) v in
      GEN a (BETA_RULE (AP_THM th a))
    else failwith "no") gs in
  let all = gs @ bs in
  all @ mapfilter (fun th ->
    let th' = REWRITE_RULE [WORD_ADD_0] th in
    if concl th' = concl th then failwith "same" else th') all;;

let hfr_inv_defs =
  [s2n_srv_inv_send_in; s2n_srv_mem_in; s2n_srv_fields_in; s2n_srv_cb;
   s2n_srv_int_core; s2n_srv_out; s2n_int_bufs; s2n_int_sid; s2n_int_ch;
   s2n_int_misc; s2n_int_hashes; s2n_int_secrets; s2n_int_choice;
   s2n_int_aead; s2n_int_kex; s2n_int_hio; s2n_int_heap; s2n_int_fresh;
   s2n_int_suite; s2n_int_scheme; s2n_int_out; s2n_int_map; s2n_rel_rec;
   s2n_srv_heap; s2n_cfg_ok; tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro;
     tls_g_R;
   tls_g_rest; tls_g_S; tls_g_inp; LET_DEF; LET_END_DEF];;

let hfr_facts_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let inv = snd (find (fun (_,th) -> hsl_is_app "s2n_srv_inv_send_in" th)
      asl) in
    let th1 = REWRITE_RULE hfr_inv_defs inv in
    let th2 = REWRITE_RULE (geqs @ [WORD_ADD_0]) th1 in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th2) (asl,w);;

let hfr_pc_offsets (tm:term) =
  setify(mapfilter (fun t ->
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),pcv),k))
        when pcv = `pc:num` && is_numeral k -> dest_small_numeral k
    | _ -> failwith "no") (find_terms (fun t -> true) tm));;

let hfr_slot_norm th =
  if can (find_term (fun t -> match t with
        Comb(Comb(Const("word_add",_),Comb(Const("word",_),pcv)),
             Comb(Const("word",_),k)) -> pcv = `pc:num` && is_numeral k
      | _ -> false)) (concl th)
  then REWRITE_RULE[GSYM WORD_ADD] th else th;;

(* the environment: the relocated slots selected by the goal's offsets, the  *)
(* tables and the initial state of the library                               *)
let hfr_env_tac : tactic =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env" th then
      MAP_EVERY ASSUME_TAC
        (CONJUNCTS (REWRITE_RULE [s2n_srv_env; s2n_lib_init] th))
    else NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  W(fun (asl,w) ->
    ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
      ~select:(elf_slots_at (hfr_pc_offsets w))) THEN
  RULE_ASSUM_TAC hfr_slot_norm;;

(* the contracts of the library functions at the window sk *)
let hfr_prims_tac : tactic =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_lib_prims" th then
      MAP_EVERY ASSUME_TAC
        (CONJUNCTS (REWRITE_RULE [s2n_lib_prims; s2n_lib_digest;
                                  s2n_lib_libc] th))
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas on windows, bytes and disjointness.                                *)
(* ------------------------------------------------------------------------- *)

(* the low byte of a 32-bit word at the same address *)
let S2N_HFR_BYTES8_32 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* a prefix of a block is contained in it *)
let S2N_HFR_CONT_PREFIX = prove
 (`!(a:int64) m n. m <= n ==> contained (a,m) (a,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC);;

(* the window of the callee, 2080 + sk below the stack pointer, is in the *)
(* window of the lift                                                     *)
let S2N_HFR_SUBWIN = prove
 (`!(sp:int64) sk n k. k <= n /\ sk + n <= val sp
     ==> contained (word_sub sp (word (sk + k)),sk + k)
                   (word_sub sp (word (sk + n)),sk + n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word (sk + k))) (word_sub sp (word (sk + n))):int64
    = word_sub (word (sk + n)) (word (sk + k))` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sub (word (sk + n)) (word (sk + k)):int64 = word (n - k)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`sk + n`; `sk + k`] (INST_TYPE [`:64`,`:N`] WORD_SUB)) THEN
    SUBGOAL_THEN `sk + k <= sk + n` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(sk + n) - (sk + k) = n - k`
      (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n - k) MOD 2 EXP 64 = n - k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* nonoverlapping with the window gives it with the smaller window *)
let S2N_HFR_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_SYM]);;

let S2N_HFR_WIN_NOV = prove
 (`!(sp:int64) sk n k (r:int64#num).
     k <= n /\ sk + n <= val sp /\
     nonoverlapping (word_sub sp (word (sk + n)),sk + n) r
     ==> nonoverlapping (word_sub sp (word (sk + k)),sk + k) r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word (sk + n)),sk + n):int64#num` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HFR_SUBWIN THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_HFR_WIN_ALL = prove
 (`!(sp:int64) sk n k (l:(int64#num)list).
     k <= n /\ sk + n <= val sp /\
     ALL (nonoverlapping (word_sub sp (word (sk + n)),sk + n)) l
     ==> ALL (nonoverlapping (word_sub sp (word (sk + k)),sk + k)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    fst(dest_const(fst(strip_comb(concl th)))) = "ALL")) THEN
  MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HFR_WIN_NOV THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

(* the first byte of memory: a sub-region of the first page *)
let S2N_HFR_W01 = prove
 (`!r. nonoverlapping (word 0:int64,4096) r
       ==> nonoverlapping (word 0:int64,1) r`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HFR_CONT_PREFIX THEN ARITH_TAC;
    ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two live blocks of different sizes: different and apart.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_TWO_BLOCKS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s
    (b:int64) bn (c:int64) cn.
    allocator_model regions align heap_repr live alloc free /\
    ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn /\
    heap_repr h s /\ MEM (b,bn) (live h) /\ MEM (c,cn) (live h) /\
    ~(cn = bn)
    ==> ~(c = b) /\ nonoverlapping (c,cn) (b,bn)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:int64`; `cn:num`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:int64`; `cn:num`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `c:int64 = b` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* a region inside a region of the model, whose bounds do not wrap around, *)
(* does not wrap around                                                     *)
let S2N_HFR_EX_BOUND = prove
 (`!(regions:(int64#num)list) (p:int64) n.
     ALL (nonoverlapping (word 0,1)) regions /\
     ALL (\(a:int64,l:num). val a + l < 2 EXP 64) regions /\
     EX (contained (p,n)) regions
     ==> val p + n < 2 EXP 64`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `n:num`] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THENL
   [ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64];
      MP_TAC(SPECL [`p:int64`; `n:num`; `a:int64`; `l:num`]
                   ALLOC_IB_CONTAINED_SIMPLE) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `nonoverlapping (word 0:int64,1) (a,l)` THEN
          REWRITE_TAC[ALLOC_IB_NOWRAP];
          ASM_ARITH_TAC];
        ASM_ARITH_TAC]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the five blocks of the connection that the finishing of a message needs *)
let hfr_blk_sizes = [`s2n_connection_size:num`;
  `s2n_handshake_hashes_size:num`;
  `s2n_crypto_parameters_size:num`; `s2n_config_size:num`; `hsz:num`];;

let hfr_blk_ptrs = [`conn:int64`; `hs:int64`; `sec:int64`; `config:int64`;
                    `iodata:int64`];;

let hfr_blk_list =
  mk_list(map2 (fun p n -> mk_pair(p,n)) hfr_blk_ptrs hfr_blk_sizes,
          `:int64#num`);;

let S2N_HFR_NE_SYM = prove
 (`!a b:int64. ~(a = b) ==> ~(b = a)`, MESON_TAC[]);;

let S2N_HFR_CARVE_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (f:int64) (g:int64) (ea:int64) (el:num) (ev:num) (sk:num)
   (conn:int64) (hs:int64) (sec:int64) (config:int64) (iodata:int64)
   (hsz:num) (h:H) (s:armstate).
    allocator_model regions align heap_repr live alloc free /\
    malloc_contract_ib f ea el ev sk regions heap_repr live alloc /\
    free_contract_ib g ea el ev sk regions heap_repr live free /\
    ALL (nonoverlapping (word 0,1)) regions /\
    ALL (nonoverlapping (ea,el)) regions /\
    ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions /\
    heap_repr h s /\
    MEM (conn,s2n_connection_size) (live h) /\
    MEM (hs,s2n_handshake_hashes_size) (live h) /\
    MEM (sec,s2n_crypto_parameters_size) (live h) /\
    MEM (config,s2n_config_size) (live h) /\
    MEM (iodata,hsz) (live h) /\ 17413 <= hsz
    ==> allocator_model (s2n_hsee_carves [conn:int64,s2n_connection_size;
      hs:int64,s2n_handshake_hashes_size; sec:int64,s2n_crypto_parameters_size;
      config:int64,s2n_config_size; iodata:int64,hsz] regions) align
      (s2n_hsee_carves_repr heap_repr live [conn:int64,s2n_connection_size;
      hs:int64,s2n_handshake_hashes_size; sec:int64,s2n_crypto_parameters_size;
      config:int64,s2n_config_size; iodata:int64,hsz]) (s2n_hsee_carves_live
      live [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
      sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
      iodata:int64,hsz]) alloc free /\
        malloc_contract_ib f ea el ev sk (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) (s2n_hsee_carves_repr heap_repr live
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) (s2n_hsee_carves_live live
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) alloc /\
        free_contract_ib g ea el ev sk (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) (s2n_hsee_carves_repr heap_repr live
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) (s2n_hsee_carves_live live
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) free /\
        malloc_contract f ea el ev sk (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) (s2n_hsee_carves_repr heap_repr live
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) (s2n_hsee_carves_live live
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) alloc /\
        free_contract g ea el ev sk (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) (s2n_hsee_carves_repr heap_repr live
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) (s2n_hsee_carves_live live
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) free /\
        (s2n_hsee_carves_repr heap_repr live [conn:int64,s2n_connection_size;
          hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz]) h s /\
        ALL (\(a:int64,n:num). val a + n < 2 EXP 64) (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) /\
        ALL (nonoverlapping (word 0,1)) (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) /\
        ALL (nonoverlapping (ea,el)) (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) /\
        ALL (nonoverlapping (conn:int64,s2n_connection_size)) (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) /\
        ALL (nonoverlapping (hs:int64,s2n_handshake_hashes_size))
          (s2n_hsee_carves [conn:int64,s2n_connection_size;
          hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) /\
        ALL (nonoverlapping (sec:int64,s2n_crypto_parameters_size))
          (s2n_hsee_carves [conn:int64,s2n_connection_size;
          hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) /\
        ALL (nonoverlapping (config:int64,s2n_config_size)) (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) /\
        ALL (nonoverlapping (iodata:int64,hsz)) (s2n_hsee_carves
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] regions) /\
        PAIRWISE nonoverlapping [conn:int64,s2n_connection_size;
          hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] /\
        PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q))
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] /\
        ALL (\(a:int64,n:num). val a + n <= 2 EXP 64)
          [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] /\
        ~(config:int64 = word 0) /\
        s2n_hsee_carves_ok [conn:int64,s2n_connection_size;
          hs:int64,s2n_handshake_hashes_size;
          sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
          iodata:int64,hsz] /\
        EX (contained (conn:int64,s2n_connection_size)) regions /\
        EX (contained (hs:int64,s2n_handshake_hashes_size)) regions /\
        EX (contained (sec:int64,s2n_crypto_parameters_size)) regions /\
        EX (contained (config:int64,s2n_config_size)) regions /\
        EX (contained (iodata:int64,hsz)) regions`;;

let hfr_carve_env =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`];;

let hfr_carve_pairs =
  let rec pairs l = match l with
      [] -> []
    | x::t -> map (fun y -> (x,y)) t @ pairs t in
  pairs (zip hfr_blk_ptrs hfr_blk_sizes);;

let hfr_blk_nov (b,bn) =
  MP_TAC(SPECL [hfr_blk_list; `regions:(int64#num)list`; b; bn]
          S2N_HSEE_CARVES_BLOCK) THEN ASM_REWRITE_TAC[MEM; PAIR_EQ];;

let S2N_HFR_CARVE_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the facts of each live block *)
  MAP_EVERY (fun (b,bn) ->
    MP_TAC(SPECL (hfr_carve_env @ [`h:H`; `s:armstate`; b; bn])
                 ALLOC_IB_LIVE_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC) (zip hfr_blk_ptrs hfr_blk_sizes) THEN
  (* the blocks are different and apart (the earlier one first) *)
  MAP_EVERY (fun ((c,cn),(b,bn)) ->
    MP_TAC(SPECL (hfr_carve_env @ [`h:H`; `s:armstate`; b; bn; c; cn])
                 S2N_HFR_TWO_BLOCKS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = mk_neg(mk_eq(c,b)) then
        ASSUME_TAC(MATCH_MP S2N_HFR_NE_SYM th) else NO_TAC)) hfr_carve_pairs
          THEN
  SUBGOAL_THEN
   (subst [hfr_blk_list,`bl:(int64#num)list`] `s2n_hsee_carves_ok bl`)
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsee_carves_ok; FST; SND] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [hfr_blk_list,`bl:(int64#num)list`]
      `ALL (nonoverlapping (ea:int64,el:num)) bl`)
  ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL ([hfr_blk_list; `f:int64`; `g:int64`; `ea:int64`; `el:num`;
                 `ev:num`; `sk:num`; `regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`])
         S2N_HSEE_CARVES_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   ([ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_MALLOC_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FREE_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [hfr_blk_list; `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `h:H`; `s:armstate`]
            S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ALL]];
    MP_TAC(SPECL [hfr_blk_list; `regions:(int64#num)list`]
            S2N_HSEE_CARVES_ALL_EX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `a:int64`; `l:num`]
            S2N_HFR_EX_BOUND) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [hfr_blk_list; `regions:(int64#num)list`; `word 0:int64`;
                  `1`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [hfr_blk_list; `regions:(int64#num)list`; `ea:int64`;
                  `el:num`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[]] @
    map hfr_blk_nov (zip hfr_blk_ptrs hfr_blk_sizes) @
   [REWRITE_TAC[PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[PAIRWISE; ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[]] @
    [REWRITE_TAC[GSYM VAL_EQ_0] THEN
     FIRST_ASSUM(MP_TAC o check (fun th ->
       concl th = `0 < val (config:int64)`)) THEN ARITH_TAC] @
    map (fun _ -> ASM_REWRITE_TAC[]) (1--6));;

let S2N_HFR_CARVE = prove(S2N_HFR_CARVE_STMT, S2N_HFR_CARVE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The shortening of a string for the messages of the tactics.               *)
(* ------------------------------------------------------------------------- *)

let hfr_short s n = if String.length s > n then String.sub s 0 n else s;;

(* the state of the machine before the client's Finished and before a *)
(* ClientHello, and the count of Finished messages of the trace        *)

let S2N_HFR_STEP_RECVCH_FROM = prove
 (`!s s'. tls_server_step s RecvClientHello s' ==> s = S_START`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_STATE_DISTINCT;
              TLS_SERVER_STATE_INJECTIVE; TLS_SERVER_EVENT_DISTINCT] THEN
  DISCH_THEN(REPEAT_TCL STRIP_THM_THEN MP_TAC) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let hfr_next_run_stmt ev s0 =
  subst [ev,`ev:tls_server_event`; s0,`s0:tls_server_state`]
 `!tr e0.
     tls_srv_next_event tr (HandshakeEvent ev) /\
     tls_ev_event e0 = SOME (HandshakeEvent ev)
     ==> ?rs1. MAP tls_ev_event tr = MAP SOME rs1 /\
               tls_server_run S_START (tls_server_handshake_events rs1) s0`;;

let hfr_next_run_tac ev steplem =
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e0:tls_ev` o
                REWRITE_RULE[tls_srv_next_event]) THEN
  ASM_REWRITE_TAC[tls_srv_order] THEN
  DISCH_THEN(X_CHOOSE_THEN `st':tls_server_state`
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && has_const_named "MAP" (lhs(concl th)) &&
    has_const_named "APPEND" (lhs(concl th)))) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `e0:tls_ev`;
                 `rs:tls_server_record_event list`;
                 mk_comb(`HandshakeEvent`,ev)] TLS_MAP_SNOC) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `rs:tls_server_record_event list`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_server_run" (concl th))) THEN
  REWRITE_TAC[TLS_HEVS_APPEND; TLS_HEVS_CONS_L; tls_server_record_handshake;
              APPEND; TLS_SERVER_RUN_APPEND; TLS_SERVER_RUN_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:tls_server_state` (CONJUNCTS_THEN2
    ASSUME_TAC (X_CHOOSE_THEN `s2:tls_server_state` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `rs1:tls_server_record_event list` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP steplem o check (fun th ->
    has_const_named "tls_server_step" (concl th))) THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_HFR_NEXT_FIN_RUN = prove
 (hfr_next_run_stmt `RecvFinished` `S_WAIT_FINISHED`,
  hfr_next_run_tac `RecvFinished` TLS_STEP_RECVFIN_FROM);;

let S2N_HFR_NEXT_CH_RUN = prove
 (hfr_next_run_stmt `RecvClientHello` `S_START`,
  hfr_next_run_tac `RecvClientHello` S2N_HFR_STEP_RECVCH_FROM);;

let S2N_HFR_DECODE_CH = prove
 (`!body. LENGTH body < 2 EXP 24
          ==> tls_decode tls_get_handshake
                (tls_handshake (tls_msg_client_hello,body)) =
              SOME (tls_msg_client_hello,body)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_HFR_EV_EVENT_CH = prove
 (`!body. LENGTH body < 2 EXP 24
          ==> tls_ev_event
                (EvMsg T (tls_handshake (tls_msg_client_hello,body))) =
              SOME (HandshakeEvent RecvClientHello)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HFR_DECODE_CH) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[tls_ev_event; tls_server_event_of; th;
                tls_server_handshake_event; COND_CLAUSES; tls_opt_map]));;

(* the number of Finished messages of the trace before a ClientHello is 0,   *)
(* before the client's Finished 1                                            *)
let S2N_HFR_CH_NFIN = prove
 (`!tr. tls_srv_next_event tr (HandshakeEvent RecvClientHello)
        ==> tls_nfin (tls_ev_msgs tr) = 0`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`;
                `EvMsg T (tls_handshake (tls_msg_client_hello,[]))`]
         S2N_HFR_NEXT_CH_RUN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HFR_EV_EVENT_CH THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
         TLS_NFIN_OF_EVENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs1`; `S_START`; `S_START`]
         TLS_ST_NFIN_RUN) THEN
  ASM_REWRITE_TAC[tls_st_nfin] THEN ARITH_TAC);;

let S2N_HFR_CF_NFIN = prove
 (`!tr. tls_srv_next_event tr (HandshakeEvent RecvFinished)
        ==> tls_nfin (tls_ev_msgs tr) = 1`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`;
                `EvMsg T (tls_handshake (tls_msg_finished,[]))`]
         S2N_HFR_NEXT_FIN_RUN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_EV_EVENT_CFINISHED THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
         TLS_NFIN_OF_EVENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs1`; `S_START`;
                `S_WAIT_FINISHED`] TLS_ST_NFIN_RUN) THEN
  ASM_REWRITE_TAC[tls_st_nfin] THEN ARITH_TAC);;

(* the position: the progress relation for one more entry needs the TLS 1.3 *)
(* state machine                                                            *)
let S2N_HFR_SM2 = prove
 (`!sm t mn (tr:tls_ev list).
     s2n_rel_progress sm t (mn + 1) tr ==> sm = 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rel_progress] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HFR_VAL2 = prove
 (`!x:int32. val x = 2 ==> x = word 2`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  ASM_REWRITE_TAC[]);;

(* the entry of the table that the message is: the ClientHello or the *)
(* client's Finished, by the first byte of the message                *)
let S2N_HFR_KIND = prove
 (`!(e:num) mt (hdm:byte).
     (e = CLIENT_HELLO /\ mt = 1 \/ e = CLIENT_FINISHED /\ mt = 20) /\
     hdm = word mt
     ==> (hdm = word 20 ==> e = CLIENT_FINISHED /\ mt = 20) /\
         (~(hdm = word 20) ==> e = CLIENT_HELLO /\ mt = 1 /\ hdm = word 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HFR_VIEW_ORDER = prove
 (`!P cfg ss tr ri ro R rest S u st part.
     tls_view_mid P cfg ss tr ri ro R rest S u st part
     ==> tls_srv_order tr st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `tls_srv_trace P cfg ss tr st` THEN
  REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HFR_RECV_EV_CH = prove
 (`s2n_hsl_recv_ev (word 1) = HandshakeEvent RecvClientHello`,
  REWRITE_TAC[s2n_hsl_recv_ev; tls_msg_client_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HFR_MSGS_NE = prove
 (`!(tr:tls_ev list) (m:byte list).
     ~(tls_ev_msgs (APPEND tr [EvMsg T m]) = [])`,
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_HFR_CH_FILTER_NE = prove
 (`!(tr:tls_ev list) (m:byte list).
     ~(m = []) /\ HD m = tls_msg_client_hello
     ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                  (tls_ev_msgs (APPEND tr [EvMsg T m])) = [])`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; FILTER_APPEND; FILTER] THEN
  ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_HFR_NOT_SH = prove
 (`!x:byte. (x = word 1 \/ x = word 20) ==> ~(x = tls_msg_server_hello)`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[tls_msg_server_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Refining the facts base: the kind of the message (the ClientHello or the  *)
(* client's Finished), the end of the handshake excluded.                    *)
(* ------------------------------------------------------------------------- *)

(* resolve implications whose antecedent is a conjunction of assumptions *)
let hfr_resolve_tac : tactic =
  fun (asl,w) ->
    let find_fact tm =
      try Some (snd (find (fun (_,t) -> concl t = tm) asl))
      with Failure _ -> None in
    let rec prove_it tm =
      match find_fact tm with
        Some th -> th
      | None -> if is_conj tm then CONJ (prove_it (lhand tm))
                                         (prove_it (rand tm))
                else failwith "no" in
    let step th =
      let c = concl th in
      if is_imp c then (try MP th (prove_it (lhand c)) with Failure _ -> th)
      else th in
    RULE_ASSUM_TAC step (asl,w);;

(* rewrite the assumptions with facts, keeping the facts *)
let hfr_num_conv =
  NUM_EQ_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_LT_CONV;;

let hfr_simp_rule th =
  REWRITE_RULE [] (CONV_RULE (DEPTH_CONV hfr_num_conv) th);;

let hfr_rewrite_with (ths:thm list) : tactic =
  RULE_ASSUM_TAC (hfr_simp_rule o REWRITE_RULE ths) THEN
  MAP_EVERY ASSUME_TAC ths;;

(* split the conjunctions among the assumptions *)
let hfr_split_tac : tactic =
  fun (asl,w) ->
    let cs = filter (fun (_,th) -> is_conj (concl th)) asl in
    let others = filter (fun (_,th) -> not (is_conj (concl th))) asl in
    (MAP_EVERY (fun (_,th) -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) cs)
      (others,w);;

let hfr_nfin2 = `~(tls_nfin (tls_ev_msgs tr) = 2)`;;

let hfr_next_ev = `tls_srv_next_event tr (s2n_hsl_recv_ev (HD m))`;;

let hfr_hd20 = `HD m = word 20:byte`;;

let hfr_nfin2_tac : tactic =
  fun (asl,w) ->
    let th = snd (find (fun (_,t) -> concl t = hfr_nfin2) asl) in
    (hfr_rewrite_with [EQF_INTRO th]) (asl,w);;

(* the client's Finished: the trace has the server's Finished and the        *)
(* ServerHello                                                               *)
let hfr_cf_kind_tac : tactic =
  fun (asl,w) ->
    let nx = snd (find (fun (_,t) -> concl t = hfr_next_ev) asl) in
    let hd = snd (find (fun (_,t) -> concl t = hfr_hd20) asl) in
    let nx1 = REWRITE_RULE [hd; S2N_HSL_RECV_EV_FIN] nx in
    let nfin1 = MATCH_MP S2N_HFR_CF_NFIN nx1 in
    let facts = MATCH_MP TLS_NEXT_RECVFIN_FACTS (REWRITE_RULE [hd] nx) in
    (hfr_rewrite_with (nfin1 :: CONJUNCTS facts)) (asl,w);;

(* the lemma of the first ClientHello: no ServerHello was sent before it *)
let S2N_HFR_CH_NOSH_STMT =
 `!t0 mn (tr:tls_ev list) (st:tls_server_state).
    ~(tls13_handshake_gcc13_O2 t0 = []) /\
    ODD(t0 DIV FULL_HANDSHAKE) /\ ODD(t0 DIV MIDDLEBOX_COMPAT) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t0) /\
    s2n_rel_progress 2 t0 mn tr /\
    tls_srv_order tr st /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello)
    ==> ~tls_sent_sh (tls_ev_msgs tr)`;;

let S2N_HFR_CH_NOSH = prove(S2N_HFR_CH_NOSH_STMT,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t0:num`; `mn:num`; `tr:tls_ev list`; `st:tls_server_state`]
           S2N_HCP_SHAPE) THEN
  ASM_REWRITE_TAC[]);;

(* the messages of the trace without the last one (the premise of the last  *)
(* conjunct of s2n_int_fresh) have no ServerHello either: they are none or   *)
(* the ClientHello before the HelloRetryRequest                              *)

let S2N_HFR_MS_SHAPE_BUTLAST = prove
 (`!ms:(byte list)list. S2N_HCP_MS_SHAPE ms ==> ~tls_sent_sh (BUTLAST ms)`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[BUTLAST; NOT_CONS_NIL] THENL
   [REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; option_DISTINCT;
                NOT_EXISTS_THM];
    MP_TAC(SPECL [`[]:(byte list)list`; `c:byte list`]
             S2N_HFR_SENT_SH_APPEND) THEN
    ASM_REWRITE_TAC[APPEND] THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `HD (c:byte list) = tls_msg_client_hello`)) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[tls_msg_client_hello; tls_msg_server_hello] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; option_DISTINCT;
                  NOT_EXISTS_THM]]]);;

let S2N_HFR_CH_NOSH_BL_STMT =
 `!t0 mn (tr:tls_ev list) (st:tls_server_state).
    ~(tls13_handshake_gcc13_O2 t0 = []) /\
    ODD(t0 DIV FULL_HANDSHAKE) /\ ODD(t0 DIV MIDDLEBOX_COMPAT) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t0) /\
    s2n_rel_progress 2 t0 mn tr /\
    tls_srv_order tr st /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello)
    ==> ~tls_sent_sh (BUTLAST (tls_ev_msgs tr))`;;

let S2N_HFR_CH_NOSH_BL = prove(S2N_HFR_CH_NOSH_BL_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HFR_MS_SHAPE_BUTLAST THEN
  MP_TAC(SPECL [`t0:num`; `mn:num`; `tr:tls_ev list`; `st:tls_server_state`]
           S2N_HCP_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the trace with a message appended, without its last message *)
let S2N_HFR_BUTLAST_MSGS = prove
 (`!(tr:tls_ev list) b (m:byte list).
     BUTLAST (tls_ev_msgs (APPEND tr [EvMsg b m])) = tls_ev_msgs tr`,
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; BUTLAST_APPEND; BUTLAST; NOT_CONS_NIL;
              APPEND_NIL]);;

(* ------------------------------------------------------------------------- *)
(* The facts derived at the entry state: the position in the table (the      *)
(* state machine, the type, the entry), the kind of the message (the first   *)
(* byte) and the early data state.                                           *)
(* ------------------------------------------------------------------------- *)

let hfr_is_app name tm =
  try fst(dest_const(fst(strip_comb tm))) = name with Failure _ -> false;;

let hfr_derive_tac (is_cf:bool) : tactic =
  fun (asl,w) ->
    let step name f = try f () with Failure s -> failwith ("hfr_derive " ^ name
      ^ ": " ^ s) in
    let geqs = hfr_geqs asl in
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_derive: no assumption " ^ name) in
    let flpos = step "flpos" (fun () ->
      REWRITE_RULE (geqs @ [s2n_srv_fl_pos; s2n_srv_fl_nc; NOT_CONS_NIL;
        LET_DEF; LET_END_DEF])
        (fnd "flpos" (hfr_is_app "s2n_srv_fl_pos"))) in
    let sm2 = step "sm2" (fun () -> MATCH_MP S2N_HFR_SM2 flpos) in
    let smw2 = step "smw2" (fun () -> MATCH_MP S2N_HFR_VAL2 sm2) in
    let fld = step "fields" (fun () ->
      CONJUNCTS (MP (fnd "fields" (fun c -> is_imp c &&
                   lhand c = `val (sm:int32) = 2`)) sm2)) in
    let h3551 = el 0 fld and hlen = el 4 fld in
    let tbl = step "table" (fun () ->
      CONJUNCTS (REWRITE_RULE (geqs @ [LET_DEF; LET_END_DEF])
        (fnd "table" (fun c -> not (is_conj c) &&
           can (find_term (fun x -> x = `tls13_sm_writer_gcc13_O2`)) c)))) in
    let hwriter = el 1 tbl and hrec = el 2 tbl and hhd = el 3 tbl in
    let row = step "row" (fun () ->
      MP (SPECL [`val (htype:int32)`; `val (mn:int32)`] S2N_HFR_ROW)
         (CONJ h3551 (CONJ hlen (CONJ hwriter hrec)))) in
    let rowc = CONJUNCTS row in
    let kind = step "kind" (fun () ->
      CONJUNCTS (MP (SPECL [`EL (val (mn:int32)) (tls13_handshake_row_gcc13_O2
        (val (htype:int32)))`;
                     `tls13_sm_message_type_gcc13_O2 (EL (val (mn:int32))
                       (tls13_handshake_row_gcc13_O2 (val (htype:int32))))`;
                     `HD (m:byte list)`] S2N_HFR_KIND)
         (CONJ (el 0 rowc) hhd))) in
    let kth =
      if is_cf then
        let hd20 = fnd "hd20" (fun c -> c = `HD (m:byte list) = word 20:byte`)
          in
        CONJUNCTS (MP (el 0 kind) hd20)
      else
        let nhd20 = fnd "nhd20" (fun c -> c = `~(HD (m:byte list) = word
          20:byte)`) in
        CONJUNCTS (MP (el 1 kind) nhd20) in
    let ety = el 0 kth in    (* EL .. = CLIENT_FINISHED / CLIENT_HELLO *)
    let mtype = step "mtype" (fun () ->
      REWRITE_RULE [ety; smw2]
       (REWRITE_CONV [s2n_conn_message_type_gcc13_O2; smw2]
         `s2n_conn_message_type_gcc13_O2 (sm:int32) hs12 (val (htype:int32))
           (val (mn:int32))`)) in
    let eds2 = step "eds" (fun () ->
      REWRITE_RULE [TLS_EV_MSGS_APPEND_MSG; APPEND_EQ_NIL; NOT_CONS_NIL;
                    COND_CLAUSES]
        (fnd "eds" (fun c -> is_eq c && lhs c = `val (eds:int32)`))) in
    let msgsne = SPECL [`tr:tls_ev list`; `m:byte list`] S2N_HFR_MSGS_NE in
    let chne =
      if is_cf then []
      else
        let hd1 = el 2 kth in
        let mne = el 0 tbl in
        let tmch = REWRITE_CONV [tls_msg_client_hello] `tls_msg_client_hello`
          in
        [MP (SPECL [`tr:tls_ev list`; `m:byte list`] S2N_HFR_CH_FILTER_NE)
            (CONJ mne (TRANS hd1 (SYM tmch)))] in
    let nohrr = step "nohrr" (fun () ->
      let disj =
        if is_cf then
          let hd20 = fnd "hd20" (fun c -> c = `HD (m:byte list) = word
            20:byte`) in
          DISJ2 `HD (m:byte list) = word 1:byte` hd20
        else DISJ1 (el 2 kth) `HD (m:byte list) = word 20:byte` in
      MP (SPEC `m:byte list` S2N_HFR_NOT_HRR)
        (CONJ (el 0 tbl)
          (MP (SPEC `HD (m:byte list)` S2N_HFR_NOT_SH) disj))) in
    let allfacts = [flpos; sm2; smw2; msgsne; nohrr] @ chne @ tbl @ fld @ rowc
      @ kth @ [mtype; eds2] in
    MAP_EVERY ASSUME_TAC allfacts (asl,w);;

(* the ClientHello: the trace before it has no ServerHello and no Finished *)
let hfr_ch_kind_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_ch_kind: no assumption " ^ name) in
    let nx = fnd "next" (fun c -> c = hfr_next_ev) in
    let hd1 = fnd "hd1" (fun c -> c = `HD (m:byte list) = word 1:byte`) in
    let nx1 = REWRITE_RULE [hd1; S2N_HFR_RECV_EV_CH] nx in
    let nfin0 = MATCH_MP S2N_HFR_CH_NFIN nx1 in
    let vm = fnd "view" (hfr_is_app "tls_view_mid") in
    let ord = MATCH_MP S2N_HFR_VIEW_ORDER vm in
    let sm2 = fnd "sm2" (fun c -> c = `val (sm:int32) = 2`) in
    let prog = REWRITE_RULE [sm2]
      (fnd "prog" (fun c -> c = `s2n_rel_progress (val (sm:int32))
         (val (htype:int32)) (val (mn:int32)) (tr:tls_ev list)`)) in
    let ne = fnd "ne" (fun c -> c = `~(tls13_handshake_gcc13_O2
                 (val (htype:int32)) = [])`) in
    let odd1 = fnd "odd1" (fun c -> c = `ODD (val (htype:int32) DIV 2)`) in
    let odd2 = fnd "odd2" (fun c -> c = `ODD (val (htype:int32) DIV 32)`) in
    let lt = fnd "lt" (fun c -> c = `val (mn:int32) <
                 LENGTH (tls13_handshake_gcc13_O2 (val (htype:int32)))`) in
    let nosh = MP (SPECL [`val (htype:int32)`; `val (mn:int32)`;
                          `tr:tls_ev list`; `st:tls_server_state`]
                         S2N_HFR_CH_NOSH)
       (CONJ ne (CONJ odd1 (CONJ odd2 (CONJ lt (CONJ prog (CONJ ord nx1))))))
         in
    let nosh_bl = MP (SPECL [`val (htype:int32)`; `val (mn:int32)`;
                             `tr:tls_ev list`; `st:tls_server_state`]
                            S2N_HFR_CH_NOSH_BL)
       (CONJ ne (CONJ odd1 (CONJ odd2 (CONJ lt (CONJ prog (CONJ ord nx1))))))
         in
    (hfr_rewrite_with [nfin0; nosh; nosh_bl]) (asl,w);;

(* the low byte of the flags word, and its bits *)
let hfr_flags_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let zx = REWRITE_RULE geqs (SPECL [`conn:int64`; `s:armstate`]
      S2N_HFR_BYTES8_32) in
    (* qflags = word_zx cfl *)
    let bitfacts = filter (fun th -> match concl th with
        Comb(Const("~",_),Comb(Comb(Const("bit",_),_),q)) -> q = `qflags:byte`
      | _ -> false) (map snd asl) in
    let ths = map (fun th ->
      REWRITE_RULE [zx; BIT_WORD_ZX; DIMINDEX_8; ARITH_RULE `0 < 8 /\ 7 < 8
        /\ 2 < 8`]
        th) bitfacts in
    MAP_EVERY ASSUME_TAC (zx :: ths) (asl,w);;

(* the values of the ghosts that the library facts fix: read C s = v and    *)
(* read C s = g give g = v                                                  *)
let hfr_ghostvals_tac : tactic =
  fun (asl,w) ->
    let gh = filter (fun (_,th) -> hfr_is_ghost_eq th &&
                       not (is_abs (lhand (concl th))) &&
                       hfr_is_app "read" (lhand (concl th))) asl in
    let ths = mapfilter (fun (_,g) ->
      let c = concl g in
      let l = lhand c and v = rand c in
      let (_,f) = find (fun (_,t) -> let c' = concl t in
        is_eq c' && lhand c' = l && not (is_var (rand c')) &&
        not (is_abs (lhand c'))) asl in
      TRANS (SYM g) f) gh in
    MAP_EVERY ASSUME_TAC ths (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The blocks of the connection (connection, hashes, crypto parameters,      *)
(* configuration, handshake.io) as carved out of the model of the allocator, *)
(* their disjointness from the fixed regions and from each other.            *)
(* ------------------------------------------------------------------------- *)

let hfr_have tm tac : tactic = SUBGOAL_THEN tm ASSUME_TAC THENL [tac;
  ALL_TAC];;

let hfr_blocks_tac : tactic =
  hfr_have `ALL (nonoverlapping (word 0:int64,1)) regions`
    (FIRST_ASSUM(MP_TAC o check (fun th ->
       concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions`)) THEN
     MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN MATCH_ACCEPT_TAC S2N_HFR_W01) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `imp "malloc":int64`; `imp "free":int64`; `ea:int64`;
                `el:num`; `ev:num`; `sk:num`; `conn:int64`; `hs:int64`;
                `sec:int64`; `config:int64`; `iodata:int64`;
                `val(hsize:int32)`; `h:H`; `s:armstate`] S2N_HFR_CARVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* each block is apart from each region apart from all of the allocator's    *)
let hfr_block_fixed_tac : tactic =
  fun (asl,w) ->
    let is_ex c = hfr_is_app "EX" c &&
      (match c with Comb(Comb(Const("EX",_),f),l) -> l =
        `regions:(int64#num)list`
                                                  | _ -> false) in
    let exs = filter (fun (_,th) -> is_ex (concl th)) asl in
    let is_all c = match c with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l) ->
          l = `regions:(int64#num)list`
      | _ -> false in
    let alls = filter (fun (_,th) -> is_all (concl th)) asl in
    let ths = List.concat (map (fun (_,e) ->
      map (fun (_,a) -> MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ e a)) alls)
      exs) in
    MAP_EVERY ASSUME_TAC ths (asl,w);;

(* the pairwise facts of the blocks *)
let hfr_pairwise_tac : tactic =
  fun (asl,w) ->
    let pw = filter (fun (_,th) -> hfr_is_app "PAIRWISE" (concl th) &&
      (match concl th with
        Comb(Comb(Const("PAIRWISE",_),Const("nonoverlapping",_)),_) -> true | _
        -> false)) asl in
    let ths = List.concat (map (fun (_,th) ->
      CONJUNCTS (REWRITE_RULE [PAIRWISE; ALL] th)) pw) in
    MAP_EVERY ASSUME_TAC ths (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Disjointness of regions: through the containers (a sub-region of a block, *)
(* the smaller stack window, the first byte, the static suite). *)
(* ------------------------------------------------------------------------- *)

let hfr_stuffer_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let th = snd (find (fun (_,t) -> let c = concl t in
      match c with
        Comb(Comb(Const("ALL",_),Abs(_,b)),_) ->
          can (find_term (fun x -> hfr_is_app "s2n_int_stuffer" x)) b
      | _ -> false) asl) in
    let ths = CONJUNCTS (REWRITE_RULE (geqs @ [ALL])
                (CONV_RULE (DEPTH_CONV BETA_CONV) th)) in
    let ths' = map (fun t -> REWRITE_RULE geqs (hsl_norm_stuffer_rule t)) ths
      in
    MAP_EVERY ASSUME_TAC (List.concat (map CONJUNCTS ths')) (asl,w);;

let S2N_HFR_SAMEBASE = prove
 (`!(z:int64) m i n j.
     (m + i <= n /\ n + j <= m + 2 EXP 64 \/
      n + j <= m /\ m + i <= n + 2 EXP 64)
     ==> nonoverlapping (word_add z (word m),i) (word_add z (word n),j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_64_OFFSET_BOTH THEN ASM_REWRITE_TAC[]);;

let S2N_HFR_SAMEBASE0 = prove
 (`!(z:int64) i n j.
     (i <= n /\ n + j <= 2 EXP 64 \/
      n + j <= 0 /\ i <= n + 2 EXP 64)
     ==> nonoverlapping (z,i) (word_add z (word n),j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`z:int64`; `0`; `i:num`; `n:num`; `j:num`] S2N_HFR_SAMEBASE)
    THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN ASM_REWRITE_TAC[]);;

let S2N_HFR_SAMEBASE0' = prove
 (`!(z:int64) i n j.
     (i <= n /\ n + j <= 2 EXP 64 \/
      n + j <= 0 /\ i <= n + 2 EXP 64)
     ==> nonoverlapping (word_add z (word n),j) (z,i)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC S2N_HFR_SAMEBASE0 THEN ASM_REWRITE_TAC[]);;

let S2N_HFR_ALL_EMPTY = prove
 (`!(b:int64) (l:(int64#num)list). ALL (nonoverlapping (b,0)) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
  REWRITE_TAC[]);;

(* a window in the middle of the stack window, and a table of the data *)
let S2N_HFR_SUB_SUB = prove
 (`!x:int64 a b. word_sub (word_sub x (word a)) (word b) =
                 word_sub x (word (a + b))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_HFR_MIDWIN = prove
 (`!(sp:int64) sk n d k. k <= d /\ d <= sk + n /\ sk + n <= val sp
     ==> contained (word_sub sp (word d),k)
                   (word_sub sp (word (sk + n)),sk + n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word d)) (word_sub sp (word (sk + n))):int64
    = word_sub (word (sk + n)) (word d)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sub (word (sk + n)) (word d):int64 = word ((sk + n) - d)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`sk + n`; `d:num`] (INST_TYPE [`:64`,`:N`] WORD_SUB)) THEN
    SUBGOAL_THEN `d <= sk + n` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `((sk + n) - d) MOD 2 EXP 64 = (sk + n) - d` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_HFR_MIDWIN2 = prove
 (`!(sp:int64) N d k. k <= d /\ d <= N
     ==> contained (word_sub sp (word d),k) (word_sub sp (word N),N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `(N - d) + i` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word ((N - d) + i):int64 =
                word_add (word_sub (word N) (word d)) (word i)` SUBST1_TAC
                  THENL
   [MP_TAC(SPECL [`N:num`; `d:num`] (INST_TYPE [`:64`,`:N`] WORD_SUB)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[WORD_ADD];
    CONV_TAC WORD_RULE]);;

let S2N_HFR_CONT_PCDATA = prove
 (`!pc a b m n. b <= a /\ a + m <= b + n /\ n < 2 EXP 64
     ==> contained (word (pc + a):int64,m) (word (pc + b):int64,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word (pc + a)) (word (pc + b)):int64 = word (a - b)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`pc + a`; `pc + b`] (INST_TYPE [`:64`,`:N`] WORD_SUB)) THEN
    SUBGOAL_THEN `pc + b <= pc + a` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(pc + a) - (pc + b) = a - b`
      (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(a - b) MOD 2 EXP 64 = a - b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let hfr_win_small = `(word_sub stackpointer (word (sk + 2080)),sk +
  2080):int64#num`;;

let hfr_win_big = `(word_sub stackpointer (word (sk + n)),sk + n):int64#num`;;

let hfr_w01 = `(word 0:int64,1)`;;

let hfr_ksw = `(word_sub (word_sub stackpointer (word 32)) (word
  32),32):int64#num`;;

let hfr_w4096 = `(word 0:int64,4096)`;;

let hfr_data = `(word (pc + 1016080),205832):int64#num`;;

let hfr_cs104 = `(cs:int64,104)`;;

let hfr_cs_prf = `(word_add (cs:int64) (word 96),4)`;;

let hfr_ra24 = `(ra:int64,24)`;;

let hfr_ciph104 = `(ciph:int64,104)`;;

let hfr_iodata_hwm = `(iodata:int64,val(hwm:int32))`;;

let hfr_iodata_blk = `(iodata:int64,val(hsize:int32))`;;

let hfr_blk_sz = [`conn:int64`, `4280`; `sec:int64`, `952`; `hs:int64`, `496`;
                  `config:int64`, `552`; `cs:int64`, `104`; `ra:int64`, `24`;
                  `ciph:int64`, `104`];;

(* the blocks of the AFTER proofs that are not carved: base and size *)
let hfr_blk_extra : (term * term) list ref = ref [];;

let hfr_blk_inst = subst [`val(hsize:int32)`,`hsz:num`] hfr_blk_list;;

let hfr_split_base (r:term) =
  let (b,l) = dest_pair r in
  match b with
    Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),k))
      when is_numeral k -> (x, true)
  | _ -> (b, false);;

(* arithmetic of offsets and lengths, with the bound of a digest size *)
let hfr_nov_arith : tactic =
  FIRST [ARITH_TAC;
         (FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
            `EL (val (alg:int32)) s2n_hmac_digest_sizes_gcc13_O2 <= 48`)) THEN
          ARITH_TAC)];;

(* regions at offsets of the same base *)
let hfr_samebase : tactic =
  fun (asl,w) ->
    let (f,b) = dest_comb w in
    let a = rand f in
    let (xa,oa) = hfr_split_base a and (xb,ob) = hfr_split_base b in
    if not (xa = xb) then failwith "hfr_samebase" else
    (if oa && ob then MATCH_MP_TAC S2N_HFR_SAMEBASE THEN hfr_nov_arith
     else if (not oa) && ob then MATCH_MP_TAC S2N_HFR_SAMEBASE0 THEN
       hfr_nov_arith
     else if oa && (not ob) then MATCH_MP_TAC S2N_HFR_SAMEBASE0' THEN
       hfr_nov_arith
     else failwith "hfr_samebase") (asl,w);;

(* the container of a region and the tactic for the containment *)
let hfr_cont_leaf : tactic =
  FIRST [MATCH_ACCEPT_TAC CONTAINED_REFL;
         FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THEN
           FIRST [ARITH_TAC;
                  (FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
                    `EL (val (alg:int32)) s2n_hmac_digest_sizes_gcc13_O2 <=
                      48`))
                   THEN ARITH_TAC)];
         MATCH_MP_TAC S2N_HFR_CONT_PREFIX THEN
           FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];;

let hfr_container (a:term) : (term * tactic) =
  if a = hfr_win_small then
    (hfr_win_big,
     MATCH_MP_TAC S2N_HFR_SUBWIN THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
  else if a = hfr_w01 then
    (hfr_w4096, MATCH_MP_TAC S2N_HFR_CONT_PREFIX THEN ARITH_TAC)
  else if a = hfr_cs_prf then
    (hfr_data,
     MATCH_MP_TAC CONTAINED_TRANS THEN
     MAP_EVERY EXISTS_TAC [`cs:int64`; `104`] THEN CONJ_TAC THENL
      [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THEN ARITH_TAC;
       FIRST_ASSUM ACCEPT_TAC])
  else if (match a with
       Comb(Comb(Const(",",_),Comb(Comb(Const("word_sub",_),spv),
             Comb(Const("word",_),d))),_) -> spv = `sp:int64` && is_numeral d
     | _ -> false) then
    (`(word_sub sp (word (sk + 1888)),sk + 1888):int64#num`,
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_ksw then
    (hfr_win_big,
     REWRITE_TAC[S2N_HFR_SUB_SUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN THEN REPEAT CONJ_TAC THENL
      [ARITH_TAC;
       FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `2080 <= n`)) THEN
       ARITH_TAC;
       FIRST_ASSUM ACCEPT_TAC])
  else if a <> hfr_data && (match a with
       Comb(Comb(Const(",",_),Comb(Const("word",_),
         Comb(Comb(Const("+",_),pcv),c))),_) -> pcv = `pc:num` && is_numeral c
     | _ -> false) then
    (hfr_data,
     MATCH_MP_TAC S2N_HFR_CONT_PCDATA THEN REPEAT CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_iodata_hwm then (hfr_iodata_blk, hfr_cont_leaf)
  else if a = hfr_cs104 || a = hfr_ra24 || a = hfr_ciph104 then
    (hfr_data, FIRST_ASSUM ACCEPT_TAC)
  else
    let (b,l) = dest_pair a in
    let base = (match b with
        Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),k))
          when is_numeral k -> x
      | _ -> b) in
    (try
      let sz = (try assoc base hfr_blk_sz
                with Failure _ -> assoc base !hfr_blk_extra) in
      (mk_pair(base,sz), hfr_cont_leaf)
     with Failure _ -> (a, MATCH_ACCEPT_TAC CONTAINED_REFL));;

let rec hfr_nov_close : tactic =
  fun (asl,w) ->
    let (f,b) = dest_comb w in
    let a = rand f in
    (FIRST
      [FIRST_ASSUM ACCEPT_TAC;
       (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
       (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC);
       hfr_samebase;
       (fun g ->
          let (ca,ta) = hfr_container a and (cb,tb) = hfr_container b in
          if ca = a && cb = b then failwith "hfr_nov_close" else
          let (ba,la) = dest_pair ca and (bb,lb) = dest_pair cb in
          (MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
           MAP_EVERY EXISTS_TAC [ba; la; bb; lb] THEN
           REPEAT CONJ_TAC THENL
            [FIRST [FIRST_ASSUM ACCEPT_TAC;
                    (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                     FIRST_ASSUM ACCEPT_TAC);
                    hfr_nov_close];
             ta; tb]) g)]) (asl,w);;

let S2N_HFR_ALL_CONT = prove
 (`!(b:int64) (n:num) (a:int64) (m:num) (l:(int64#num)list).
     contained (a,m) (b,n) /\ ALL (nonoverlapping (b,n)) l
     ==> ALL (nonoverlapping (a,m)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (nonoverlapping (b:int64,n:num)) l` THEN
  MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN ASM_REWRITE_TAC[]);;

let rec hfr_all_carves_for (a:term) : tactic =
  let (ba,la) = dest_pair a in
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (if la = `0` then MATCH_ACCEPT_TAC S2N_HFR_ALL_EMPTY else NO_TAC);
    (MP_TAC(SPECL [hfr_blk_inst; `regions:(int64#num)list`; ba; la]
             S2N_HSEE_CARVES_APART) THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (fun g ->
       let (cb,tb) = hfr_container a in
       if cb = a then failwith "hfr_all_carves_for" else
       let (bb,lb) = dest_pair cb in
       (MATCH_MP_TAC S2N_HFR_ALL_CONT THEN
        MAP_EVERY EXISTS_TAC [bb; lb] THEN CONJ_TAC THENL
         [tb; hfr_all_carves_for cb]) g)];;

let hfr_all_carves_close : tactic =
  fun (asl,w) ->
    let (f,l) = dest_comb w in
    let a = rand (rand f) in
    hfr_all_carves_for a (asl,w);;

let hfr_nov_one : tactic =
  fun (asl,w) ->
    if hfr_is_app "ALL" w then hfr_all_carves_close (asl,w)
    else hfr_nov_close (asl,w);;

(* the goals ALL (nonoverlapping x) l, ALLPAIRS, and the lists of regions *)
let hfr_nov_all : tactic =
  REWRITE_TAC[ALL; ALLPAIRS; ALL_APPEND; MAP; s2n_tls13_secret_slot_gcc13_O2;
              VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT CONJ_TAC THEN hfr_nov_one;;

(* the same, leaving the goals that fail *)
let hfr_nov_all_dbg : tactic =
  REWRITE_TAC[ALL; ALLPAIRS; ALL_APPEND; MAP; s2n_tls13_secret_slot_gcc13_O2;
              VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT CONJ_TAC THEN (hfr_nov_one ORELSE ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Closers of the simple conjuncts of the entry goal.                        *)
(* ------------------------------------------------------------------------- *)

let hfr_mp_asm tm : tactic =
  FIRST_ASSUM (fun th -> if concl th = tm then MP_TAC th else NO_TAC);;

let hfr_vbsp : tactic =
  MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND_64);;

(* rewrite with the assumptions that have the given conclusions *)
let hfr_rw (tms:term list) : tactic =
  fun (asl,w) ->
    REWRITE_TAC (map (fun tm ->
      snd (find (fun (_,t) -> concl t = tm) asl)) tms) (asl,w);;

let hfr_cl_stack_arith : tactic =
  hfr_vbsp THEN hfr_mp_asm `sk + n <= val (stackpointer:int64)` THEN
  hfr_mp_asm `2080 <= n` THEN ARITH_TAC;;

let hfr_cl_mn32 : tactic =
  hfr_mp_asm `val (mn:int32) < 30` THEN ARITH_TAC;;

(* word_zx of the flags word is the byte of flags *)
let hfr_cl_zx : tactic =
  FIRST_ASSUM(fun th ->
    if concl th = `qflags:byte = word_zx (cfl:int32)` then ACCEPT_TAC (SYM th)
    else NO_TAC);;

let hfr_cl_nobit8 : tactic =
  ASM_REWRITE_TAC[];;

(* the managed send io flags are clear: the antecedent is false *)
let hfr_cl_sctx : tactic =
  DISCH_THEN(fun th -> FIRST_ASSUM(fun a ->
    if concl a = `~bit 0 (cfl:int32)` then
      MP_TAC(CONJUNCT1 th) THEN MP_TAC a THEN CONV_TAC TAUT else NO_TAC));;

(* the connection pointer plus an offset is not NULL *)
let S2N_HFR_ADD_NZ = prove
 (`!(c:int64) k. 0 < val c /\ val c + k < 2 EXP 64
                 ==> ~(word_add c (word k) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val (c:int64) + k) MOD 2 EXP 64 = val c + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* More derived facts: the hash functions of the suite, the labels, the      *)
(* state of the handshake.io stuffer.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_PRF_VAL = prove
 (`!(a:int32) c. a = word (tls_suite_prf c)
                 ==> (val a = 4 \/ val a = 5) /\ val a = tls_suite_prf c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[tls_suite_prf] THEN
  COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HFR_HL = prove
 (`!HL a. (a = 4 \/ a = 5) /\ s2n_hash_sizes_law HL
          ==> HL a = EL a s2n_hash_digest_sizes_gcc13_O2 /\
              EL a s2n_hmac_digest_sizes_gcc13_O2 <= 48`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST_ALL_TAC) MP_TAC) THEN
  REWRITE_TAC[s2n_hash_sizes_law; s2n_hash_digest_sizes_gcc13_O2;
              s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let hfr_misc_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_misc: no assumption " ^ name) in
    let geqs = hfr_geqs asl in
    (* the hash function of the primitives *)
    let ph = prove(`P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps
                    ==> tls_p_H P = (H:tls_hashf)`,
                   DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[s2n_prims_of;
                     tls_p_H]) in
    let ph' = MP ph (fnd "P" (fun c -> c = `P = s2n_prims_of H SEAL OPEN pub pt
      dh ptv SIGN dps`)) in
    (* alg = word (tls_suite_prf cst) *)
    let algf = fnd "alg" (fun c -> c = `alg = word (tls_suite_prf cst):int32`)
      in
    let pv = CONJUNCTS (MATCH_MP S2N_HFR_PRF_VAL algf) in
    let hl = CONJUNCTS (MATCH_MP S2N_HFR_HL
               (CONJ (el 0 pv) (fnd "law" (fun c -> c = `s2n_hash_sizes_law
                 HL`)))) in
    (* the labels *)
    let labels = CONJUNCTS (MP (SPECL [`pc:num`; `imp:string->int64`;
      `hs12:num`;
                                       `sm12:num`; `s:armstate`]
                                         S2N_HFR_LABELS)
       (CONJ (fnd "loaded" (fun c -> c = `aligned_bytes_loaded s (word pc)
         s2n_tls_libs2n_gcc13_O2_mc`))
             (fnd "env" (fun c -> c = `s2n_srv_env pc imp hs12 sm12 s`)))) in
    let labfacts = List.concat (map (fun th ->
      CONJUNCTS (CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
        (REWRITE_RULE [GSYM ADD_ASSOC] (REWRITE_RULE [GSYM WORD_ADD]
          (CONV_RULE (DEPTH_CONV LENGTH_CONV)
            (REWRITE_RULE [s2n_tls13_label_gcc13_O2] th)))))) labels) in
    MAP_EVERY ASSUME_TAC (ph' :: pv @ hl @ labels @ labfacts) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the hash, block and callback conjuncts.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_HL_LT = prove
 (`!HL a. s2n_hash_sizes_law HL /\ 1 <= a /\ a <= 7 ==> HL a < 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_sizes_law] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HFR_BSS_LEN = prove
 (`!P cfg (ss:byte list) (tr:tls_ev list) st (H:num->byte list->byte list)
    HL a (wc:int32).
     tls_srv_trace P cfg ss tr st /\ s2n_hfr_hlaw H HL /\
     s2n_hash_sizes_law HL /\ 1 <= a /\ a <= 7 /\ tls_p_H P = H
     ==> LENGTH (tls_transcript (H a) (tls_ev_msgs tr)) + val wc < 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `st:tls_server_state`;
                `(H:num->byte list->byte list) a`; `(HL:num->num) a`]
         S2N_HFR_TRANSCRIPT_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `s2n_hfr_hlaw H HL` THEN REWRITE_TAC[s2n_hfr_hlaw] THEN
      DISCH_THEN(MP_TAC o SPEC `a:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_TAC THEN ACCEPT_TAC(SPEC_ALL th));
      MATCH_MP_TAC S2N_HFR_HL_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_HFR_BSS_UPD = prove
 (`!(H:byte list->byte list) (ms:(byte list)list) (m:byte list).
     ~(tls_hello_retry_request m)
     ==> APPEND (if ~(ms = []) then tls_transcript H ms else []) m =
         tls_transcript H (APPEND ms [m])`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_HFR_TRANSCRIPT_APPEND] THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THEN
  ASM_REWRITE_TAC[S2N_HFR_TRANSCRIPT_NIL]);;

let S2N_HFR_BSS_EQ = prove
 (`!(alg:int32) (prf:num) (ms:(byte list)list) (TR:num->byte list).
     val alg = prf /\ (ms = [] ==> !a. TR a = [])
     ==> (\a. if a = prf then TR a else []) =
         (\a. if a = val alg /\ ~(ms = []) then TR a else [])`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:num` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THENL
   [SUBGOAL_THEN `!a. (TR:num->byte list) a = []`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COND_ID];
    ASM_REWRITE_TAC[]]);;

let S2N_HFR_NZ_CONT = prove
 (`!(c:int64) k (d:int64) (l:num).
     contained (c,k) (d,l) /\ 0 < k /\ nonoverlapping (word 0:int64,1) (d,l)
     ==> ~(c = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `contained (word 0:int64,k) (d:int64,l:num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word 0:int64,1) (d:int64,l:num)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`word 0:int64`; `k:num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HFR_CONT_PREFIX THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word 0:int64,1) (word 0:int64,1)` MP_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`word 0:int64`; `1`; `d:int64`; `l:num`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[nonoverlapping; NONOVERLAPPING_MODULO_REFL] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* More derived facts (the bounds of the blocks, handshake.io, the hash      *)
(* updates) and the closers of the hash, block and callback conjuncts.       *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_VIEW_TRACE = prove
 (`!P cfg ss tr ri ro R rest S u st part.
     tls_view_mid P cfg ss tr ri ro R rest S u st part
     ==> tls_srv_trace P cfg ss tr st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HFR_ALL_TRUE = prove
 (`!l:A list. ALL (\x. T) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL]);;

let hfr_bounds_tm =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `\(a:int64,n:num). val a + n <= 2 EXP 64`), hfr_blk_inst);;

(* the bounds of the blocks, the state of handshake.io, the updated hashes *)
let hfr_more_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_more: no assumption " ^ name) in
    let bnd = CONJUNCTS (CONV_RULE (DEPTH_CONV GEN_BETA_CONV)
      (REWRITE_RULE [ALL] (fnd "bounds" (fun c -> c = hfr_bounds_tm)))) in
    let io = CONJUNCTS (REWRITE_RULE (geqs @ [LET_DEF; LET_END_DEF])
      (REWRITE_RULE [s2n_srv_io_sending] (fnd "io" (hfr_is_app
        "s2n_srv_io_sending")))) in
    let vt = MATCH_MP S2N_HFR_VIEW_TRACE (fnd "view" (hfr_is_app
      "tls_view_mid")) in
    MAP_EVERY ASSUME_TAC (vt :: bnd @ io) (asl,w);;

(* the hash state of the suite is the one updated *)
let hfr_upd_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_upd: no assumption " ^ name) in
    let rqf = REWRITE_RULE geqs
      (fnd "rq" (fun c -> c = `ALL (\a. ~(read (memory :> bytes8
         (word_add conn (word (1920 + a)))) s = word 0) <=>
         a = tls_suite_prf cst) [1; 2; 3; 4; 5; 6; 7]`)) in
    let pvf = fnd "prf" (fun c -> c = `val (alg:int32) = tls_suite_prf cst`) in
    let p45 = fnd "prf45" (fun c -> c = `val (alg:int32) = 4 \/ val alg = 5`)
      in
    let p45' = REWRITE_RULE [pvf] p45 in
    let upd = MATCH_MP (SPECL [`rq:num->byte`; `tls_suite_prf cst`;
                               `val (alg:int32)`] S2N_HFR_HASH_UPDATED)
                (CONJ p45' rqf) in
    MAP_EVERY ASSUME_TAC [EQ_MP (SYM upd) pvf] (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Closers of the hash, block and callback conjuncts.                        *)
(* ------------------------------------------------------------------------- *)

let hfr_cl_version : tactic =
  REWRITE_TAC[s2n_connection_protocol_version_gcc13_O2] THEN
  hfr_rw [`actual = word 34:byte`] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let hfr_cl_nz : tactic =
  MATCH_MP_TAC S2N_HFR_ADD_NZ THEN CONJ_TAC THENL
   [hfr_mp_asm `~(conn:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
    ARITH_TAC;
    hfr_mp_asm `val (conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC];;

(* the length of the transcript of the trace plus the cursor fits *)
let hfr_cl_len_pos : tactic =
  W(fun (asl,w) ->
    let t = find_term (fun x -> match x with
        Comb(Comb(Const("tls_transcript",_),_),_) -> true | _ -> false) w in
    let k = rand (rand (rator t)) in
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                  `tr:tls_ev list`; `st:tls_server_state`;
                  `H:num->byte list->byte list`; `HL:num->num`; k;
                  `wc:int32`] S2N_HFR_BSS_LEN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
      DISCH_THEN ACCEPT_TAC]);;

let hfr_cl_len : tactic =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THEN
  (COND_CASES_TAC THENL
   [hfr_cl_len_pos;
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32; LENGTH] THEN ARITH_TAC]);;

(* the hash state absorbed the message *)
let hfr_cl_bss58 : tactic =
  ASM_CASES_TAC `tls_ev_msgs (tr:tls_ev list) = []` THEN
  ASM_REWRITE_TAC[S2N_HFR_TRANSCRIPT_NIL];;

let hfr_cl_bss34 : tactic =
  hfr_rw [`s2n_conn_hash_updated_gcc13_O2 (rq:num->byte) (val (alg:int32))`]
    THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
  MATCH_MP_TAC S2N_HFR_BSS_UPD THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_HFR_BSS_EQ2 = prove
 (`!(H:tls_hashf) (alg:int32) (prf:num) (ms:(byte list)list).
     val alg = prf
     ==> (\a. if a = prf then tls_transcript (H a) ms else []) =
         (\a. if a = val alg /\ ~(ms = []) then tls_transcript (H a) ms
              else [])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `a:num` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THEN
  ASM_REWRITE_TAC[S2N_HFR_TRANSCRIPT_NIL; COND_ID]);;

let hfr_cl_hashes : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_cl_hashes: no assumption " ^ name) in
    let n313 = fnd "hashes" (fun c -> hfr_is_app
      "s2n_handshake_hashes_gcc13_O2" c &&
        can (find_term (fun x -> hfr_is_app "s2n_absorbed" x)) c) in
    let ph = fnd "ph" (fun c -> c = `tls_p_H P = (H:tls_hashf)`) in
    let pvf = fnd "prf" (fun c -> c = `val (alg:int32) = tls_suite_prf cst`) in
    let n' = REWRITE_RULE [S2N_ABSORBED_RECV; ph] n313 in
    let eq = MP (SPECL [`H:tls_hashf`; `alg:int32`; `tls_suite_prf cst`;
                        `tls_ev_msgs (tr:tls_ev list)`] S2N_HFR_BSS_EQ2) pvf in
    FIRST [ACCEPT_TAC (REWRITE_RULE [eq; ETA_AX] n');
           REWRITE_TAC[pvf] THEN ACCEPT_TAC (REWRITE_RULE [ETA_AX] n')]
      (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The suite of the client's Finished: the stored suite is that of the       *)
(* ServerHello of the trace, and a known one.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_CHOICE = prove
 (`!cfg (ms:(byte list)list) (cs:int16) (g:int16) (sg:int16)
    (l:tls_cert list).
     EX (\cert. s2n_rel_choice cfg ms cs g cert sg) l /\ ~(ms = [])
     ==> tls_suite_known cs /\
         (!sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = cs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `cert:tls_cert` (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))
    ASSUME_TAC) THEN
  REWRITE_TAC[s2n_rel_choice] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tls_suite_legal cfg ch cs` THEN
  REWRITE_TAC[tls_suite_legal] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HFR_MS_SUITE = prove
 (`!(ms:(byte list)list) (m:byte list) (cs:int16).
     tls_sent_sh ms /\ tls_nonhello_msg m /\
     (!sh. tls_ms_sh (APPEND ms [m]) = SOME sh ==> tls_sh_suite sh = cs)
     ==> tls_ms_suite ms = cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_sent_sh ms` THEN REWRITE_TAC[tls_sent_sh] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sh:tls_server_hello`) THEN
  ASM_SIMP_TAC[TLS_MS_SH_APPEND] THEN
  REWRITE_TAC[tls_ms_suite] THEN ASM_REWRITE_TAC[tls_opt_suite]);;

let S2N_HFR_NONHELLO_CF = prove
 (`!m:byte list. ~(m = []) /\ HD m = word 20 ==> tls_nonhello_msg m`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_nonhello_msg; tls_msg_client_hello; tls_msg_server_hello]
    THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HFR_HL2 = prove
 (`!(alg:int32) (c:int16).
     val alg = tls_suite_prf c
     ==> tls_suite_hl c = EL (val alg) s2n_hmac_digest_sizes_gcc13_O2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_suite_hl; s2n_hmac_digest_sizes_gcc13_O2] THEN
  UNDISCH_TAC `val (alg:int32) = tls_suite_prf c` THEN
  REWRITE_TAC[tls_suite_prf] THEN COND_CASES_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* the suite of the trace: the stored one *)
let hfr_cf_suite_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_cf_suite: no assumption " ^ name) in
    let ch = fnd "choice" (fun c -> hfr_is_app "EX" c &&
               can (find_term (fun x -> hfr_is_app "s2n_rel_choice" x)) c) in
    let ne = SPECL [`tr:tls_ev list`; `m:byte list`] S2N_HFR_MSGS_NE in
    let chs = CONJUNCTS (MATCH_MP S2N_HFR_CHOICE (CONJ ch ne)) in
    let known = el 0 chs
    and shs = REWRITE_RULE [TLS_EV_MSGS_APPEND_MSG] (el 1 chs) in
    let sent = fnd "sent" (fun c -> c = `tls_sent_sh (tls_ev_msgs (tr:tls_ev
      list))`) in
    let mne = fnd "m" (fun c -> c = `~(m:byte list = [])`) in
    let hd20 = fnd "hd20" (fun c -> c = `HD (m:byte list) = word 20:byte`) in
    let nh = MP (SPEC `m:byte list` S2N_HFR_NONHELLO_CF) (CONJ mne hd20) in
    let msuite = MATCH_MP S2N_HFR_MS_SUITE (CONJ sent (CONJ nh shs)) in
    let pvf = fnd "prf" (fun c -> c = `val (alg:int32) = tls_suite_prf cst`) in
    let hl2 = MATCH_MP S2N_HFR_HL2 pvf in
    (hfr_rewrite_with [msuite; hl2] THEN MAP_EVERY ASSUME_TAC [known])
      (asl,w);;

(* the secrets of the slots (CF: the client's application secret) *)
let hfr_slot_conv =
  REWRITE_CONV[ALL; VAL_WORD; DIMINDEX_32; s2n_tls13_secret_slot_gcc13_O2]
    THENC
  DEPTH_CONV GEN_BETA_CONV THENC DEPTH_CONV NUM_RED_CONV THENC
  REWRITE_CONV[];;

let hfr_secrets_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_secrets: no assumption " ^ name) in
    let sf = fnd "secrets" (hfr_is_app "s2n_rel_secrets") in
    let ph = fnd "ph" (fun c -> c = `tls_p_H P = (H:tls_hashf)`) in
    let nfin1 = fnd "nfin" (fun c -> c = `tls_nfin (tls_ev_msgs (tr:tls_ev
      list)) = 1`) in
    let msuite = fnd "msuite" (fun c -> c = `tls_ms_suite (tls_ev_msgs
      (tr:tls_ev list)) = cst`) in
    let hl2 = fnd "hl2" (fun c -> c = `tls_suite_hl cst = EL (val (alg:int32))
      s2n_hmac_digest_sizes_gcc13_O2`) in
    let th = REWRITE_RULE [s2n_rel_secrets; LET_DEF; LET_END_DEF; ph; nfin1;
      msuite; hl2;
                           s2n_tls13_secret_slot_gcc13_O2]
               sf in
    let th' = CONV_RULE (DEPTH_CONV NUM_RED_CONV) (hfr_simp_rule th) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th') (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Closers of the remaining simple conjuncts and the dispatcher.             *)
(* ------------------------------------------------------------------------- *)

(* the corrected contract of the secret callbacks, from the theorem *)
let S2N_HFR_XCONTRACT = prove
 (`!pc regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk
    tga msf mmf tlsb ea el ev fr frl.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\ memmove_contract mmf ea el ev
     ==> s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align
           heap_repr live alloc free fm ff sk tga msf mmf tlsb ea el ev
           fr frl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_call_secret_callbacks_xcontract_gcc13_O2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPEC_ALL
    S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* the suite struct is not NULL (it is in the data of the image) *)
let hfr_cl_cs : tactic =
  MATCH_MP_TAC S2N_HFR_NZ_CONT THEN
  MAP_EVERY EXISTS_TAC [`104`; `word (pc + 1016080):int64`; `205832`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC;
    MATCH_MP_TAC S2N_HFR_W01 THEN FIRST_ASSUM ACCEPT_TAC];;

let hfr_cl_est : tactic =
  FIRST [hfr_mp_asm `val (est:int32) = 3` THEN ARITH_TAC;
         hfr_mp_asm `val (est:int32) = 0` THEN ARITH_TAC];;

let hfr_cl_stype : tactic =
  hfr_rw [`sm = word 2:int32`] THEN
  FIRST
   [hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 13`; `val (eds:int32) = 2`];
    hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 0`; `val (eds:int32) = 2`]] THEN
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[];;

let hfr_cl_fips : tactic =
  hfr_rw [`fips = word 0:byte`] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];;

let hfr_cl_xcontract : tactic =
  MATCH_MP_TAC S2N_HFR_XCONTRACT THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let hfr_cl_conj : tactic =
  DISCH_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         CONV_TAC hfr_slot_conv THEN FIRST_ASSUM ACCEPT_TAC];;

let hfr_cl_lambda : tactic =
  fun (asl,w) ->
    (REWRITE_TAC (hfr_geqs asl) THEN
     REWRITE_TAC[ALL; S2N_HFR_ALL_TRUE]) (asl,w);;

(* the contents of the live blocks: the ghost cont of the whole memory *)
let hfr_cl_cont : tactic =
  FIRST_ASSUM(fun th ->
    if concl th = `(\blk:int64#num. read (memory :> bytes blk) s) =
                   (cont:int64#num->num)` then
      REWRITE_TAC[GSYM th] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[S2N_HFR_ALL_TRUE]
    else NO_TAC);;

let hfr_cl_io : tactic =
  hfr_rw [`val (wc:int32) = LENGTH (m:byte list)`] THEN
  FIRST_ASSUM ACCEPT_TAC;;

let hfr_cl_ver : tactic = hfr_cl_version;;

(* ------------------------------------------------------------------------- *)
(* The dispatcher: the closer of a conjunct of the entry goal.               *)
(* ------------------------------------------------------------------------- *)

let hfr_entry_close_base : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
   [FIRST_ASSUM ACCEPT_TAC;
    REFL_TAC;
    hfr_cl_stack_arith;
    ARITH_TAC;
    hfr_cl_mn32;
    hfr_cl_zx;
    hfr_cl_sctx;
    hfr_cl_version;
    hfr_cl_nz;
    hfr_cl_len;
    hfr_cl_bss58;
    hfr_cl_bss34;
    hfr_cl_cs;
    hfr_cl_est;
    hfr_cl_stype;
    hfr_cl_fips;
    hfr_cl_xcontract;
    hfr_cl_hashes;
    hfr_cl_io;
    hfr_cl_lambda;
    hfr_cl_cont;
    hfr_cl_conj;
    hfr_rw [`scb = word 0:int64`];
    hfr_rw [`kcb = word 0:int64`];
    hfr_nov_all]);;

(* ------------------------------------------------------------------------- *)
(* Predicates of the bytes outside the frames are kept: the frames of the    *)
(* secrets update and of the advance of the message (the registers x18,      *)
(* x19, x20, x29, x30, sp and a list of regions), and of the key schedule *)
(* update (sp, x19, x29, x30 and the 32 bytes of its frame). *)
(* ------------------------------------------------------------------------- *)

let hfr_mk_regs_keep (regs:term) =
  let stm = subst [regs,`regs:((armstate,int64)component)list`]
   `!(a:int64) k (s:armstate) s'.
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE
        (regs:((armstate,int64)component)list)) s s'
      ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s` in
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,num)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  prove(stm,
   REPEAT GEN_TAC THEN
   MATCH_MP_TAC(MESON[]
    `(!s s'. (R:armstate->armstate->bool) s s' ==>
      read (c:(armstate,num)component) s' = read c s)
     ==> (R s s' ==> read c s' = read c s)`) THEN
   REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
   REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let hfr_mk_frame_bytes (regs:term) =
  let rk = hfr_mk_regs_keep regs in
  let stm = subst [regs,`regs:((armstate,int64)component)list`]
   `!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
      ALL (nonoverlapping (a,k)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE
        (regs:((armstate,int64)component)list) ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s` in
  prove(stm,
   REPEAT STRIP_TAC THEN
   REWRITE_TAC[GSYM SEQ_ASSOC] THEN
   MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                  subst [regs,`regs:((armstate,int64)component)list`]
                   `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                    MAYCHANGE (regs:((armstate,int64)component)list)`;
                  `MAYCHANGE (MAP (\r. memory :> bytes r)
                    (W:(int64#num)list))`]
                 S2N_HSL_SEQ_KEEP) THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL
      [MESON_TAC[rk];
       MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
       MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                     `s2:armstate`; `s3:armstate`]
               (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
       ASM_REWRITE_TAC[]];
     DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
     REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;

let S2N_HFR_FRAME_BYTES_R6 =
  hfr_mk_frame_bytes `[X18; X19; X20; X29; X30; SP]`;;

let S2N_HFR_FRAME_BYTES_R4 =
  hfr_mk_frame_bytes `[SP; X19; X29; X30]`;;

(* the equation read C s' = read C s for a component C apart from the frame *)
let hfr_region_of_cmp (cmp:term) : term * term =
  match cmp with
    Comb(Const("bytes64",_),a) -> (a,`8`)
  | Comb(Const("bytes32",_),a) -> (a,`4`)
  | Comb(Const("bytes16",_),a) -> (a,`2`)
  | Comb(Const("bytes8",_),a) -> (a,`1`)
  | Comb(Const("bytes",_),p) -> dest_pair p
  | Comb(Const("bytelist",_),p) -> dest_pair p
  | _ -> failwith "hfr_region_of_cmp";;

let hfr_is_mem_read (sv:term) (t:term) =
  match t with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),_)),x)
      -> x = sv
  | _ -> false;;

(* the list of regions of a frame fact *)
let hfr_frame_regions (fr:thm) : term =
  let c = concl fr in
  let (_,args) = strip_comb c in
  (* c = ((R1 ,, R2) ,, R3) s s' or (R1 ,, (R2 ,, R3)) s s' *)
  let rec last_seq t = match t with
      Comb(Comb(Const(",,",_),_),r) -> last_seq r
    | _ -> t in
  let seqt = rator (rator c) in
  let r3 = last_seq seqt in
  match r3 with
    Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),w)) -> w
  | Comb(Const("MAYCHANGE",_),l) when is_list l ->
      mk_list(map (fun comp -> rand (rand comp)) (dest_list l),`:int64#num`)
  | _ -> failwith "hfr_frame_regions";;

(* nested offsets of one base: word_add (word_add x (word a)) (word b) *)
let S2N_HFR_ADD_ADD = prove
 (`!(x:int64) a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word (a + b))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let hfr_addr_norm : conv =
  TRY_CONV(GEN_REWRITE_CONV DEPTH_CONV [S2N_HFR_ADD_ADD]) THENC
  TRY_CONV(DEPTH_CONV NUM_ADD_CONV) THENC
  TRY_CONV(GEN_REWRITE_CONV DEPTH_CONV [WORD_ADD_0]);;

(* the assumptions that the disjointness closers use *)
let hfr_nov_asl (asl:(string*thm) list) =
  filter (fun (_,th) ->
    match (try fst(dest_const(fst(strip_comb(concl th)))) with Failure _ -> "")
      with
      "nonoverlapping" | "contained" | "ALL" | "ALLPAIRS" | "EX" | "<=" | "<"
        -> true
    | _ -> false) asl;;

let hfr_agree_eq (flem:thm) (fr:thm) (asl:(string*thm) list) (rd:term) : thm =
  let sv' = rand rd in
  let compo = rand (rator rd) in
  let cmp = rand compo in
  let (a0,k) = hfr_region_of_cmp cmp in
  let an_th = hfr_addr_norm a0 in
  let a = rhs(concl an_th) in
  let w = hfr_frame_regions fr in
  let sv = (match concl fr with Comb(Comb(_,s),s') -> s | _ -> failwith
    "frame") in
  let nov = TAC_PROOF((hfr_nov_asl asl,
    mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k))), w)),
                      hfr_nov_all) in
  let nov0 = if a = a0 then nov else
    TAC_PROOF(([],
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k))), w)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov) in
  let inst = SPECL [w; a0; k; sv; sv'] flem in
  let inst' = REWRITE_RULE [MAP] inst in
  let agree = (try MP inst (CONJ nov0 fr)
               with Failure _ -> MP inst' (CONJ nov0 fr)) in
  let goal = mk_eq(rd, subst [sv,sv'] rd) in
  (* an address with reads of memory is rewritten by the unfolding of bytes64
     and the composition of components too: so are the agreement equations *)
  let agree1 = REWRITE_RULE[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE] agree in
  TAC_PROOF((asl,goal),
    REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; agree;
                REWRITE_RULE [READ_COMPONENT_COMPOSE] agree; agree1]);;

(* the frame fact between the two states of the frame (u0 and u1, or s and
   s' when the postcondition of a lift is shown) *)
let hfr_frame_states = ref (`u0:armstate`,`u1:armstate`);;

let hfr_find_frame (asl:(string*thm) list) : thm =
  let (su,sv) = !hfr_frame_states in
  snd (find (fun (_,th) ->
    try
      let c = concl th in
      let (f,b) = dest_comb c in
      let (g,a) = dest_comb f in
      a = su && b = sv &&
      fst(dest_const(fst(strip_comb g))) = ",,"
    with Failure _ -> false) asl);;

let hfr_debug = ref false;;

let hfr_keep_rw_tac (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let sv' = (match concl fr with Comb(Comb(_,_),s') -> s' | _ -> failwith
      "frame") in
    let reads = setify (find_terms (hfr_is_mem_read sv') w) in
    if !hfr_debug then Printf.printf "@@ keep: %d reads\n%!" (length reads);
    let eqs = map (fun r ->
      let t1 = Sys.time() in
      if !hfr_debug then Printf.printf "@@ keep read: %s\n%!" (string_of_term
        r);
      let e = hfr_agree_eq flem fr asl r in
      if !hfr_debug then Printf.printf "@@ keep read %.1fs\n%!" (Sys.time() -.
        t1);
      e) reads in
    GEN_REWRITE_TAC DEPTH_CONV eqs (asl,w);;

let hfr_keep_tac (flem:thm) : tactic =
  hfr_keep_rw_tac flem THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The bytes outside the frame of a callee with its window and regions ws.   *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_REGS_KEEP2 = hfr_mk_regs_keep `[X18; X30]`;;

let S2N_HFR_FRAME_BYTES_KS = prove
 (`!(W:(int64#num)list) (a:int64) k (b:int64) n (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\ nonoverlapping (a,k) (b,n) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
      MAYCHANGE [memory :> bytes(b,n)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                   MAYCHANGE [X18; X30]) ,,
                  MAYCHANGE [memory :> bytes(b:int64,n:num)]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_HSL_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                     `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                      MAYCHANGE [X18; X30]`;
                     `MAYCHANGE [memory :> bytes(b:int64,n:num)]`]
                    S2N_HSL_SEQ_KEEP) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MESON_TAC[S2N_HFR_REGS_KEEP2];
          MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC
            THEN
          MP_TAC(SPECL [`a:int64`; `k:num`; `[(b:int64,n:num)]`;
                        `s2:armstate`; `s3:armstate`]
                  (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
          REWRITE_TAC[MAP; ALL] THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;

(* the window and the regions ws of a frame (R ,, R2 ,, MAYCHANGE [window] ,,
   MAYCHANGE (MAP .. ws)) *)
let hfr_ks_frame_parts (fr:thm) : term * term =
  let c = concl fr in
  let seqt = rator (rator c) in
  let rec parts t = match t with
      Comb(Comb(Const(",,",_),_),r) -> parts r
    | _ -> t in
  (* the last two components: walk the right spine *)
  let rec spine t = match t with
      Comb(Comb(Const(",,",_),l),r) -> l :: spine r
    | _ -> [t] in
  let comps = spine seqt in
  let n = length comps in
  let wcomp = el (n - 1) comps and bcomp = el (n - 2) comps in
  let w = (match wcomp with
      Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),w)) -> w
    | _ -> failwith "hfr_ks_frame_parts: ws") in
  let bn = (match bcomp with
      Comb(Const("MAYCHANGE",_),l) when is_list l ->
        (match dest_list l with
           [comp] -> rand (rand comp)
         | _ -> failwith "hfr_ks_frame_parts: window")
    | _ -> failwith "hfr_ks_frame_parts: window") in
  (w, bn);;

let hfr_agree_eq_ks (flem:thm) (fr:thm) (asl:(string*thm) list) (rd:term) : thm
  =
  let sv' = rand rd in
  let compo = rand (rator rd) in
  let cmp = rand compo in
  let (a0,k) = hfr_region_of_cmp cmp in
  let an_th = hfr_addr_norm a0 in
  let a = rhs(concl an_th) in
  let (w,bn) = hfr_ks_frame_parts fr in
  let (b,n) = dest_pair bn in
  let sv = (match concl fr with Comb(Comb(_,s),s') -> s | _ -> failwith
    "frame") in
  let nova = hfr_nov_asl asl in
  let nov1 = TAC_PROOF((nova,
    mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k))), w)), hfr_nov_all) in
  let nov2 = TAC_PROOF((nova,
    mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k)), bn)), hfr_nov_close) in
  let conv_back g = if a = a0 then g else
    TAC_PROOF(([], rand(concl g) |> (fun _ -> failwith "x")), ALL_TAC) in
  ignore conv_back;
  let nov1' = if a = a0 then nov1 else
    TAC_PROOF(([],
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k))), w)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov1) in
  let nov2' = if a = a0 then nov2 else
    TAC_PROOF(([], mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k)), bn)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov2) in
  let inst = SPECL [w; a0; k; b; n; sv; sv'] flem in
  let agree = MP inst (CONJ nov1' (CONJ nov2' fr)) in
  let goal = mk_eq(rd, subst [sv,sv'] rd) in
  TAC_PROOF((asl,goal),
    REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; agree;
                REWRITE_RULE [READ_COMPONENT_COMPOSE] agree]);;

let hfr_keep_rw_ks_tac (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let sv' = (match concl fr with Comb(Comb(_,_),s') -> s' | _ -> failwith
      "frame") in
    let reads = setify (find_terms (hfr_is_mem_read sv') w) in
    let eqs = map (fun r -> hfr_agree_eq_ks flem fr asl r) reads in
    GEN_REWRITE_TAC DEPTH_CONV eqs (asl,w);;

(* the reads of the region of AWS-LC are left to the caller *)
let hfr_is_region_read (rd:term) =
  match rd with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
      Comb(Const("bytes",_),p))),_) ->
        (try fst(dest_pair p) = `ka:int64` with Failure _ -> false)
  | _ -> false;;

let hfr_keep_rw_ks_tac2 (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let sv' = (match concl fr with Comb(Comb(_,_),s') -> s' | _ -> failwith
      "frame") in
    let reads = filter (fun r -> not (hfr_is_region_read r))
                  (setify (find_terms (hfr_is_mem_read sv') w)) in
    let eqs = map (fun r -> hfr_agree_eq_ks flem fr asl r) reads in
    GEN_REWRITE_TAC DEPTH_CONV eqs (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The closers of the conjuncts about the key schedule: PA, the kept         *)
(* predicates.                                                               *)
(* ------------------------------------------------------------------------- *)

let hfr_cl_pa_refl : tactic = MATCH_ACCEPT_TAC S2N_HFR_PA_REFL;;

let hfr_cl_pa_tu : tactic =
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HFR_PA_TU THEN EXISTS_TAC `m1:num` THEN
  ASM_REWRITE_TAC[];;

let hfr_cl_pa_su : tactic =
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HFR_PA_SU THEN EXISTS_TAC `m1:num` THEN
  ASM_REWRITE_TAC[];;

(* the ALL over the keys in the state facts evaluated *)
let hfr_all_conv tm =
  match tm with
    Comb(Comb(Const("ALL",_),_),_)
      when can (find_term (fun x -> match x with
                  Comb(Comb(Const("read",_),_),_) -> true | _ -> false)) tm ->
        let th = hfr_slot_conv tm in
        if rhs(concl th) = tm then failwith "hfr_all_conv: no change" else th
  | _ -> failwith "hfr_all_conv";;

(* the ALL over the keys in the facts about the two states of the frame *)
let hfr_expand_all_tac : tactic =
  fun (asl,w) ->
    let su = `u0:armstate` and sv = `u1:armstate` in
    (CONV_TAC(DEPTH_CONV hfr_all_conv) THEN
     RULE_ASSUM_TAC(fun th ->
       if free_in su (concl th) || free_in sv (concl th)
       then CONV_RULE(DEPTH_CONV hfr_all_conv) th else th)) (asl,w);;

let hfr_cl_kept (flem:thm) : tactic =
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  hfr_expand_all_tac THEN hfr_keep_tac flem;;

(* the kept conjuncts stated for the frames of the first three steps:
   !s s'. J s /\ frame s s' ==> J s', with a conditional frame *)
let hfr_cl_kept2 (flem:thm) : tactic =
  hfr_rw [`sm = word 2:int32`] THEN
  TRY(FIRST
   [hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 13`];
    hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 0`]]) THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let (vs,_) = strip_forall w in
    (match vs with
       [_;_] -> MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`]
     | [_;_;_] -> MAP_EVERY X_GEN_TAC [`rr:int32`; `u0:armstate`;
                                       `u1:armstate`]
     | _ -> failwith "hfr_cl_kept2: variables") (asl,w)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  hfr_expand_all_tac THEN hfr_keep_tac flem;;

let hfr_cl_kept3 (flem:thm) : tactic =
  GEN_TAC THEN hfr_cl_kept flem;;

(* The repaired terms of the glue instance: the key schedule contract
   needs the handshake hashes struct apart from its window (nl) and from the
   regions that it writes (a pure conjunct of Ik), the empty ws for the
   message types without keys, and the postcondition Q with the region state
   at the call as a witness. *)

let hfr_hs496 = `(hs:int64,496)`;;

let hfr_nl2 is_cf =
  match hfr_nl is_cf with
    Comb(Comb(Const("APPEND",_),l),rest) ->
      mk_comb(mk_comb(`APPEND:(int64#num)list->
        (int64#num)list->(int64#num)list`,
                      mk_list(dest_list l @ [hfr_hs496],`:int64#num`)),
              rest)
  | _ -> failwith "hfr_nl2";;

let hfr_ws2 is_cf =
  if is_cf then hfr_ws true else `[]:(int64#num)list`;;

let hfr_ik2 is_cf =
  let ik0 = hfr_ik is_cf in
  if not is_cf then ik0 else
  let (sv,b) = dest_abs ik0 in
  let pure = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                             mk_comb(`nonoverlapping:int64#num->
                               int64#num->bool`,
                                     hfr_hs496)),
                     hfr_ws2 true) in
  mk_abs(sv, mk_conj(b,pure));;

let hfr_q2 is_cf =
  if not is_cf then hfr_q false else
  let (_,args) = hfr_ct true in
  let qQ = el 7 args in
  let (rv, qb1) = dest_abs qQ in
  let (sv2, qb) = dest_abs qb1 in
  let (_,(thn,els)) = dest_cond qb in
  let (_,(thn2,els2)) = dest_cond els in
  let mm = `mc:num` in
  let body = vsubst [mm,`mreg:num`] els2 in
  let pa = `s2n_hfr_pa (mdr:num->int64->num->byte list->bool) (mo:num->K)
              (ctx:num->int64) (mreg:num) (mc:num)` in
  mk_abs(rv,mk_abs(sv2,mk_exists(mm,mk_conj(pa,body))));;

(* ------------------------------------------------------------------------- *)
(* The contract of the key schedule for the lift, from a contract with the   *)
(* region at the call as a parameter.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_EVMONO = prove
 (`!(step:armstate->armstate->bool) P Q (s:armstate).
     eventually step P s /\ (!s'. P s' ==> Q s') ==> eventually step Q s`,
  MESON_TAC[EVENTUALLY_MONO]);;

let S2N_HFR_EVMONO2 = prove
 (`!(step:armstate->armstate->bool) P Q (s:armstate).
     eventually step P s ==> (!s'. P s' ==> Q s') ==> eventually step Q s`,
  MESON_TAC[EVENTUALLY_MONO]);;

let hfr_ev_mono_tac : tactic =
  FIRST_ASSUM(fun th ->
    if is_comb(concl th) && (try fst(dest_const(fst(strip_comb(concl th)))) =
         "eventually" with Failure _ -> false)
    then MATCH_MP_TAC (MATCH_MP S2N_HFR_EVMONO2 th) else NO_TAC);;

let S2N_HFR_CONTRACT_MONO2 = prove
 (`!f n pc conn (nl:(int64#num)list) (nl2:(int64#num)list)
    (ws:(int64#num)list)
    (Pm:armstate->bool) (Qm:int32->armstate->bool)
    (Pw:num->armstate->bool) (Qw:num->int32->armstate->bool)
    (Hh:num->bool) (ka:int64) (kl:num).
   (!sp. ALL (nonoverlapping (word_sub sp (word n),n)) nl2
         ==> ALL (nonoverlapping (word_sub sp (word n),n)) nl) /\
   (!m. Hh m ==> s2n_key_schedule_contract_gcc13_O2 f n pc conn nl ws
                   (Pw m) (Qw m)) /\
   (!s. Pm s ==> Hh (read (memory :> bytes(ka,kl)) s) /\
                 Pw (read (memory :> bytes(ka,kl)) s) s) /\
   (!sp s s' r.
      ALL (nonoverlapping (word_sub sp (word n),n)) nl2 /\ Pm s /\
      Qw (read (memory :> bytes(ka,kl)) s) r s' /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word n),n)] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) ws)) s s'
      ==> Qm r s')
   ==> s2n_key_schedule_contract_gcc13_O2 f n pc conn nl2 ws Pm Qm`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nl")
   (CONJUNCTS_THEN2 (LABEL_TAC "ctr")
     (CONJUNCTS_THEN2 (LABEL_TAC "pre") (LABEL_TAC "post")))) THEN
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`rt:int64`; `sp:int64`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "nv")) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(BETA_RULE th)) THEN
  USE_THEN "pre" (MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hh") (LABEL_TAC "pw")) THEN
  USE_THEN "ctr" (MP_TAC o SPEC `read (memory :> bytes(ka:int64,kl:num)) s`)
    THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  DISCH_THEN(MP_TAC o SPECL [`rt:int64`; `sp:int64`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "nl" (MP_TAC o SPEC `sp:int64`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN hfr_ev_mono_tac THEN
  X_GEN_TAC `s':armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "post" (MP_TAC o SPECL [`sp:int64`; `s:armstate`; `s':armstate`;
                                   `read W0 (s':armstate)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let S2N_HFR_ENS_CONV = prove
 (`!(P1:armstate->bool) Q1 (C1:armstate->armstate->bool) P2 Q2 C2.
     ensures arm P1 Q1 C1 /\
     (!s. P2 s ==> P1 s) /\
     (!s s'. P2 s /\ Q1 s' /\ C1 s s' ==> Q2 s') /\
     (!s s'. C1 s s' ==> C2 s s')
     ==> ensures arm P2 Q2 C2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e")
   (CONJUNCTS_THEN2 (LABEL_TAC "p")
     (CONJUNCTS_THEN2 (LABEL_TAC "q") (LABEL_TAC "c")))) THEN
  X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
  USE_THEN "e" (MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL
   [USE_THEN "p" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN hfr_ev_mono_tac THEN
  X_GEN_TAC `s':armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [USE_THEN "q" (MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    USE_THEN "c" (MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The cipher of the record algorithm of the suite of the connection is an   *)
(* object of the data of the image (static record algorithms: the pointers   *)
(* are relocations).                                                         *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_cipher_size");;

let hfr_ra_slots =
  map (fun p -> dest_small_numeral (fst(dest_pair p)))
      (dest_list(rhs(concl s2n_static_ras_gcc13_O2)));;

let S2N_HFR_RA_CIPHER_STMT =
 `!pc imp hs12 sm12 (s:armstate) (su:int64) (ra:int64) (ciph:int64).
    s2n_srv_env pc imp hs12 sm12 s /\
    EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2 /\
    read (memory :> bytes64 (word_add su
          (word s2n_cipher_suite__record_alg))) s = ra /\
    contained (ra,s2n_record_algorithm_size)
              (word(pc + libs2n_data),libs2n_data_size) /\
    nonoverlapping (word 0:int64,1)
                   (word(pc + libs2n_data),libs2n_data_size) /\
    read (memory :> bytes64 (word_add ra
          (word s2n_record_algorithm__cipher))) s = ciph
    ==> contained (ciph,s2n_cipher_size)
                  (word(pc + libs2n_data),libs2n_data_size)`;;

let hfr_ra_setup_tac =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_srv_env" (concl th) then
      MP_TAC(REWRITE_RULE[s2n_srv_env; s2n_lib_static; s2n_lib_init] th)
    else NO_TAC) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MAP_EVERY ASSUME_TAC
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at hfr_ra_slots) th)
    else NO_TAC);;

let hfr_pcnorm =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
  REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC];;

let S2N_HFR_NOT_CONT0 = prove
 (`!(b:int64) n m. 0 < m /\ contained (word 0:int64,m) (b,n) /\
                   nonoverlapping (word 0:int64,1) (b,n)
                   ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; CONTAINED] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th)))
    THEN
  REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`0`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let hfr_ra_choose : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_comb(concl th) &&
       (try fst(dest_const(fst(strip_comb(concl th)))) = "EX" with Failure _ ->
         false) &&
       can (find_term (fun t -> t = `s2n_static_suites_gcc13_O2`)) (concl th)
         &&
       can (find_term (fun t -> t = `su:int64`)) (concl th)
    then X_CHOOSE_THEN `t:num#num#num#num#num` STRIP_ASSUME_TAC
           (BETA_RULE(REWRITE_RULE[GSYM EX_MEM] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `su:int64 = word(pc + FST (t:num#num#num#num#num))`)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_comb(concl th) &&
       (try fst(dest_const(fst(strip_comb(concl th)))) = "ALL" with Failure _
         -> false) &&
       can (find_term (fun t -> t = `s2n_static_ras_gcc13_O2`)) (concl th)
    then MP_TAC (SPEC `t:num#num#num#num#num`
                   (BETA_RULE(REWRITE_RULE[GSYM ALL_MEM] th)))
    else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let th' = REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC] th in
    if concl th' = `read (memory :> bytes64 (word (pc + FST
      (t:num#num#num#num#num) + 48))) s = ra`
    then DISCH_THEN(fun d -> MP_TAC (REWRITE_RULE[th'] d)) else NO_TAC);;

let hfr_ra_case : tactic =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhand(concl th) = `ra:int64` with Failure _ -> false)) THEN
  RULE_ASSUM_TAC hfr_pcnorm THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    try rand(concl th) = `ciph:int64` with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  MATCH_MP_TAC S2N_HFR_CONT_PCDATA THEN CONV_TAC NUM_REDUCE_CONV;;

let hfr_ra_case0 : tactic =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhand(concl th) = `ra:int64` with Failure _ -> false)) THEN
  MP_TAC(SPECL [`word (pc + libs2n_data):int64`; `libs2n_data_size:num`;
                `s2n_record_algorithm_size:num`] S2N_HFR_NOT_CONT0) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC]
    THEN
  SIMP_TAC[];;

let hfr_ra_case1 : tactic =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = "EX" with Failure _ ->
      false) &&
    can (find_term (fun t -> t = `s2n_static_ras_gcc13_O2`)) (concl th))) THEN
  REWRITE_TAC[s2n_static_ras_gcc13_O2; EX; FST] THEN
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN hfr_ra_case;;

let S2N_HFR_RA_CIPHER = prove(S2N_HFR_RA_CIPHER_STMT,
  hfr_ra_setup_tac THEN hfr_ra_choose THEN DISCH_THEN DISJ_CASES_TAC THENL
   [hfr_ra_case0; hfr_ra_case1]);;

(* ------------------------------------------------------------------------- *)
(* The containment of the cipher of the suite in the data of the image.      *)
(* ------------------------------------------------------------------------- *)

(* the containment of the cipher of the suite in the data of the image *)
let hfr_cipher_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_cipher_tac: no assumption " ^ name) in
    let env = fnd "env" (fun c -> c = `s2n_srv_env pc imp hs12 sm12 s`) in
    let exsu = fnd "exsu" (fun c -> is_comb c &&
      hfr_is_app "EX" c &&
      can (find_term (fun t -> t = `s2n_static_suites_gcc13_O2`)) c &&
      can (find_term (fun t -> t = `cs:int64`)) c) in
    let r1 = fnd "r1" (fun c -> c = `read (memory :> bytes64 (word_add cs (word
      48))) s = ra`) in
    let r2 = fnd "r2" (fun c -> c = `contained (ra:int64,24) (word (pc +
      1016080),205832)`) in
    let r4 = fnd "r4" (fun c -> c = `read (memory :> bytes64 (word_add ra (word
      0))) s = ciph`) in
    let nov0 = TAC_PROOF((hfr_nov_asl asl, `nonoverlapping (word 0:int64,1)
      (word (pc + 1016080),205832)`),
                         hfr_nov_close) in
    let th = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                    `s:armstate`; `cs:int64`; `ra:int64`; `ciph:int64`]
                   S2N_HFR_RA_CIPHER in
    ASSUME_TAC (MP th (end_itlist CONJ [env; exsu; r1; r2; nov0; r4]))
      (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The terms for the variables of the statements of the server key schedule. *)
(* ------------------------------------------------------------------------- *)

(* the terms for the variables of the ws statements (the contract and the
   theorem): the ghost values of the lift; m is the region content *)
let hfr_ws_tm (is_cf:bool) (mterm:term) (n:string) : term = match n with
    | "conn" -> `conn:int64` | "md" -> `cmode:int32` | "sm" -> `sm:int32`
    | "htype" -> `htype:int32` | "mn" -> `mn:int32` | "hs12" -> `hs12:num`
    | "actual" -> `actual:byte` | "cv" -> `cv:byte` | "sv" -> `sv:byte`
    | "keys" -> if is_cf then `[(word 3:int32,word 1:int32)]`
                else `[]:(int32#int32)list`
    | "sec" -> `sec:int64` | "cs" -> `cs:int64` | "ra" -> `ra:int64`
    | "ciph" -> `ciph:int64` | "prf" -> `alg:int32` | "kms" -> `kms:byte`
    | "est" -> `est:int32` | "fenc" -> `fenc:int64` | "fdec" -> `fdec:int64`
    | "calg" -> `tls_suite_aead (cst:int16)`
    | "actxc" -> `actxc:int64` | "actxs" -> `actxs:int64`
    | "fips" -> `fips:byte` | "mds" -> `mds:num->int64`
    | "H" -> `H:tls_hashf` | "HL" -> `HL:num->num` | "m" -> mterm
    | "slot" -> `\ty d. word_add (conn:int64)
         (word (s2n_tls13_secret_slot_gcc13_O2 (val(ty:int32))
           (val(d:int32))))`
    | "secret" -> `\(ty:int32) (d:int32).
         tls_c_ap_secret (H:tls_hashf) cst (ss:byte list)
           (tls_ms_to_sfin (tls_ev_msgs (tr:tls_ev list)))`
    | "pc" -> `pc:num`
    | "tga" -> `imp "__tls_get_addr":int64`
    | "nwf" -> `imp "EVP_MD_CTX_new":int64`
    | "fcf" -> `imp "EVP_MD_CTX_free":int64`
    | "dif" -> `imp "EVP_DigestInit_ex":int64`
    | "mdf" -> `imp "EVP_MD_CTX_md":int64`
    | "duf" -> `imp "EVP_DigestUpdate":int64`
    | "szf" -> `imp "EVP_MD_CTX_size":int64`
    | "fnf" -> `imp "EVP_DigestFinal_ex":int64`
    | "xff" -> `imp "EVP_DigestFinalXOF":int64`
    | "cpf" -> `imp "EVP_MD_CTX_copy_ex":int64`
    | "mmf" -> `imp "memmove":int64` | "msf" -> `imp "memset":int64`
    | "agf5" -> `imp "EVP_aead_aes_128_gcm_tls13":int64`
    | "agf6" -> `imp "EVP_aead_aes_256_gcm_tls13":int64`
    | "agf7" -> `imp "EVP_aead_chacha20_poly1305":int64`
    | "itf" -> `imp "EVP_AEAD_CTX_init":int64`
    | "sk" -> `sk:num` | "ka" -> `ka:int64` | "kl" -> `kl:num`
    | "mdr" -> `mdr:num->int64->num->byte list->bool`
    | "ko" -> `mo:num->K` | "aeadv" -> `aeadv:num->int64->(num#byte
      list)option`
    | "blkv" -> `blkv:num->int64->num option`
    | "cipv" -> `cipv:num->int64->C option` | "ko'" -> `ao:num->L`
    | "tlsb" -> `tlsb:int64` | "ea" -> `ea:int64` | "el" -> `el:num`
    | "ev" -> `ev:num`
    | "cptr0" -> `cptr0:int64` | "sptr0" -> `sptr0:int64`
    | "civ0" -> `civ0:byte list` | "siv0" -> `siv0:byte list`
    | "cseq0" -> `cseq0:int64` | "sseq0" -> `sseq0:int64`
    | "pkv" -> `pkv:num->int64->num option`
    | "kv" -> `kv:num->int64->kex_obj option`
    | "returnaddress" -> `rt:int64` | "stackpointer" -> `sp:int64`
    | _ -> failwith ("hfr_ws_tm: " ^ n);;

let hfr_ws_args (stmt:term) (is_cf:bool) (mterm:term) =
  let (vs,_) = strip_forall stmt in
  map (fun v ->
    let t = hfr_ws_tm is_cf mterm (fst(dest_var v)) in
    if type_of t <> type_of v then
      failwith ("hfr_ws_args type: " ^ fst(dest_var v))
    else t) vs;;

(* ------------------------------------------------------------------------- *)
(* The contract of the key schedule for a message without keys (the          *)
(* ClientHello): from the theorem of s2n_server_key_schedule_ws for keys =
   []. *)
(* ------------------------------------------------------------------------- *)

let hfr_wsth_ch =
  SPECL (hfr_ws_args
    S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
           false `mreg:num`)
        S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_HFR_FRAME_BYTES_R1 = hfr_mk_frame_bytes `[X18]`;;

let hfr_ks_keys_tac : tactic =
  REWRITE_TAC[s2n_server_key_schedule_keys_gcc13_O2] THEN
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 0`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let hfr_cl_cmode : tactic =
  hfr_rw [`cmode = word 0:int32`] THEN REWRITE_TAC[VAL_WORD_0; LE_0];;

let hfr_ks_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; hfr_ks_keys_tac; hfr_cl_cmode;
      hfr_entry_close_base]);;

let hfr_close_hyp : tactic = TRY DISCH_TAC THEN REPEAT CONJ_TAC THEN
  hfr_ks_close;;

(* the theorem for conn not NULL, as the premise of S2N_HFR_ENS_CONV *)
let hfr_conn_ne : tactic =
  fun (asl,w) ->
    let th = snd (find (fun (_,th) -> concl th = `~(conn = word 0:int64)`) asl)
      in
    (DISCH_THEN(fun ens ->
       let ens' = REWRITE_RULE[th; COND_CLAUSES] ens in
       let (p1,q1,c1) = (match concl ens' with
          Comb(Comb(Comb(Comb(Const("ensures",_),_),p),q),c) -> (p,q,c)
        | _ -> failwith "ens form") in
       MATCH_MP_TAC S2N_HFR_ENS_CONV THEN
       MAP_EVERY EXISTS_TAC [p1; q1; c1] THEN
       CONJ_TAC THENL [ACCEPT_TAC ens'; ALL_TAC])) (asl,w);;

let hfr_ch_pre : tactic =
  X_GEN_TAC `u0:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC
    THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp (concl th) && lhand (concl th) = `~(conn = word 0:int64)` then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th (ASSUME `~(conn = word
        0:int64)`)))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let hfr_fin_defs = [s2n_hfr_fin_hashes; s2n_handshake_hashes_gcc13_O2;
                    s2n_hash_state_gcc13_O2];;

let hfr_ch_post : tactic =
  X_GEN_TAC `u0:armstate` THEN X_GEN_TAC `u1:armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_hfr_q] THEN
  SUBGOAL_THEN `read W0 u1 = word 0:int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `read W0 u1 = word 0:int32` then REWRITE_TAC[th] else NO_TAC)
      THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `read (memory :> bytes(ka:int64,kl:num)) u1` THEN
    REWRITE_TAC[] THEN hfr_keep_tac S2N_HFR_FRAME_BYTES_R1;
    ALL_TAC] THEN
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 0`] THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REWRITE_TAC hfr_fin_defs THEN REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let fnd p = snd (find (fun (_,th) -> p (concl th)) asl) in
    let th_sm = fnd (fun c -> c = `sm = word 2:int32`) in
    let th_mt = fnd (fun c -> c = `s2n_conn_message_type_gcc13_O2 (word 2) hs12
      (val (htype:int32)) (val (mn:int32)) = 0`) in
    FIRST_X_ASSUM(fun th ->
      if hfr_is_app "s2n_hfr_fin_hashes" (concl th) then
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE ([th_sm; th_mt] @ hfr_fin_defs @
                                    [ARITH_EQ; COND_CLAUSES]) th))
      else NO_TAC) (asl,w)) THEN
  hfr_keep_rw_tac S2N_HFR_FRAME_BYTES_R1 THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* frame subsumption with leaves of symbolic length (as the proof of the
   server key schedule ws theorem does) *)
let hfr_leaf_tac =
  let cont_tac =
    MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let hfr_subsumed_tac =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> hfr_leaf_tac g in
    CONV_TAC(RAND_CONV(K cth)) THEN CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV)
      THEN
    tac);;

let hfr_ch_frame : tactic =
  fun (asl,w) ->
    let (v1,b1) = dest_forall w in
    let (v2,b2) = dest_forall b1 in
    let (a,c) = dest_imp b2 in
    let c1 = rator(rator a) and c2 = rator(rator c) in
    let sub = list_mk_icomb "subsumed" [c1; c2] in
    (SUBGOAL_THEN sub (fun th -> ACCEPT_TAC (REWRITE_RULE[subsumed] th)) THENL
      [REWRITE_TAC[MAP; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ETA_AX] THEN
       hfr_subsumed_tac]) (asl,w);;

let hfr_cl_ks_ch : tactic =
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`rt:int64`; `sp:int64`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "nv")) THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL; MAP] th)))
      THEN
  MP_TAC hfr_wsth_ch THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN hfr_close_hyp; ALL_TAC] THEN
  hfr_conn_ne THEN
  CONJ_TAC THENL [hfr_ch_pre; CONJ_TAC] THENL [hfr_ch_post; hfr_ch_frame];;

(* ------------------------------------------------------------------------- *)
(* The contract of the key schedule for the client's Finished: from the      *)
(* contract of the ws theorem (S2N_HFR_KSWS_CONTRACT) at the region of the   *)
(* call.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* the instance of the ws contract at the region content mc, for conn not
   NULL *)
let hfr_wsc_mc =
  let th = SPECL (hfr_ws_args S2N_HFR_KSWS_CONTRACT_STMT true `mc:num`)
                 S2N_HFR_KSWS_CONTRACT in
  REWRITE_RULE[ASSUME `~(conn = word 0:int64)`; NOT_CONS_NIL; COND_CLAUSES]
    th;;

let hfr_wsc_parts =
  let (hy,ct) = dest_imp (concl hfr_wsc_mc) in
  let (hd,args) = strip_comb ct in
  (hy, args);;

let hfr_cl_ks_cf_start : tactic =
  fun (asl,w) ->
    let (hd,args) = strip_comb w in
    (match args with
      [f;n;pc;conn;nl2;ws;pm;qm] ->
        let (hy,wargs) = hfr_wsc_parts in
        let mc = `mc:num` in
        let nl = el 4 wargs in
        let pw = mk_abs(mc, el 6 wargs) and qw = mk_abs(mc, el 7 wargs) in
        let hh = `s2n_hfr_pa (mdr:num->int64->num->byte list->bool) (mo:num->K)
                    (ctx:num->int64) (mreg:num)` in
        let th = ISPECL [f; n; pc; conn; nl; nl2; ws; pm; qm; pw; qw; hh;
                         `ka:int64`; `kl:num`] S2N_HFR_CONTRACT_MONO2 in
        (MATCH_MP_TAC th THEN REPEAT CONJ_TAC) (asl,w)
    | _ -> failwith "hfr_cl_ks_cf_start");;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the ws contract that the invariant gives.               *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_TIES6 = prove
 (`!mdr (mo:num->K) aeadv blkv cipv (ao:num->L) kv (kko:num->M) pkv scv sko xv
    (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q).
     s2n_lib_ties mdr mo aeadv blkv cipv ao kv kko pkv scv sko xv xo dhv dho
       rko ro
     ==> (!m1 m2. mo m1 = mo m2
                  ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                      cipv m1 = cipv m2) /\
         (!m1 m2. ao m1 = ao m2 ==> mdr m1 = mdr m2) /\
         (!m1 m2. mo m1 = mo m2 ==> pkv m1 = pkv m2) /\
         (!m1 m2. ao m1 = ao m2 ==> pkv m1 = pkv m2) /\
         (!m1 m2. mo m1 = mo m2 ==> kv m1 = kv m2) /\
         (!m1 m2. ao m1 = ao m2 ==> kv m1 = kv m2)`,
  REWRITE_TAC[s2n_lib_ties] THEN MESON_TAC[]);;

let S2N_HFR_RA_NZ = prove
 (`!(ra:int64) (b:int64) n m.
     0 < m /\ contained (ra,m) (b,n) /\ nonoverlapping (word 0:int64,1) (b,n)
     ==> ~(ra = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`b:int64`; `n:num`; `m:num`] S2N_HFR_NOT_CONT0) THEN
  ASM_REWRITE_TAC[]);;

(* more facts of the entry state for the contract of the key schedule *)
let hfr_cf_prep2_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_cf_prep2_tac: no assumption " ^ name) in
    (* the ties of the decoders *)
    let ties = fnd "ties" (fun c -> hfr_is_app "s2n_lib_ties" c) in
    let ties6 = CONJUNCTS (MATCH_MP S2N_HFR_TIES6 ties) in
    (* the record algorithm is not NULL *)
    let r2 = fnd "ra24" (fun c -> c = `contained (ra:int64,24) (word (pc +
      1016080),205832)`) in
    let nov0 = TAC_PROOF((hfr_nov_asl asl, `nonoverlapping (word 0:int64,1)
      (word (pc + 1016080),205832)`),
                         hfr_nov_close) in
    let ra_nz = MP (SPECL [`ra:int64`; `word (pc + 1016080):int64`; `205832`;
      `24`] S2N_HFR_RA_NZ)
                   (CONJ (EQT_ELIM(NUM_REDUCE_CONV `0 < 24`)) (CONJ r2 nov0))
                     in
    (* the AEAD contexts of the two modes differ *)
    let pw = fnd "pairwise" (fun c -> hfr_is_app "PAIRWISE" c &&
        can (find_term (fun t -> t = `word_add sec (word 16):int64`)) c &&
        can (find_term (fun t -> t = `word_add sec (word 32):int64`)) c) in
    let g16 = fnd "g16" (fun c -> c = `read (memory :> bytes64 (word_add sec
      (word 16))) s = actxc`) in
    let g32 = fnd "g32" (fun c -> c = `read (memory :> bytes64 (word_add sec
      (word 32))) s = actxs`) in
    let pwu = REWRITE_RULE [PAIRWISE; ALL] pw in
    let t = find (fun th -> concl th = `~(read (memory :> bytes64 (word_add sec
      (word 32))) s =
                                  read (memory :> bytes64 (word_add sec (word
                                    16))) s)`)
                 (CONJUNCTS pwu) in
    let t' = REWRITE_RULE [g16; g32] t in
    let ne = NOT_INTRO (DISCH `actxc:int64 = actxs`
               (MP (NOT_ELIM t') (SYM (ASSUME `actxc:int64 = actxs`)))) in
    (MAP_EVERY ASSUME_TAC (ties6 @ [ra_nz; ne])) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The premises of the lemma of the contract.                                *)
(* ------------------------------------------------------------------------- *)

let hfr_ks_keys13_tac : tactic =
  REWRITE_TAC[s2n_server_key_schedule_keys_gcc13_O2] THEN
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 13`] THEN
  hfr_rw [`cmode = word 0:int32`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_0] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV)
    THEN
  REWRITE_TAC[];;

let hfr_cf_cmode : tactic =
  hfr_rw [`cmode = word 0:int32`] THEN REWRITE_TAC[VAL_WORD_0; LE_0];;

(* the aead context of the client at the region of the call *)
let hfr_cf_aeadv : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,th) -> p (concl th)) asl) in
    let pa = fnd (fun c -> c = `s2n_hfr_pa mdr mo ctx mreg mc`) in
    let ties = fnd (fun c -> hfr_is_app "s2n_lib_ties" c) in
    ignore ties;
    failwith "hfr_cf_aeadv";;

let S2N_HFR_SECRETS_GET_STMT =
 `!pc conn (ty:int32) (md:int32) tga tlsb ea el ev.
     s2n_tls13_secrets_get_contract_gcc13_O2 pc conn ty md
       (word_add conn
          (word(s2n_tls13_secret_slot_gcc13_O2 (val ty) (val md))))
       tga tlsb ea el ev`;;

(* the contract of s2n_tls13_secrets_get for any slot (its statement is that of
   the theorem of s2n_tls13_secrets_get_proof.ml): assumed here, discharged in
   s2n_contracts_discharged_hsfr.ml *)
let S2N_HFR_SECRETS_GET = assume_spec S2N_HFR_SECRETS_GET_STMT;;

(* the AEAD context of the client at the region mc is not NONE *)
let hfr_has_var (name:string) (tm:term) =
  can (find_term (fun t -> is_var t && fst(dest_var t) = name)) tm;;

let hfr_cf_aead_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,th) -> p (concl th)) asl)
      with Failure _ -> failwith ("hfr_cf_aead_tac: no assumption " ^ name) in
    let pa = fnd "pa" (fun c -> hfr_is_app "s2n_hfr_pa" c &&
                                 rand c = `mc:num`) in
    let mo_eq = CONJUNCT1 (REWRITE_RULE[s2n_hfr_pa] pa) in
    let tie = fnd "tie" (fun c -> is_forall c &&
      (let b = snd (strip_forall c) in
       is_imp b && hfr_has_var "mo" (lhand b) && hfr_has_var "cipv" (rand b) &&
       hfr_has_var "aeadv" (rand b))) in
    let a_eq = CONJUNCT1 (MP (SPECL [`mc:num`; `mreg:num`] tie) mo_eq) in
    let g16 = fnd "g16" (fun c -> c = `read (memory :> bytes64 (word_add sec
      (word 16))) s = actxc`) in
    let some = fnd "some" (fun c -> is_eq c && hfr_has_var "aeadv" (lhand c) &&
      free_in `mreg:num` (lhand c) &&
      can (find_term (fun t -> t = `word_add sec (word 16):int64`)) (lhand c)
        &&
      can (find_term (fun t -> match t with
                        Comb(Const("SOME",_),_) -> true | _ -> false)) (rand
                          c)) in
    let some' = REWRITE_RULE[g16] some in
    (REWRITE_TAC[a_eq; some'] THEN
     DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[distinctness "option"])
       (asl,w);;

(* the list of the keys: the secrets, the bound of the extracted type, the *)
(* AEAD context of the client at the region mc, and the disjointness        *)
let hfr_cf_all_tac : tactic =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV)
    THEN
  REWRITE_TAC[COND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun t -> t THEN NO_TAC)
   [ACCEPT_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
                 (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
                   (SPECL [`pc:num`; `conn:int64`; `word 3:int32`; `word
                     1:int32`;
                           `imp "__tls_get_addr":int64`; `tlsb:int64`;
                             `ea:int64`;
                           `el:num`; `ev:num`] S2N_HFR_SECRETS_GET)));
    hfr_rw [`val (est:int32) = 3`] THEN REWRITE_TAC[LE_REFL];
    hfr_cf_aead_tac;
    hfr_nov_all]);;

let hfr_cf_p0 : tactic =
  X_GEN_TAC `sp:int64` THEN
  REWRITE_TAC[ALL_APPEND; ALL; MAP; s2n_tls13_secret_slot_gcc13_O2; VAL_WORD;
              DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV)
    THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[];;

let hfr_cf_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; hfr_ks_keys13_tac; hfr_cf_cmode; hfr_cf_all_tac;
     hfr_entry_close_base]);;

let hfr_cf_p1 : tactic =
  X_GEN_TAC `mc:num` THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC hfr_wsc_mc THEN REPEAT CONJ_TAC THEN hfr_cf_close;;

let hfr_cf_p2 : tactic =
  X_GEN_TAC `u0:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC
    THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp (concl th) && lhand (concl th) = `~(conn = word 0:int64)` then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th (ASSUME `~(conn = word
        0:int64)`)))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];;

let hfr_cf_fin_defs = [s2n_hfr_fin_hashes; s2n_handshake_hashes_gcc13_O2;
                       s2n_hash_state_gcc13_O2];;

let hfr_cf_p3 : tactic =
  MAP_EVERY X_GEN_TAC [`sp:int64`; `u0:armstate`; `u1:armstate`; `rr:int32`]
    THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nv")
    (CONJUNCTS_THEN2 (LABEL_TAC "pm")
      (CONJUNCTS_THEN2 (LABEL_TAC "qw") (LABEL_TAC "fr")))) THEN
  USE_THEN "pm" STRIP_ASSUME_TAC THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
        (CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
          (REWRITE_RULE[ALL_APPEND; ALL; MAP; s2n_tls13_secret_slot_gcc13_O2;
                        VAL_WORD; DIMINDEX_32] th))))) THEN
  REWRITE_TAC[s2n_hfr_q] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `read (memory :> bytes(ka:int64,kl:num)) u0` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "qw" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  USE_THEN "qw" (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC) THEN
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 13`] THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REWRITE_TAC hfr_cf_fin_defs THEN REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let fnd p = snd (find (fun (_,th) -> p (concl th)) asl) in
    let th_sm = fnd (fun c -> c = `sm = word 2:int32`) in
    let th_mt = fnd (fun c -> c = `s2n_conn_message_type_gcc13_O2 (word 2) hs12
      (val (htype:int32)) (val (mn:int32)) = 13`) in
    FIRST_X_ASSUM(fun th ->
      if hfr_is_app "s2n_hfr_fin_hashes" (concl th) then
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE ([th_sm; th_mt] @ hfr_cf_fin_defs @
                                    [ARITH_EQ; COND_CLAUSES]) th))
      else NO_TAC) (asl,w)) THEN
  hfr_keep_rw_ks_tac2 S2N_HFR_FRAME_BYTES_KS THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  FIRST_X_ASSUM(fun th ->
    if (try lhand(concl th) = `read (memory :> bytes(ka:int64,kl:num)) u1` with
      Failure _ -> false)
    then REWRITE_TAC[th] else NO_TAC) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun clause ->
           if is_forall(concl clause) &&
              (try is_imp(snd(strip_forall(concl clause))) with Failure _ ->
                false) &&
              hfr_has_var "mdr" (concl clause)
           then MATCH_MP_TAC clause THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
           else NO_TAC)];;

let hfr_cl_ks_cf : tactic =
  hfr_cl_ks_cf_start THENL [hfr_cf_p0; hfr_cf_p1; hfr_cf_p2; hfr_cf_p3];;

(* ------------------------------------------------------------------------- *)
(* The suite structs of TLS 1.3 from the IANA value: a suite of the static   *)
(* table whose stored value is one of 0x1301, 0x1302, 0x1303 is the struct   *)
(* of that suite (the values of the table are distinct).                     *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["data_s2n_tls13_aes_128_gcm_sha256"; "data_s2n_tls13_aes_256_gcm_sha384";
   "data_s2n_tls13_chacha20_poly1305_sha256";
   "data_s2n_tls13_record_alg_aes128_gcm";
   "data_s2n_tls13_record_alg_aes256_gcm";
   "data_s2n_tls13_record_alg_chacha20_poly1305";
   "data_s2n_tls13_aes128_gcm"; "data_s2n_tls13_aes256_gcm";
   "data_s2n_chacha20_poly1305";
   "s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13";
   "s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13";
   "s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13";
   "s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13";
   "s2n_aead_chacha20_poly1305_set_encryption_key";
   "s2n_aead_chacha20_poly1305_set_decryption_key";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm__cipher";
   "s2n_cipher__key_material_size"; "s2n_cipher__set_decryption_key";
   "s2n_cipher__set_encryption_key"];;

let S2N_HFR_BE16_LE = prove
 (`!(a:int64) (s:armstate) n.
     read (memory :> bytes16 a) s = word n /\ n < 65536
     ==> s2n_rd_be16 a s = word(256 * (n MOD 256) + n DIV 256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_rd_be16; BYTES8_WBYTES; READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `read (bytes(a:int64,2)) (read memory (s:armstate)) = n`
    ASSUME_TAC THENL
   [MP_TAC(AP_TERM `val:int16->num`
      (ASSUME `read (memory :> bytes16 (a:int64)) (s:armstate) = word n`)) THEN
    REWRITE_TAC[BYTES16_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES;
                DIMINDEX_16; VAL_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `n MOD 65536 = n` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `1`; `read memory (s:armstate)`]
           READ_BYTES_COMBINE) THEN
  REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory (s:armstate)`] READ_BYTES_BOUND)
    THEN
  MP_TAC(ISPECL [`word_add a (word 1):int64`; `1`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ABBREV_TAC `b0 = read (bytes(a:int64,1)) (read memory (s:armstate))` THEN
  ABBREV_TAC `b1 = read (bytes(word_add a (word 1):int64,1)) (read memory
    (s:armstate))` THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n MOD 256 = b0 /\ n DIV 256 = b1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `256`; `b1:num`; `b0:num`] DIVMOD_UNIQ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ASSUME `n = b0 + 256 * b1`) THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_READ_WBYTES; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

let s2n_hfr_su3_stmt =
 `!pc (su:int64) (s:armstate) (c16:int16).
     s2n_lib_static_tab pc s /\
     EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2 /\
     s2n_rd_be16 (word_add su (word 24)) s = c16 /\
     (c16 = word 0x1301 \/ c16 = word 0x1302 \/ c16 = word 0x1303)
     ==> su = word(pc + data_s2n_tls13_aes_128_gcm_sha256) \/
         su = word(pc + data_s2n_tls13_aes_256_gcm_sha384) \/
         su = word(pc + data_s2n_tls13_chacha20_poly1305_sha256)`;;

let hfr_su3_a =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `ALL (\(a,iana,auth,prf,minv).
          s2n_rd_be16 (word(pc + a + 24)) s =
          word(256 * (iana MOD 256) + iana DIV 256))
        s2n_static_suites_gcc13_O2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if has_const_named "s2n_lib_static_tab" (concl th) then
        MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_lib_static_tab] th))
      else NO_TAC) THEN
    REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_HFR_BE16_LE THEN
    (CONJ_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC NUM_REDUCE_CONV]);
    ALL_TAC] THEN
  ALL_TAC;;

let hfr_su3_b =
  hfr_su3_a THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_lib_static_tab" (concl th) then ALL_TAC else
      NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_static_suites_gcc13_O2; ALL; EX; FST]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && (try lhand(lhand(concl th)) = `su:int64` with
      Failure _ -> false)
    then (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) th else NO_TAC);;

let hfr_su3_case =
  RULE_ASSUM_TAC hfr_pcnorm THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `c16:int16`
    then SUBST_ALL_TAC (SYM th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && has_const_named "s2n_rd_be16" (concl th)
    then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV;;

let S2N_HFR_SU3 = prove(s2n_hfr_su3_stmt, hfr_su3_b THEN hfr_su3_case);;

(* the three suites of TLS 1.3: record algorithm, cipher, key size and the   *)
(* callbacks of the cipher                                                   *)
let s2n_hfr_suite3c_stmt =
 `!pc imp hs12 sm12 (s:armstate) (cs:int64) (ra:int64) (c:int64)
   (fenc:int64) (fdec:int64) (kms:byte).
    s2n_srv_env pc imp hs12 sm12 s /\
    (cs = word(pc + data_s2n_tls13_aes_128_gcm_sha256) \/
     cs = word(pc + data_s2n_tls13_aes_256_gcm_sha384) \/
     cs = word(pc + data_s2n_tls13_chacha20_poly1305_sha256)) /\
    read (memory :> bytes64 (word_add cs (word 48))) s = ra /\
    read (memory :> bytes64 (word_add ra (word 0))) s = c /\
    read (memory :> bytes8 (word_add c (word 48))) s = kms /\
    read (memory :> bytes64 (word_add c (word 72))) s = fdec /\
    read (memory :> bytes64 (word_add c (word 80))) s = fenc
    ==> (cs = word(pc + data_s2n_tls13_aes_128_gcm_sha256) /\
         c = word(pc + data_s2n_tls13_aes128_gcm) /\
         fenc = word(pc + s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13)
           /\
         fdec = word(pc + s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13)
           /\
         kms = word 16) \/
        (cs = word(pc + data_s2n_tls13_aes_256_gcm_sha384) /\
         c = word(pc + data_s2n_tls13_aes256_gcm) /\
         fenc = word(pc + s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13)
           /\
         fdec = word(pc + s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13)
           /\
         kms = word 32) \/
        (cs = word(pc + data_s2n_tls13_chacha20_poly1305_sha256) /\
         c = word(pc + data_s2n_chacha20_poly1305) /\
         fenc = word(pc + s2n_aead_chacha20_poly1305_set_encryption_key) /\
         fdec = word(pc + s2n_aead_chacha20_poly1305_set_decryption_key) /\
         kms = word 32)`;;

let hfr_suite3c_setup : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_srv_env" (concl th) then
      (MP_TAC(REWRITE_RULE[s2n_srv_env; s2n_lib_static; s2n_lib_init] th) THEN
       ASSUME_TAC(MP (SPEC_ALL S2N_HFR_KMS) th))
    else NO_TAC) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MAP_EVERY ASSUME_TAC
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [1029224; 1029200; 1029176; 1016288;
                                  1016296; 1016184; 1016192; 1016600;
                                  1016608]) th)
    else NO_TAC);;

let hfr_suite3c_case : tactic =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(rand(concl th)) &&
       mem (rand(concl th)) [`ra:int64`; `c:int64`; `fenc:int64`; `fdec:int64`;
                             `kms:byte`]
    then SUBST_ALL_TAC(SYM th) else NO_TAC)) THEN
  REPEAT(CHANGED_TAC
    (ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC; WORD_ADD_0] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV)));;

let S2N_HFR_SUITE3C = prove(s2n_hfr_suite3c_stmt,
  hfr_suite3c_setup THEN RULE_ASSUM_TAC hfr_pcnorm THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       (try lhand(lhand(concl th)) = `cs:int64` with Failure _ -> false)
    then (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) th else NO_TAC) THEN
  RULE_ASSUM_TAC hfr_pcnorm THEN hfr_suite3c_case);;

(* the same with the IANA value of the suite *)
let s2n_hfr_suite3i_stmt =
 `!pc imp hs12 sm12 (s:armstate) (cs:int64) (cst:int16) (ra:int64) (c:int64)
   (fenc:int64) (fdec:int64) (kms:byte).
    s2n_srv_env pc imp hs12 sm12 s /\
    (cs = word(pc + data_s2n_tls13_aes_128_gcm_sha256) \/
     cs = word(pc + data_s2n_tls13_aes_256_gcm_sha384) \/
     cs = word(pc + data_s2n_tls13_chacha20_poly1305_sha256)) /\
    s2n_rd_be16 (word_add cs (word 24)) s = cst /\
    read (memory :> bytes64 (word_add cs (word 48))) s = ra /\
    read (memory :> bytes64 (word_add ra (word 0))) s = c /\
    read (memory :> bytes8 (word_add c (word 48))) s = kms /\
    read (memory :> bytes64 (word_add c (word 72))) s = fdec /\
    read (memory :> bytes64 (word_add c (word 80))) s = fenc
    ==> (cs = word(pc + data_s2n_tls13_aes_128_gcm_sha256) /\ cst = word 0x1301
      /\
         c = word(pc + data_s2n_tls13_aes128_gcm) /\
         fenc = word(pc + s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13)
           /\
         fdec = word(pc + s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13)
           /\
         kms = word 16) \/
        (cs = word(pc + data_s2n_tls13_aes_256_gcm_sha384) /\ cst = word 0x1302
          /\
         c = word(pc + data_s2n_tls13_aes256_gcm) /\
         fenc = word(pc + s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13)
           /\
         fdec = word(pc + s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13)
           /\
         kms = word 32) \/
        (cs = word(pc + data_s2n_tls13_chacha20_poly1305_sha256) /\ cst = word
          0x1303 /\
         c = word(pc + data_s2n_chacha20_poly1305) /\
         fenc = word(pc + s2n_aead_chacha20_poly1305_set_encryption_key) /\
         fdec = word(pc + s2n_aead_chacha20_poly1305_set_decryption_key) /\
         kms = word 32)`;;

let hfr_suite3i_setup : tactic =
  hfr_suite3c_setup THEN
  SUBGOAL_THEN
   `ALL (\(a,iana,auth,prf,minv).
          s2n_rd_be16 (word(pc + a + 24)) s =
          word(256 * (iana MOD 256) + iana DIV 256))
        s2n_static_suites_gcc13_O2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if has_const_named "s2n_lib_static_tab" (concl th) then
        MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_lib_static_tab] th))
      else NO_TAC) THEN
    REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_HFR_BE16_LE THEN
    (CONJ_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC NUM_REDUCE_CONV]);
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_static_suites_gcc13_O2; ALL]);;

let hfr_suite3i_case : tactic =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(rand(concl th)) &&
       mem (rand(concl th)) [`ra:int64`; `c:int64`; `fenc:int64`; `fdec:int64`;
                             `kms:byte`; `cst:int16`]
    then SUBST_ALL_TAC(SYM th) else NO_TAC)) THEN
  REPEAT(CHANGED_TAC
    (ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC; WORD_ADD_0] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC WORD_REDUCE_CONV));;

let S2N_HFR_SUITE3I = prove(s2n_hfr_suite3i_stmt,
  hfr_suite3i_setup THEN RULE_ASSUM_TAC hfr_pcnorm THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       (try lhand(lhand(concl th)) = `cs:int64` with Failure _ -> false)
    then (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) th else NO_TAC) THEN
  RULE_ASSUM_TAC hfr_pcnorm THEN hfr_suite3i_case);;

(* ------------------------------------------------------------------------- *)
(* The contracts of the set-key callbacks of the cipher of the client's      *)
(* Finished: for the three suites of TLS 1.3, from the instances of          *)
(* s2n_tls13_set_key_cb_instances.ml.                                        *)
(* ------------------------------------------------------------------------- *)

let hfr_cbs_goal =
 `s2n_tls13_set_key_cb_contract_gcc13_O2 (fenc:int64) (tls_suite_aead
   (cst:int16))
    (val (kms:byte)) pc
    (imp "__tls_get_addr") (imp "EVP_aead_aes_128_gcm_tls13")
    (imp "EVP_aead_aes_256_gcm_tls13") (imp "EVP_aead_chacha20_poly1305")
    (imp "EVP_AEAD_CTX_init") sk ka kl
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ao:num->L) tlsb ea el ev /\
  s2n_tls13_set_key_cb_contract_gcc13_O2 (fdec:int64) (tls_suite_aead cst)
    (val kms) pc
    (imp "__tls_get_addr") (imp "EVP_aead_aes_128_gcm_tls13")
    (imp "EVP_aead_aes_256_gcm_tls13") (imp "EVP_aead_chacha20_poly1305")
    (imp "EVP_AEAD_CTX_init") sk ka kl aeadv blkv cipv ao tlsb ea el ev`;;

let hfr_cbs_slots = [1016288; 1016296; 1016184; 1016192; 1016600; 1016608];;

(* the instance lemma of a case, with its premises from the assumptions *)
let hfr_cbs_case (lem:thm) : tactic =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhand(concl th) = `ciph:int64` with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`pc:num`; `s:armstate`; `fenc:int64`; `fdec:int64`;
                `imp "__tls_get_addr":int64`;
                `imp "EVP_aead_aes_128_gcm_tls13":int64`;
                `imp "EVP_aead_aes_256_gcm_tls13":int64`;
                `imp "EVP_aead_chacha20_poly1305":int64`;
                `imp "EVP_AEAD_CTX_init":int64`; `sk:num`; `ka:int64`;
                  `kl:num`;
                `aeadv:num->int64->(num#byte list)option`;
                `blkv:num->int64->num option`; `cipv:num->int64->C option`;
                `ao:num->L`; `aeads:num->int64`; `tlsb:int64`; `ea:int64`;
                `el:num`; `ev:num`] lem) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
            RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
            FIRST_ASSUM ACCEPT_TAC)];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if (try lhand(concl th) = `cst:int16` with Failure _
    -> false)
                          then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if (try lhand(concl th) = `kms:byte` with Failure _
    -> false)
                          then REWRITE_TAC[th] else NO_TAC) THEN
  REWRITE_TAC[tls_suite_aead; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[];;

let hfr_cbs_debug = ref false;;

let hfr_cbs_dbg_goal : ((string*thm) list * term * thm) ref = ref
  ([],`T`,TRUTH);;

let hfr_cbs_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_cbs_tac: no assumption " ^ name) in
    let env = fnd "env" (fun c -> c = `s2n_srv_env pc imp hs12 sm12 s`) in
    let envu = REWRITE_RULE[s2n_srv_env; s2n_lib_static; s2n_lib_init] env in
    let tab = find (fun c -> has_const_named "s2n_lib_static_tab" (concl c))
                (CONJUNCTS envu) in
    let aead = fnd "aead" (fun c -> hfr_is_app "s2n_lib_aead" c) in
    let aeadu = REWRITE_RULE[s2n_lib_aead] aead in
    let exsu = fnd "exsu" (fun c -> hfr_is_app "EX" c &&
      can (find_term (fun t -> t = `s2n_static_suites_gcc13_O2`)) c &&
      can (find_term (fun t -> t = `cs:int64`)) c) in
    let known = fnd "known" (fun c -> c = `tls_suite_known cst`) in
    let be16 = TAC_PROOF((asl, `s2n_rd_be16 (word_add cs (word 24)) s = cst`),
      FIRST_ASSUM(fun th ->
        if concl th = `s2n_conn_suite conn s = cst` then
          (REWRITE_TAC[GSYM th; s2n_conn_suite] THEN ASM_REWRITE_TAC[])
        else NO_TAC)) in
    let c16 = REWRITE_RULE[tls_suite_known] known in
    let su3 = MP (SPECL [`pc:num`; `cs:int64`; `s:armstate`; `cst:int16`]
      S2N_HFR_SU3)
                 (end_itlist CONJ [tab; exsu; be16; c16]) in
    let r1 = fnd "r1" (fun c -> c = `read (memory :> bytes64 (word_add cs (word
      48))) s = ra`) in
    let r2 = fnd "r2" (fun c -> c = `read (memory :> bytes64 (word_add ra (word
      0))) s = ciph`) in
    let r3 = fnd "r3" (fun c -> c = `read (memory :> bytes8 (word_add ciph
      (word 48))) s = kms`) in
    let r4 = fnd "r4" (fun c -> c = `read (memory :> bytes64 (word_add ciph
      (word 72))) s = fdec`) in
    let r5 = fnd "r5" (fun c -> c = `read (memory :> bytes64 (word_add ciph
      (word 80))) s = fenc`) in
    let s3i = MP (SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                         `s:armstate`; `cs:int64`; `cst:int16`; `ra:int64`;
                         `ciph:int64`; `fenc:int64`; `fdec:int64`; `kms:byte`]
                        S2N_HFR_SUITE3I)
                 (end_itlist CONJ [env; su3; be16; r1; r2; r3; r4; r5]) in
    (* the slots of the callbacks of the three ciphers *)
    let relocated = find (fun c -> has_const_named "elf_relocated" (concl c))
      (CONJUNCTS envu) in
    let slots = ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
                  ~select:(elf_slots_at hfr_cbs_slots) relocated in
    let kst = ASSUME `kms = word 16` in
    ignore kst;
    let aeadc = CONJUNCTS aeadu in
    let slots' = map hfr_pcnorm slots in
    let asl' = map (fun th -> ("",th)) (aeadc @ slots') @ asl in
    if !hfr_cbs_debug then (hfr_cbs_dbg_goal := (asl', hfr_cbs_goal, s3i);
      failwith "debug") else
    let th = TAC_PROOF((asl', hfr_cbs_goal),
      MP_TAC s3i THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS))
        THENL
       [hfr_cbs_case S2N_TLS13_SET_KEY_CB_AES128_GCM_GCC13_O2;
        hfr_cbs_case S2N_TLS13_SET_KEY_CB_AES256_GCM_GCC13_O2;
        hfr_cbs_case S2N_TLS13_SET_KEY_CB_CHACHA20_POLY1305_GCC13_O2]) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The conjuncts about the key schedule (head dispatch): PA, the kept        *)
(* predicates and the frame closures. Load after
   hfr_close6.ml/hfr_close7.ml. *)
(* ------------------------------------------------------------------------- *)

let hfr_head_name (t:term) =
  try fst(dest_const(fst(strip_comb t))) with Failure _ -> "";;

let hfr_cl_h4 : tactic =
  fun (asl,w) ->
    let (vs,b) = strip_forall w in
    let hd = hfr_head_name b in
    if hd = "s2n_key_schedule_contract_gcc13_O2" then
      (let (_,args) = strip_comb b in
       if el 5 args = `[]:(int64#num)list` then hfr_cl_ks_ch (asl,w)
       else hfr_cl_ks_cf (asl,w))
    else if hd = "s2n_hfr_pa" then hfr_cl_pa_refl (asl,w)
    else if hd = "s2n_key_schedule_update_kept_gcc13_O2" then
      (if vs = [] then hfr_cl_kept S2N_HFR_FRAME_BYTES_R4 (asl,w)
       else hfr_cl_kept3 S2N_HFR_FRAME_BYTES_R4 (asl,w))
    else if vs <> [] && is_imp b then begin
      let (a,_) = dest_imp b in
      if hfr_head_name a = "s2n_handshake_hashes_frame_gcc13_O2" then
        (if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_handshake_hashes_ctxs_gcc13_O2")) a
         then hfr_cl_pa_tu (asl,w) else hfr_cl_pa_su (asl,w))
      else hfr_cl_kept2 S2N_HFR_FRAME_BYTES_R6 (asl,w)
    end
    else failwith "hfr_cl_h4";;

(* ------------------------------------------------------------------------- *)
(* The dispatcher of the closers of the ENTRY goal.                          *)
(* ------------------------------------------------------------------------- *)

(* the dispatcher with the conjuncts about the key schedule first *)
let hfr_entry_close : tactic =
  FIRST [hfr_cl_h4 THEN NO_TAC; hfr_entry_close_base];;

(* ------------------------------------------------------------------------- *)
(* The preparation of the entry and the after goals of the two kinds.        *)
(* ------------------------------------------------------------------------- *)

(* the preparation of the entry goal: the facts, the kind of the message, *)
(* the blocks                                                            *)
let hfr_prep_cf_tac =
  hfr_entry_start_tac THEN hfr_facts_tac THEN hfr_prims_tac THEN
  hfr_env_tac THEN hfr_nfin2_tac THEN hfr_cf_kind_tac THEN hfr_split_tac THEN
  hfr_resolve_tac THEN hfr_split_tac THEN hfr_derive_tac true THEN
  hfr_split_tac THEN hfr_resolve_tac THEN hfr_split_tac THEN
  hfr_flags_tac THEN hfr_ghostvals_tac THEN hfr_misc_tac THEN
  hfr_blocks_tac THEN hfr_pairwise_tac THEN hfr_block_fixed_tac THEN
  hfr_stuffer_tac THEN hfr_more_tac THEN hfr_upd_tac THEN
  hfr_cf_suite_tac THEN hfr_secrets_tac THEN hfr_cipher_tac THEN
  hfr_cbs_tac THEN hfr_cf_prep2_tac;;

let hfr_prep_ch_tac =
  hfr_entry_start_tac THEN hfr_facts_tac THEN hfr_prims_tac THEN
  hfr_env_tac THEN hfr_nfin2_tac THEN hfr_split_tac THEN hfr_resolve_tac THEN
  hfr_split_tac THEN hfr_derive_tac false THEN hfr_ch_kind_tac THEN
  hfr_split_tac THEN hfr_resolve_tac THEN hfr_split_tac THEN
  hfr_flags_tac THEN hfr_ghostvals_tac THEN hfr_misc_tac THEN
  hfr_blocks_tac THEN hfr_pairwise_tac THEN hfr_block_fixed_tac THEN
  hfr_stuffer_tac THEN hfr_more_tac THEN hfr_upd_tac THEN hfr_cipher_tac;;

(* ------------------------------------------------------------------------- *)
(* AFTER: the preparation of the facts of the two states.                    *)
(* ------------------------------------------------------------------------- *)

let hfr_after_start_tac : tactic =
  X_GEN_TAC `s:armstate` THEN X_GEN_TAC `s':armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else
      NO_TAC));;

let hfr_after_prep_ch_tac =
  hfr_after_start_tac THEN hfr_facts_tac THEN hfr_prims_tac THEN
  hfr_env_tac THEN hfr_nfin2_tac THEN hfr_split_tac THEN hfr_resolve_tac THEN
  hfr_split_tac THEN hfr_derive_tac false THEN hfr_ch_kind_tac THEN
  hfr_split_tac THEN hfr_resolve_tac THEN hfr_split_tac THEN
  hfr_flags_tac THEN hfr_ghostvals_tac THEN hfr_misc_tac THEN
  hfr_blocks_tac THEN hfr_pairwise_tac THEN hfr_block_fixed_tac THEN
  hfr_stuffer_tac THEN hfr_more_tac THEN hfr_upd_tac THEN hfr_cipher_tac;;

let hfr_after_prep_cf_tac =
  hfr_after_start_tac THEN hfr_facts_tac THEN hfr_prims_tac THEN
  hfr_env_tac THEN hfr_nfin2_tac THEN hfr_cf_kind_tac THEN hfr_split_tac THEN
  hfr_resolve_tac THEN hfr_split_tac THEN hfr_derive_tac true THEN
  hfr_split_tac THEN hfr_resolve_tac THEN hfr_split_tac THEN
  hfr_flags_tac THEN hfr_ghostvals_tac THEN hfr_misc_tac THEN
  hfr_blocks_tac THEN hfr_pairwise_tac THEN hfr_block_fixed_tac THEN
  hfr_stuffer_tac THEN hfr_more_tac THEN hfr_upd_tac THEN
  hfr_cf_suite_tac THEN hfr_secrets_tac THEN hfr_cipher_tac THEN
  hfr_cbs_tac THEN hfr_cf_prep2_tac;;

(* the statements of the file have no free variables *)
let () =
  let ths = [S2N_HFR_BYTES8_32; S2N_HFR_CONT_PREFIX; S2N_HFR_SUBWIN;
    S2N_HFR_NOV_SYM; S2N_HFR_WIN_NOV; S2N_HFR_WIN_ALL; S2N_HFR_W01;
    S2N_HFR_TWO_BLOCKS; S2N_HFR_EX_BOUND; S2N_HFR_NE_SYM; S2N_HFR_CARVE;
    S2N_HFR_STEP_RECVCH_FROM; S2N_HFR_NEXT_FIN_RUN; S2N_HFR_NEXT_CH_RUN;
    S2N_HFR_DECODE_CH; S2N_HFR_EV_EVENT_CH; S2N_HFR_CH_NFIN; S2N_HFR_CF_NFIN;
    S2N_HFR_SM2; S2N_HFR_VAL2; S2N_HFR_KIND; S2N_HFR_VIEW_ORDER;
    S2N_HFR_RECV_EV_CH; S2N_HFR_MSGS_NE; S2N_HFR_CH_FILTER_NE; S2N_HFR_NOT_SH;
    S2N_HFR_CH_NOSH; S2N_HFR_SAMEBASE; S2N_HFR_SAMEBASE0; S2N_HFR_SAMEBASE0';
    S2N_HFR_ALL_EMPTY; S2N_HFR_SUB_SUB; S2N_HFR_MIDWIN; S2N_HFR_MIDWIN2;
    S2N_HFR_CONT_PCDATA; S2N_HFR_ALL_CONT; S2N_HFR_ADD_NZ; S2N_HFR_PRF_VAL;
    S2N_HFR_HL; S2N_HFR_HL_LT; S2N_HFR_BSS_LEN; S2N_HFR_BSS_UPD;
    S2N_HFR_BSS_EQ; S2N_HFR_NZ_CONT; S2N_HFR_VIEW_TRACE; S2N_HFR_ALL_TRUE;
    S2N_HFR_BSS_EQ2; S2N_HFR_CHOICE; S2N_HFR_MS_SUITE; S2N_HFR_NONHELLO_CF;
    S2N_HFR_HL2; S2N_HFR_XCONTRACT; S2N_HFR_ADD_ADD; S2N_HFR_FRAME_BYTES_KS;
    S2N_HFR_EVMONO; S2N_HFR_EVMONO2; S2N_HFR_CONTRACT_MONO2; S2N_HFR_ENS_CONV;
    S2N_HFR_NOT_CONT0; S2N_HFR_RA_CIPHER; S2N_HFR_TIES6; S2N_HFR_RA_NZ;
    S2N_HFR_BE16_LE; S2N_HFR_SU3; S2N_HFR_SUITE3C; S2N_HFR_SUITE3I] in
  if exists (fun th -> frees (concl th) <> []) ths
  then failwith "s2n_hsl_finish_read_entry.ml: free variables in a theorem";
  let tms = [S2N_HFR_CARVE_STMT; S2N_HFR_CH_NOSH_STMT; S2N_HFR_RA_CIPHER_STMT;
    S2N_HFR_SECRETS_GET_STMT; s2n_hfr_su3_stmt; s2n_hfr_suite3c_stmt;
    s2n_hfr_suite3i_stmt] in
  if exists (fun t -> frees t <> []) tms
  then failwith "s2n_hsl_finish_read_entry.ml: free variables in a statement";
  ();;
