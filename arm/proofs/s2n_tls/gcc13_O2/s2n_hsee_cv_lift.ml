(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ======================================================================= *)
(* The lift of the handler of the CertificateVerify message of the server  *)
(* (s2n_tls13_cert_verify_send, message type 15) to the repaired contract  *)
(* s2n_hs_send_contract_rep of s2n_hsl_defs.ml: the tactics of the lemma   *)
(* S2N_HSEE_CV_SEND_CONTRACT of s2n_contracts_discharged_hsee.ml.          *)
(*                                                                         *)
(* The theorem of the handler (the instance hsee_cv_inst: the decoder of   *)
(* the whole state of AWS-LC's region is the triple of the decoders of the *)
(* public keys, the signing contexts and the signature group) is lifted by *)
(* the rule S2N_HSL_ENSURES_LIFT: the antecedent (HSEE_CV_PRE_TAC) is      *)
(* proved from the precondition of the contract, its footprint hypothesis  *)
(* (s2n_hsee_cv_foot) and the facts that the invariant has; the            *)
(* postcondition and the frame of the contract (HSEE_CV_POST_TAC) from     *)
(* those of the theorem. The six blocks that the theorem asks apart from   *)
(* the regions of the allocator (the connection, the handshake hashes, the *)
(* blob of handshake.io, the configuration, the chain and key and the      *)
(* private key struct) are carved out of the model (s2n_hsee_carve.ml).    *)
(* The pre goal has more than 400 assumptions: the tactics pick the facts  *)
(* they use by their exact shape.                                          *)
(* ======================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_cv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_from_conn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_proof.ml";;

(* ----------------------------------------------------------------------- *)
(* The six blocks, the relation of the existential ghost (the certificate  *)
(* of the stored choice and the last ClientHello), the introduction of the *)
(* state and of the foot.                                                  *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_bl_tm =
 `[conn:int64,4280; hs:int64,496; bdata:int64,val(bsize:int32);
   config:int64,552; cak:int64,88; pkey:int64,48]`;;

let HSEE_EXISTS1_TAC rel (asl,w) =
  let step,pre,post,frame =
    match snd(strip_comb w) with
      [a;b;c;d] -> a,b,c,d
    | _ -> failwith "HSEE_EXISTS1_TAC: not an ensures" in
  let lth = ISPECL [step; pre; rel; post; frame] S2N_HSEE_ENSURES_EXISTS in
  (MATCH_MP_TAC lth THEN CONV_TAC(DEPTH_CONV BETA_CONV)) (asl,w);;

let hsee_cv_rel =
 `\(cert:tls_cert) (s:armstate).
    MEM cert (s2n_certs_at (s2n_default_certs config s) (tls_cfg_certs cfg)
                           cak) /\
    (?ch. tls_ms_ch (tls_ev_msgs (tr:tls_ev list)) = SOME ch /\
          tls_cert_legal cfg ch cert iana)`;;

let HSEE_CV_INTRO_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN HSEE_PRE_FACTS_TAC THEN HSEE_FIELDS_TAC;;

let hsee_cv_next_tac =
  SUBGOAL_THEN `~(tls_ev_msgs tr = []) /\ tls_sent_sh (tls_ev_msgs tr) /\
                tls_prefix_len (tls_ev_msgs tr)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`tr:tls_ev list`;
       `HandshakeEvent SendCertificateVerify`;
       `EvMsg F (tls_handshake (tls_msg_certificate_verify,
          tls_certificate_verify (word 0:int16,[]:byte list)))`]
       TLS_NEXT_AFTER_SH) THEN
    REPEAT CONJ_TAC THENL
     [hsl_with_asm (hsl_is_app "tls_srv_next_event")
       (fun th -> ACCEPT_TAC (REWRITE_RULE[S2N_HSEE_SEND_EV_CV] th));
      ACCEPT_TAC S2N_HSEE_CV_E0;
      REWRITE_TAC[tls_srv_after_sh] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tr:tls_ev list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(tls_ev_msgs tr = [])`)) THEN
    ASM_REWRITE_TAC[tls_ev_msgs];
    ALL_TAC];;

let hsee_cv_is_ghost th =
  try let c = concl th in
      is_eq c && is_var(rand c) &&
      (let l = lhand c in
       fst(dest_const(rator(rator l))) = "read" && rand l = `s:armstate`)
  with _ -> false;;

(* the foot as facts: its gap and the blindness of the invariant, with the *)
(* blocks and the ghosts of the state unfolded                             *)

let HSEE_CV_FOOT_TAC =
  W(fun (asl,_) ->
    let gs = map snd (filter (fun (_,t) -> hsee_cv_is_ghost t) asl) in
    FIRST_X_ASSUM(fun th ->
      if hsl_is_app "s2n_hsee_cv_foot" th then
        STRIP_ASSUME_TAC(REWRITE_RULE (WORD_ADD_0 :: gs)
          (REWRITE_RULE[s2n_hsee_cv_foot; s2n_hsee_cv_gap; s2n_hsee_cv_blocks;
                        LET_DEF; LET_END_DEF] th))
      else NO_TAC));;

(* the existence of the certificate of the stored choice *)

let HSEE_CV_EXISTS_TAC =
  HSEE_CV_INTRO_TAC THEN hsee_cv_next_tac THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_int_core_nohio") (fun th ->
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_fl;
       tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
       APPEND_NIL] th)) THEN
  hsl_with_asm (hsl_is_app "s2n_int_choice") (fun chth ->
  hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1432))) s = cak`)
   (fun gcak ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 8))) s = config`)
   (fun gcfg ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1416))) s = sscheme`)
   (fun gsch ->
  hsl_with_asm (hsl_asm_is `read (memory :> bytes16 sscheme) s = iana`)
   (fun giana ->
    let ch1 = REWRITE_RULE[gcak; gcfg; gsch; giana]
       (MP (REWRITE_RULE[s2n_int_choice; LET_DEF; LET_END_DEF] chth) ne) in
    let ch2 = REWRITE_RULE[GSYM EX_MEM] ch1 in
    X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC (CONJUNCT1 ch2))))))) THEN
  hsl_with_asm (hsl_is_app "s2n_rel_choice") (fun th ->
  hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
    X_CHOOSE_THEN `ch:tls_client_hello` STRIP_ASSUME_TAC
      (MP (REWRITE_RULE[s2n_rel_choice] th) ne))) THEN
  EXISTS_TAC `cert:tls_cert` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ch:tls_client_hello` THEN ASM_REWRITE_TAC[];;

(* ----------------------------------------------------------------------- *)
(* The ghost values of the state: the signature scheme and the fields that *)
(* it has, the chain and key, the private key, the configuration, the      *)
(* hashes, the crypto parameters, the cipher suite, AWS-LC's region, the   *)
(* contexts of the handshake hashes and the contents of the blocks of the  *)
(* heap.                                                                   *)
(* ----------------------------------------------------------------------- *)

let HSEE_CV_GHOSTS_TAC =
  GHOST_INTRO_TAC `st0:int32` `read (memory :> bytes32 (word_add conn
     (word s2n_connection__handshake__async_state)))` THEN
  GHOST_INTRO_TAC `sscheme:int64` `read (memory :> bytes64 (word_add conn
     (word s2n_connection__handshake_params__server_cert_sig_scheme)))` THEN
  GHOST_INTRO_TAC `cscheme:int64` `read (memory :> bytes64 (word_add conn
     (word s2n_connection__handshake_params__client_cert_sig_scheme)))` THEN
  GHOST_INTRO_TAC `iana:int16` `read (memory :> bytes16 sscheme)` THEN
  GHOST_INTRO_TAC `halg:int32` `read (memory :> bytes32 (word_add sscheme
     (word s2n_signature_scheme__hash_alg)))` THEN
  GHOST_INTRO_TAC `sga:int32` `read (memory :> bytes32 (word_add sscheme
     (word s2n_signature_scheme__sig_alg)))` THEN
  GHOST_INTRO_TAC `mode:int32` `read (memory :> bytes32 (word_add conn
     (word s2n_connection__mode)))` THEN
  GHOST_INTRO_TAC `cak:int64` `read (memory :> bytes64 (word_add conn
     (word s2n_connection__handshake_params__our_chain_and_key)))` THEN
  GHOST_INTRO_TAC `pkey:int64` `read (memory :> bytes64 (word_add cak
     (word s2n_cert_chain_and_key__private_key)))` THEN
  GHOST_INTRO_TAC `epk:int64` `read (memory :> bytes64 pkey)` THEN
  GHOST_INTRO_TAC `config:int64` `read (memory :> bytes64 (word_add conn
     (word s2n_connection__config)))` THEN
  GHOST_INTRO_TAC `cfw:int32` `read (memory :> bytes32 config)` THEN
  GHOST_INTRO_TAC `hs:int64` `read (memory :> bytes64 (word_add conn
     (word s2n_connection__handshake__hashes)))` THEN
  GHOST_INTRO_TAC `sec:int64` `read (memory :> bytes64 (word_add conn
     (word s2n_connection__secure)))` THEN
  GHOST_INTRO_TAC `cs:int64` `read (memory :> bytes64 (word_add sec
     (word s2n_crypto_parameters__cipher_suite)))` THEN
  GHOST_INTRO_TAC `prf:int32` `read (memory :> bytes32 (word_add cs
     (word s2n_cipher_suite__prf_alg)))` THEN
  GHOST_INTRO_TAC `fips:byte` `read (memory :> bytes8
     (word(pc + data_s2n_fips_mode_enabled)))` THEN
  GHOST_INTRO_TAC `m:num` `read (memory :> bytes(ka,kl))` THEN
  GHOST_INTRO_TAC `ctx:num->int64`
   `\s:armstate. \a:num. read (memory :> bytes64 (word_add hs
       (word (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s` THEN
  GHOST_INTRO_TAC `wa:num`
   `\s:armstate. val(read (memory :> bytes32 (word_add hs (word (440 + 8))))
     s)` THEN
  GHOST_INTRO_TAC `wr:bool`
   `\s:armstate. ~(read (memory :> bytes8 (word_add hs (word (440 + 12)))) s =
     word 0)` THEN
  GHOST_INTRO_TAC `cont:int64#num->num`
   `\s:armstate. \blk:int64#num. read (memory :> bytes blk) s`;;

(* ----------------------------------------------------------------------- *)
(* The instance of the theorem of the handler for the terms of the         *)
(* contract (K := N: the decoder of the theorem is the triple, whose third *)
(* component is that of the signature group).                              *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_table =
 [ "conn", `conn:int64`; "st0", `st0:int32`; "sscheme", `sscheme:int64`;
   "cscheme", `cscheme:int64`; "scheme", `sscheme:int64`;
   "iana", `iana:int16`; "halg", `halg:int32`; "sig_alg", `sga:int32`;
   "mode", `mode:int32`; "cak", `cak:int64`; "pkey", `pkey:int64`;
   "epk", `epk:int64`; "k", `tls_cert_key cert`; "config", `config:int64`;
   "cfw", `cfw:int32`; "bdata", `bdata:int64`; "bsize", `bsize:int32`;
   "wc", `wc:int32`; "hwm", `hwm:int32`; "fl", `fl:byte`; "hs", `hs:int64`;
   "sec", `sec:int64`; "cs", `cs:int64`; "prf", `prf:int32`;
   "ha", `val(prf:int32)`; "ms", `tls_ev_msgs tr`; "ctx", `ctx:num->int64`;
   "bss", `\a:num. if a = val(prf:int32) /\ ~(tls_ev_msgs tr = [])
                   then s2n_absorbed ((H:num->byte list->byte list) a)
                          (tls_ev_msgs tr) []
                   else []:byte list`;
   "wa", `wa:num`; "wr", `wr:bool`; "fips", `fips:byte`;
   "mds", `mds:num->int64`; "H", `H:num->byte list->byte list`;
   "HL", `HL:num->num`;
   "SIGN", `SIGN:evp_sign_ctx->byte list->num->byte list`;
   "dps", `dps:num->int32#int32`;
   "mup", `\(a:num) (k:num). []:byte list`; "m", `m:num`; "h", `h:H`;
   "cont", `cont:int64#num->num`;
   "p1", `FST((alloc:H->num->int64#H) h (98 + HL (val(prf:int32))))`;
   "h1", `SND((alloc:H->num->int64#H) h (98 + HL (val(prf:int32))))`;
   "p2", `FST((alloc:H->num->int64#H)
             (SND(alloc h (98 + HL (val(prf:int32)))))
             (val((ksz:num->int32) (tls_cert_key cert))))`;
   "h2", `SND((alloc:H->num->int64#H)
             (SND(alloc h (98 + HL (val(prf:int32)))))
             (val((ksz:num->int32) (tls_cert_key cert))))`;
   "pc", `pc:num`; "returnaddress", `ra:int64`; "stackpointer", `sp:int64`;
   "regions", subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
                `s2n_hsee_carves bl (regions:(int64#num)list)`;
   "align", `align:num`;
   "heap_repr", subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
                `s2n_hsee_carves_repr (heap_repr:H->armstate->bool)
                   (live:H->(int64#num)list) bl`;
   "live", subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
                `s2n_hsee_carves_live (live:H->(int64#num)list) bl`;
   "alloc", `alloc:H->num->int64#H`; "free", `free:H->int64->H`;
   "fm", `imp "malloc":int64`; "ff", `imp "free":int64`;
   "msf", `imp "memset":int64`; "mmf", `imp "memmove":int64`;
   "tga", `imp "__tls_get_addr":int64`; "nwf", `imp "EVP_MD_CTX_new":int64`;
   "dif", `imp "EVP_DigestInit_ex":int64`; "rsf", `imp
     "EVP_MD_CTX_reset":int64`;
   "grf", `imp "EVP_PKEY_get_raw_public_key":int64`;
   "mdf", `imp "EVP_MD_CTX_md":int64`; "duf", `imp "EVP_DigestUpdate":int64`;
   "szf", `imp "EVP_MD_CTX_size":int64`;
   "fnf", `imp "EVP_DigestFinal_ex":int64`;
   "xff", `imp "EVP_DigestFinalXOF":int64`;
   "cpf", `imp "EVP_MD_CTX_copy_ex":int64`;
   "fcf", `imp "EVP_MD_CTX_free":int64`; "psf", `imp "EVP_PKEY_size":int64`;
   "cnf", `imp "EVP_PKEY_CTX_new":int64`;
   "cff", `imp "EVP_PKEY_CTX_free":int64`;
   "sif", `imp "EVP_PKEY_sign_init":int64`;
   "sgf", `imp "EVP_PKEY_sign":int64`;
   "smf", `imp "EVP_PKEY_CTX_set_signature_md":int64`;
   "spf", `imp "EVP_PKEY_CTX_set_rsa_padding":int64`;
   "slf", `imp "EVP_PKEY_CTX_set_rsa_pss_saltlen":int64`;
   "mpf", `imp "EVP_MD_CTX_set_pkey_ctx":int64`;
   "dsf", `imp "EVP_DigestSignFinal":int64`;
   "sk", `sk:num`; "ka", `ka:int64`; "kl", `kl:num`;
   "pkv", `pkv:num->int64->num option`; "ksz", `ksz:num->int32`;
   "scv", `scv:num->int64->evp_sign_ctx option`;
   "mpc", `mpc:num->int64->int64`;
   "mdr", `mdr:num->int64->num->byte list->bool`;
   "ko", `sko:num->N`; "tlsb", `tlsb:int64`; "ea", `ea:int64`;
   "el", `el:num`; "ev", `ev:num` ];;

let hsee_cv_inst =
  let th0 = INST_TYPE [`:N`,`:K`]
    S2N_TLS13_CERT_VERIFY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vars,_ = strip_forall (concl th0) in
  let args = map (fun v -> let nm = fst(dest_var v) in
                   try let t = assoc nm hsee_cv_table in
                       if type_of t = type_of v then t
                       else failwith ("type of " ^ nm ^ ": " ^ string_of_type
                         (type_of t) ^ " vs " ^ string_of_type (type_of v))
                   with Failure s when String.length s > 4 && String.sub s 0 4
                     = "type" -> failwith s
                      | Failure _ -> failwith ("missing " ^ nm)) vars in
  CONV_RULE(DEPTH_CONV BETA_CONV) (SPECL args th0);;

(* ----------------------------------------------------------------------- *)
(* The facts of the entry state that both goals use: the next event of the *)
(* machine, the pieces of the invariant, the suite, the digest lengths,    *)
(* the hash states, the blocks of the heap.                                *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_gs asl =
  let g0 = map snd (filter (fun (_,t) -> hsee_cv_is_ghost t) asl) in
  WORD_ADD_0 :: (g0 @ map (REWRITE_RULE[WORD_ADD_0]) g0);;

let hsee_cv_core_tac =
  hsl_with_asm (hsl_is_app "s2n_hsl_int_core_nohio") (fun th ->
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_fl;
       tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
       APPEND_NIL] th));;

let hsee_cv_suite_tac =
  W(fun (asl,_) ->
    let gs = hsee_cv_gs asl in
  hsl_with_asm (hsl_is_app "s2n_int_choice") (fun chth ->
  hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun env ->
    let ch = MP (REWRITE_RULE[s2n_int_choice; LET_DEF; LET_END_DEF] chth) ne in
    MAP_EVERY ASSUME_TAC
      (map (REWRITE_RULE gs) (CONJUNCTS(CONJUNCT2 ch)) @
       [REWRITE_RULE gs (el 1 (CONJUNCTS
         (MATCH_MP S2N_HSEE_CV_ENV_INIT env)))])))));;

let hsee_cv_ph_tac =
  SUBGOAL_THEN `tls_p_H (P:tls_prims) = (H:tls_hashf)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_prims_of; tls_p_H]; ALL_TAC];;

let hsee_cv_prfval_tac =
  hsl_with_asm (fun th -> concl th = `(prf:int32) = word(tls_suite_prf
    (s2n_conn_suite conn s))`) (fun e ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HSL_PRF_VAL e)));;

let hsee_cv_hl_tac =
  hsl_with_asm (hsl_is_app "s2n_hash_sizes_law") (fun law ->
  hsl_with_asm (fun th -> concl th = `val(prf:int32) = tls_suite_prf
    (s2n_conn_suite conn s)`) (fun pe ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_HSL_HL_EQ (CONJ pe law)))));;

let hsee_cv_hashes_tac =
  W(fun (asl,_) ->
    let gs = hsee_cv_gs asl in
  hsl_with_asm (hsl_is_app "s2n_int_hashes") (fun th ->
  hsl_with_asm (fun t -> concl t = `val(prf:int32) = tls_suite_prf
    (s2n_conn_suite conn s)`) (fun pe ->
  hsl_with_asm (fun t -> concl t = `tls_p_H (P:tls_prims) = (H:tls_hashf)`)
    (fun ph ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE (GSYM pe :: ph :: s2n_int_hashes :: LET_DEF ::
        LET_END_DEF :: gs) th))))));;

let hsee_cv_subst_fn_ghosts =
  MAP_EVERY (fun v ->
    FIRST_X_ASSUM(fun th ->
      if (try rand(concl th) = v && is_eq(concl th) with _ -> false) &&
         not(is_var(lhand(concl th))) then SUBST_ALL_TAC th else NO_TAC))
   [`ctx:num->int64`; `wa:num`; `wr:bool`];;

let hsee_cv_heapfacts_tac =
  W(fun (asl,_) ->
    let gs = hsee_cv_gs asl in
  hsl_with_asm (fun th -> has_const_named "LET" (concl th)) (fun th ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV)
         (REWRITE_RULE (LET_DEF :: LET_END_DEF :: gs) th)))));;

let hsee_cv_secfacts_tac =
  W(fun (asl,_) ->
    let gs = hsee_cv_gs asl in
  hsl_with_asm (hsl_is_app "s2n_int_aead") (fun th ->
    let cs = CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV)
         (REWRITE_RULE (s2n_int_aead :: LET_DEF :: LET_END_DEF :: gs) th)) in
    ASSUME_TAC (hd cs)));;

let hsee_cv_memfacts_tac =
  hsl_with_asm (hsl_asm_is `~(sec:int64 = word 0)`) (fun ns ->
  hsl_with_asm (fun th -> concl th = `~(sec:int64 = word 0) ==> MEM (sec,952)
    (live (h:H))`) (fun hf1 ->
  hsl_with_asm (hsl_asm_is `~(hs:int64 = word 0)`) (fun nh ->
  hsl_with_asm (fun th -> concl th = `~(hs:int64 = word 0) ==> MEM (hs,496)
    (live (h:H))`) (fun hf2 ->
    MAP_EVERY ASSUME_TAC [MP hf1 ns; MP hf2 nh]))));;

let hsee_cv_blocks =
 [`conn:int64`,`4280`; `hs:int64`,`496`; `bdata:int64`,`val(bsize:int32)`;
  `config:int64`,`552`; `cak:int64`,`88`; `pkey:int64`,`48`;
  `sec:int64`,`952`];;

let HSEE_CV_BLOCKS_TAC =
  hsl_with_asm hsl_is_all_live_blocks (fun allth ->
  W(fun (asl,_) ->
    let memof (p,n) =
      snd(find (fun (_,th) -> try concl th =
         mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                         mk_pair(p,n)), `(live:H->(int64#num)list) (h:H)`)
         with _ -> false) asl) in
    MAP_EVERY (fun (p,n) ->
       STRIP_ASSUME_TAC (hsl_blockfacts allth (memof (p,n)) (mk_pair(p,n))))
      hsee_cv_blocks) THEN
  W(fun (asl,_) ->
    let alls = filter hsl_is_all_nov_regions (map snd asl) in
    let exs = map (fun (p,n) ->
       snd(find (fun (_,th) -> hsl_is_ex_contained p th &&
                 (try snd(dest_pair(rand(rand(rator(concl th))))) = n with _ ->
                   false)) asl))
       hsee_cv_blocks in
    MAP_EVERY (fun a -> MAP_EVERY (fun ex ->
       ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex a))) exs)
      alls));;


(* ----------------------------------------------------------------------- *)
(* Facts of the entry state that only the antecedent needs: the slots of   *)
(* the data of the image, the certificate and its relation to the          *)
(* configuration, the primitives of the library and the digest contracts   *)
(* with the decoder of the whole state.                                    *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_env_tac =
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
     STRIP_ASSUME_TAC (CONJ (MATCH_MP S2N_HSL_ENV_GOT_FIN th)
                       (CONJ (MATCH_MP S2N_HSEE_CV_ENV_GOT th)
                             (MATCH_MP S2N_HSEE_CV_ENV_INIT th))));;

let hsee_cv_certrel_tac =
  W(fun (asl,_) ->
    let gs = WORD_ADD_0 :: map snd (filter (fun (_,t) -> hsee_cv_is_ghost t)
      asl) in
  hsl_with_asm (hsl_is_app "s2n_cfg_rel") (fun relth ->
  hsl_with_asm (fun th -> hsl_is_app "s2n_certs_at" th &&
                          has_const_named "MEM" (concl th) &&
                          not(is_forall(concl th)) &&
                          can (find_term (fun t -> t = `cak:int64`)) (concl
                            th))
   (fun memth ->
    let rel' = REWRITE_RULE (s2n_cfg_rel :: LET_DEF :: LET_END_DEF :: gs) relth
      in
    let certs_rel = find (fun th -> has_const_named "s2n_certs_rel" (concl th))
                         (CONJUNCTS rel') in
    STRIP_ASSUME_TAC (MATCH_MP S2N_HSEE_CERTS_AT (CONJ certs_rel memth)))));;

let hsee_cv_certrel2_tac =
  W(fun (asl,_) ->
    let gs = WORD_ADD_0 :: map snd (filter (fun (_,t) -> hsee_cv_is_ghost t)
      asl) in
  hsl_with_asm (hsl_is_app "s2n_cert_rel") (fun th ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE (s2n_cert_rel :: LET_DEF :: LET_END_DEF :: gs)
        th))));;

let hsee_cv_lib_tac =
  hsl_with_asm (hsl_is_app "s2n_lib_prims") (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[s2n_lib_prims] th) in
    let pick n = find (fun t -> hsl_is_app n (t)) cs in
    MAP_EVERY ASSUME_TAC
     (CONJUNCTS(REWRITE_RULE[s2n_lib_digest] (pick "s2n_lib_digest")) @
      CONJUNCTS(REWRITE_RULE[s2n_lib_sign] (pick "s2n_lib_sign")) @
      CONJUNCTS(REWRITE_RULE[s2n_lib_ties] (pick "s2n_lib_ties"))));;

let hsee_cv_triple_tac =
  SUBGOAL_THEN `!m1 m2. (mo:num->K) m1 = mo m2
       ==> (\m. (pkv:num->int64->num option) m,
                (scv:num->int64->evp_sign_ctx option) m,(sko:num->N) m) m1 =
           (\m. pkv m,scv m,sko m) m2` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> t = `pkv:num->int64->num option`)) (concl th)
           &&
         can (find_term (fun t -> t = `mo:num->K`)) (concl th) &&
         can (find_term (fun t -> t = `sko:num->N`)) (concl th)
      then MP_TAC(SPECL [`m1:num`; `m2:num`] th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC];;

let hsee_cv_mdref_tac =
  hsl_with_asm (fun th -> try concl th =
    `!m1 m2. (mo:num->K) m1 = mo m2
       ==> (\m. (pkv:num->int64->num option) m,
                (scv:num->int64->evp_sign_ctx option) m,(sko:num->N) m) m1 =
           (\m. pkv m,scv m,sko m) m2` with _ -> false) (fun tr ->
    MAP_EVERY (fun (lem,cname) ->
      hsl_with_asm (fun th -> hsl_is_app cname th && not(is_forall(concl th))
        &&
                              can (find_term (fun t -> t = `mo:num->K`)) (concl
                                th))
        (fun c -> ASSUME_TAC(MATCH_MP lem (CONJ tr c))))
     [S2N_HSEE_MD_NEW_KO,"evp_md_ctx_new_contract";
      S2N_HSEE_MD_FREE_KO,"evp_md_ctx_free_contract";
      S2N_HSEE_MD_COPY_KO,"evp_md_ctx_copy_ex_contract";
      S2N_HSEE_MD_INIT_KO,"evp_digestinit_ex_contract";
      S2N_HSEE_MD_UPDATE_KO,"evp_digestupdate_contract";
      S2N_HSEE_MD_FINAL_KO,"evp_digestfinal_ex_contract";
      S2N_HSEE_MD_XOF_KO,"evp_digestfinalxof_contract"]);;

(* ----------------------------------------------------------------------- *)
(* The blocks of the handler as the regions of the carved allocator: the   *)
(* six blocks are apart from each other and from the environment, and the  *)
(* model with them carved out has the contracts of malloc and free         *)
(* (S2N_HSEE_CARVES_MODEL).                                                *)
(* ----------------------------------------------------------------------- *)

let HSEE_CV_PAIRS_TAC =
  hsl_with_asm (hsl_asm_is `PAIRWISE nonoverlapping ((live:H->(int64#num)list)
    (h:H))`) (fun pw ->
  hsl_with_asm (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
    "PAIRWISE" &&
                                free_in `sec:int64` (concl th) with _ -> false)
   (fun dist ->
    let ds = CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV)
               (REWRITE_RULE[PAIRWISE; ALL] dist)) in
    W(fun (asl,_) ->
      let memof (p,n) =
        snd(find (fun (_,th) -> try concl th =
           mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                           mk_pair(p,n)), `(live:H->(int64#num)list) (h:H)`)
           with _ -> false) asl) in
      let rec pairs l = match l with
          [] -> []
        | x::rest -> map (fun y -> (x,y)) rest @ pairs rest in
      MAP_EVERY (fun ((p,n),(q,m)) ->
        let neq = tryfind (fun th ->
          if concl th = mk_neg(mk_eq(p,q)) then th else failwith "no") ds in
        let neq' = MP (SPECL [p;q;n;m] S2N_HSEE_PAIR_NE) neq in
        ASSUME_TAC (MATCH_MP S2N_HSL_PAIRWISE_NONOV
          (CONJ pw (CONJ (memof (p,n)) (CONJ (memof (q,m)) neq')))))
       (pairs hsee_cv_blocks))));;

let hsee_cv_nowrap_tac x =
  hsl_with_asm (hsl_asm_is
    `ALL (\(a:int64,n:num). val a + n < 2 EXP 64) (regions:(int64#num)list)`)
   (fun allr ->
  W(fun (asl,_) ->
    let ex = snd(find (fun (_,th) -> hsl_is_ex_contained x th) asl) in
    MATCH_ACCEPT_TAC (MATCH_MP S2N_HSL_EX_NOWRAP (CONJ ex allr))));;

(* ALL (nonoverlapping r) (carves blocks regions): r is one of the blocks,  *)
(* or apart from the regions of the allocator, or inside such a region     *)

let rec HSEE_CARVES_TAC depth : tactic =
  let blk =
    MATCH_MP_TAC S2N_HSEE_CARVES_BLOCK THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[MEM; PAIR_EQ] THEN NO_TAC] in
  let apart =
    MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC in
  FIRST [blk THEN NO_TAC; apart THEN NO_TAC;
    (fun (asl,w) ->
       let r = rand(rand(rator w)) in
       if depth = 0 then failwith "HSEE_CARVES_TAC" else
       tryfind (fun (_,th) ->
         if hsee_is_contained_of r th then
           (MATCH_MP_TAC S2N_HSEE_ALL_NOV_CONT THEN
            EXISTS_TAC (rand(concl th)) THEN
            CONJ_TAC THENL [ACCEPT_TAC th; HSEE_CARVES_TAC (depth - 1)])
             (asl,w)
         else failwith "no") asl)];;

let hsee_cv_nov0_tac =
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,1))
    (regions:(int64#num)list)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_ALL_NOV_CONT THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`word 0:int64`; `0`; `1`; `4096`] S2N_HSL_CONTAINED_OFF)
       THEN
      REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

let hsee_cv_okbl_tac =
  SUBGOAL_THEN (subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
                      `s2n_hsee_carves_ok bl`) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsee_carves_ok] THEN CONV_TAC(DEPTH_CONV let_CONV) THEN
    REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           FIRST (map hsee_cv_nowrap_tac
             [`conn:int64`; `hs:int64`; `bdata:int64`; `config:int64`;
              `cak:int64`; `pkey:int64`]) THEN NO_TAC;
           hsl_with_asm (hsl_asm_is `~(tr:tls_ev list = []) ==> 4 <=
             val(bsize:int32)`) (fun f ->
           hsl_with_asm (hsl_asm_is `~(tr:tls_ev list = [])`) (fun ne ->
             MP_TAC(MP f ne) THEN ARITH_TAC))];
    ALL_TAC];;

let hsee_cv_novea_tac =
  SUBGOAL_THEN (subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
                `ALL (nonoverlapping (ea:int64,el:num)) bl`) ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 1; ALL_TAC];;

let hsee_cv_carve_tac =
  hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
  hsl_with_asm (fun th -> hsl_is_app "malloc_contract_ib" th &&
    not(is_forall(concl th))) (fun mc ->
  hsl_with_asm (fun th -> hsl_is_app "free_contract_ib" th &&
    not(is_forall(concl th))) (fun fc ->
  hsl_with_asm (hsl_asm_is `ALL (nonoverlapping (word 0:int64,1))
    (regions:(int64#num)list)`) (fun n0 ->
  hsl_with_asm (hsl_asm_is (subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
    `s2n_hsee_carves_ok bl`)) (fun ok ->
  hsl_with_asm (hsl_asm_is (subst [hsee_cv_bl_tm,`bl:(int64#num)list`] `ALL
    (nonoverlapping (ea:int64,el:num)) bl`)) (fun ne ->
    let th = MATCH_MP S2N_HSEE_CARVES_MODEL
               (end_itlist CONJ [am; mc; fc; n0; ok; ne]) in
    let m = CONJUNCT1 th and ib = CONJUNCT1(CONJUNCT2 th)
    and fi = CONJUNCT2(CONJUNCT2 th) in
    MAP_EVERY ASSUME_TAC
      [m; MATCH_MP ALLOC_IB_MALLOC_OLD (CONJ m ib);
          MATCH_MP ALLOC_IB_FREE_OLD (CONJ m fi)]))))));;

(* ----------------------------------------------------------------------- *)
(* Containment facts and a few consequences of the entry state: the stack  *)
(* window of the theorem inside the window of the contract, small regions  *)
(* inside the blocks that hold them, the mode of the connection (server),  *)
(* the write cursor (4) and the size of the buffer.                        *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_cfacts_tac =
  SUBGOAL_THEN `contained (word_sub (sp:int64) (word (sk + 2992)),sk + 2992)
                  (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [HSEE_USE [`2992 <= n`] THEN ARITH_TAC;
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      HSEE_USE [`sk + n <= val(sp:int64)`] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word 0:int64,1) (word 0:int64,4096)` ASSUME_TAC
    THENL
   [MP_TAC(SPECL [`word 0:int64`; `0`; `1`; `4096`] S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun tm ->
     SUBGOAL_THEN tm ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_HSEE_CONTAINED_HEAD THEN ARITH_TAC; ALL_TAC])
   [`contained (sec:int64,8) (sec,952)`;
    `contained (config:int64,376) (config,552)`;
    `contained (cak:int64,16) (cak,88)`;
    `contained (pkey:int64,24) (pkey,48)`] THEN
  (* the field of the PRF of the suite is apart from the regions the handler *)
  (* writes: the facts of the gap, with the ghost of the suite              *)
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add sec (word 0))) s = cs`) (fun g ->
  hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
      can (find_term (fun t ->
        t = `word_add (read (memory :> bytes64 sec) s) (word 96)`))
        (concl th)) (fun c ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[REWRITE_RULE[WORD_ADD_0] g; ALL] c))));;

let hsee_cv_mode_tac =
  hsl_with_asm (hsl_is_app "s2n_srv_fields_in") (fun th ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 92))) s = mode`) (fun gm ->
    let th' = CONJUNCT1(REWRITE_RULE[s2n_srv_fields_in; tls_g_tr] th) in
    ASSUME_TAC(TRANS (SYM gm) th')));;

let hsee_cv_wc_tac =
  SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is `wc = word 4:int32`) (fun e ->
      REWRITE_TAC[e; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN `4 <= val(bsize:int32)` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is `~(tr:tls_ev list = []) ==> 4 <=
     val(bsize:int32)`) (fun f ->
    hsl_with_asm (hsl_asm_is `~(tr:tls_ev list = [])`) (fun ne ->
      ACCEPT_TAC(MP f ne)));
    ALL_TAC] THEN
  SUBGOAL_THEN `52 <= val(bsize:int32)` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is `~(tr:tls_ev list = []) ==> 52 <=
     val(bsize:int32)`) (fun f ->
    hsl_with_asm (hsl_asm_is `~(tr:tls_ev list = [])`) (fun ne ->
      ACCEPT_TAC(MP f ne)));
    ALL_TAC];;

let hsee_cv_async_tac =
  hsl_with_asm (hsl_is_app "s2n_cfg_ok") (fun th ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 8))) s = config`) (fun gc ->
    let th' = REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF; gc] th in
    let c = find (fun c -> concl c =
      `read (memory :> bytes64 (word_add config (word 368))) s = word 0`)
      (CONJUNCTS th') in
    ASSUME_TAC c));;

let hsee_cv_reset_tac =
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    ASSUME_TAC(MATCH_MP S2N_HSEE_CV_ENV_RESET th));;

(* ----------------------------------------------------------------------- *)
(* The antecedent of the theorem of the handler, conjunct by conjunct.     *)
(* The callee contracts of the keys (the discharge lemmas of the proofs of *)
(* s2n_tls13_keys_from_conn and s2n_tls13_keys_free are for any decoder of *)
(* AWS-LC's region; the decoder of the theorem is the triple).             *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_tri = `:(int64->num option)#(int64->evp_sign_ctx option)#N`;;

let hsee_kfrom =
  INST_TYPE [hsee_cv_tri,`:K`] S2N_TLS13_KEYS_FROM_CONN_CV_CONTRACT_GCC13_O2;;

let hsee_kfree =
  INST_TYPE [hsee_cv_tri,`:K`] S2N_TLS13_KEYS_FREE_CV_CONTRACT_GCC13_O2;;

let hsee_cv_all_nov_tac =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let hsee_cv_prf45_tac =
  hsl_with_asm (hsl_asm_is `val(prf:int32) = 4 \/ val prf = 5`)
    (fun th -> DISJ_CASES_THEN SUBST1_TAC th);;

let hsee_cv_ha_tac =
  DISCH_TAC THEN hsee_cv_prf45_tac THEN
  REWRITE_TAC[s2n_hmac_hash_algs_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV;;

let hsee_cv_halg_hl_tac pick =
  hsl_with_asm (hsl_asm_is `val(halg:int32) = tls_scheme_halg (iana:int16)`)
   (fun e ->
    REWRITE_TAC[e] THEN
    MP_TAC(SPECL [`HL:num->num`; `iana:int16`] S2N_HSEE_SCHEME_HL) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(pick th)));;

let hsee_cv_repr_close_tac =
  MP_TAC(SPECL [hsee_cv_bl_tm; `heap_repr:H->armstate->bool`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`]
         S2N_HSEE_CARVES_REPR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MAP; FST] THEN
    hsl_with_asm (hsl_is_app "PAIRWISE") (fun th ->
      MP_TAC th THEN REWRITE_TAC[PAIRWISE; ALL] THEN CONV_TAC TAUT);
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let hsee_cv_cont_close_tac =
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `blk:int64#num` THEN DISCH_TAC THEN
  hsl_with_asm (hsl_asm_is
    `(\blk:int64#num. read (memory :> bytes blk) s) = cont`)
    (fun th -> REWRITE_TAC[GSYM th]);;

let hsee_cv_nov_all_tac =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;;

let hsee_cv_nov_mix_tac =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST [HSEE_CARVES_TAC 3; HSEE_NOV_TAC 3];;

let HSEE_CV_PRE_CLOSE_TAC : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (* ML-DSA is excluded: the signature algorithm is not 226 *)
    (DISCH_THEN(fun th ->
       hsl_with_asm (hsl_asm_is `~(val(sga:int32) = 226)`) (fun nth ->
         CONTR_TAC(MP (NOT_ELIM nth) th))) THEN NO_TAC);
    (* the contracts of the keys *)
    (MATCH_MP_TAC hsee_kfrom THEN REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC; hsee_cv_all_nov_tac; hsee_cv_ha_tac] THEN
     NO_TAC);
    (MATCH_MP_TAC hsee_kfree THEN REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC; hsee_cv_all_nov_tac] THEN NO_TAC);
    (* the results of the allocator are pairs *)
    (REWRITE_TAC[PAIR] THEN NO_TAC);
    (* the PRF of the suite: 4 or 5 *)
    (hsee_cv_prf45_tac THEN ARITH_TAC);
    (hsl_with_asm (hsl_asm_is
       `HL (val(prf:int32)) = tls_suite_hl (s2n_conn_suite conn s)`) (fun a ->
     hsl_with_asm (hsl_asm_is
       `EL (val(prf:int32)) s2n_hash_digest_sizes_gcc13_O2 =
        tls_suite_hl (s2n_conn_suite conn s)`) (fun b ->
       ACCEPT_TAC(TRANS a (SYM b)))));
    (* the transcript absorbed by the hash is that of the trace *)
    (hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun th ->
       REWRITE_TAC[th; S2N_ABSORBED_NIL]) THEN NO_TAC);
    (* the hash algorithm of the scheme *)
    (hsl_with_asm (hsl_asm_is
       `val(halg:int32) = tls_scheme_halg (iana:int16)`) (fun e ->
       REWRITE_TAC[e] THEN FIRST_ASSUM ACCEPT_TAC));
    hsee_cv_halg_hl_tac CONJUNCT1;
    hsee_cv_halg_hl_tac CONJUNCT2;
    (DISCH_THEN(fun th ->
       hsl_with_asm (hsl_asm_is `fips = word 0:byte`) (fun f ->
         MP_TAC(REWRITE_RULE[f; BIT_WORD_0] (CONJUNCT1 th)))) THEN
     REWRITE_TAC[] THEN NO_TAC);
    (* the blocks do not wrap around the address space *)
    FIRST (map (fun x -> hsee_cv_nowrap_tac x)
       [`conn:int64`; `hs:int64`; `bdata:int64`]);
    (* the scheme of the mode of the connection: the server's *)
    (hsl_with_asm (hsl_asm_is `mode = word 0:int32`) (fun e ->
       REWRITE_TAC[e; VAL_WORD_0] THEN NO_TAC));
    (* the room in handshake.io *)
    (HSEE_USE [`val(wc:int32) = 4`; `4 <= val(bsize:int32)`] THEN
     ARITH_TAC);
    (* the regions of the environment, the stack window and the blocks *)
    (REWRITE_TAC[ALLPAIRS] THEN REPEAT CONJ_TAC THEN
     HSEE_CARVES_TAC 3 THEN NO_TAC);
    (hsee_cv_nov_all_tac THEN NO_TAC);
    (hsee_cv_all_nov_tac THEN NO_TAC);
    (HSEE_CARVES_TAC 3 THEN NO_TAC);
    (hsee_cv_nov_mix_tac THEN NO_TAC);
    (* the allocator's state represents the memory, the live blocks *)
    (hsee_when (fun w -> hsee_fst_const w = "s2n_hsee_carves_repr")
       hsee_cv_repr_close_tac THEN NO_TAC);
    (hsee_when (fun w -> hsee_fst_const w = "ALL")
       hsee_cv_cont_close_tac THEN NO_TAC)];;
(* ----------------------------------------------------------------------- *)
(* The frame of the contract from that of the theorem: the stack window is *)
(* widened, the regions of the frame are inside the blocks that the        *)
(* allocator's regions have or inside the regions of the allocator, and    *)
(* the regions of the carved allocator are inside those of the original    *)
(* one.                                                                    *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_is_frame th =
  hsl_is_app "MAYCHANGE" th && hsl_is_app "X18" th &&
  (try rand(concl th) = `s':armstate` with _ -> false);;

let hsee_cv_L1 = subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
 `APPEND [word_sub (sp:int64) (word (sk + 2992)),sk + 2992; tlsb:int64,36;
          ka:int64,kl; word_add (conn:int64) (word 1900),8;
          word_add (bdata:int64) (word (val(wc:int32))),val(bsize:int32) - val
            wc;
          word_add (hs:int64) (word 440),24]
   (s2n_hsee_carves bl (regions:(int64#num)list))`;;

let hsee_cv_L2 =
 `APPEND [word_sub (sp:int64) (word (sk + n)),sk + n; tlsb:int64,36;
          ka:int64,kl; eloc:int64,4] (regions:(int64#num)list)`;;

let hsee_cv_mcmap l =
  subst [l,`LL:(int64#num)list`]
   `MAYCHANGE (MAP (\r. memory :> bytes r) LL)`;;



let rec hsee_disj_tac : tactic = fun g ->
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_ACCEPT_TAC CONTAINED_REFL;
         (DISJ1_TAC THEN hsee_disj_tac);
         (DISJ2_TAC THEN hsee_disj_tac)] g;;

let hsee_cv_frame_all_tm =
  subst [hsee_cv_L2,`L2:(int64#num)list`; hsee_cv_L1,`L1:(int64#num)list`]
   `ALL (\r:int64#num. EX (contained r) L2) L1`;;



let hsee_cv_fr l = subst [hsee_cv_mcmap l,`CC:armstate->armstate->bool`]
  `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, CC)
     (s:armstate) (s':armstate)`;;

let hsee_cv_frsub l1 l2 =
  subst [hsee_cv_mcmap l1,`C1:armstate->armstate->bool`;
         hsee_cv_mcmap l2,`C2:armstate->armstate->bool`]
  `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    (C1:armstate->armstate->bool))
   subsumed
   (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    (C2:armstate->armstate->bool))`;;

let hsee_cv_goal_frame =
 `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [memory :> bytes (word_sub (sp:int64) (word (sk + n)),sk + n);
              memory :> bytes (tlsb:int64,36); memory :> bytes (ka:int64,kl);
              memory :> bytes (eloc:int64,4)] ,,
   MAYCHANGE (MAP (\r. memory :> bytes r) (regions:(int64#num)list)))
  (s:armstate) (s':armstate)`;;

let hsee_cv_ex_small =
  [`(word_add (conn:int64) (word 1900),8)`, `(conn:int64,4280)`;
   `(word_add (hs:int64) (word 440),24)`, `(hs:int64,496)`;
   `(word_add (bdata:int64) (word (val(wc:int32))),val(bsize:int32) - val wc)`,
   `(bdata:int64,val(bsize:int32))`];;

let HSEE_CV_FRAME_TAC =
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1900),8) (conn,4280)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (hs:int64) (word 440),24) (hs,496)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (bdata:int64) (word (val(wc:int32))),
                           val(bsize:int32) - val wc) (bdata,val bsize)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THENL
     [HSEE_USE [`val(wc:int32) = 4`; `4 <= val(bsize:int32)`] THEN ARITH_TAC;
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun (small,big) ->
     SUBGOAL_THEN (subst [small,`SM:int64#num`] `EX (contained SM)
                          (regions:(int64#num)list)`) ASSUME_TAC THENL
      [MP_TAC(ISPECL [small; big; `regions:(int64#num)list`]
                S2N_HSL_EX_CONTAINED_SUB) THEN ASM_REWRITE_TAC[];
       ALL_TAC])
   hsee_cv_ex_small THEN
  SUBGOAL_THEN hsee_cv_frame_all_tm ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[ALL; S2N_HSEE_EX_APPEND; EX] THEN REPEAT CONJ_TAC THEN
      hsee_disj_tac;
      MATCH_MP_TAC ALL_IMP THEN
      EXISTS_TAC `\r:int64#num. EX (contained r) (regions:(int64#num)list)`
        THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
       [REWRITE_TAC[S2N_HSEE_EX_APPEND] THEN MESON_TAC[];
        MP_TAC(SPECL [hsee_cv_bl_tm; `regions:(int64#num)list`]
                 S2N_HSEE_CARVES_ALL_EX) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN (hsee_cv_fr hsee_cv_L1) ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if hsee_cv_is_frame th && has_const_named "MAP"
     (concl th)
                          then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[S2N_HSEE_MAYCHANGE_APPEND; MAP; MAYCHANGE; SEQ_ID;
                GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN (hsee_cv_frsub hsee_cv_L1 hsee_cv_L2) ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
    MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
    MATCH_MP_TAC S2N_HSEE_MAYCHANGE_SUB THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN hsee_cv_goal_frame ASSUME_TAC THENL
   [MP_TAC(MATCH_MP S2N_HSL_SUBSUME_APPLY
      (CONJ (ASSUME (hsee_cv_fr hsee_cv_L1))
            (ASSUME (hsee_cv_frsub hsee_cv_L1 hsee_cv_L2)))) THEN
    REWRITE_TAC[S2N_HSEE_MAYCHANGE_APPEND; MAP; MAYCHANGE; SEQ_ID;
                GSYM SEQ_ASSOC];
    ALL_TAC];;

(* ----------------------------------------------------------------------- *)
(* The state after the call: the status of the asynchronous state (0: the  *)
(* signature is made), the frame as facts, the state of the hash           *)
(* workspace, the allocator's new heap.                                    *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_st0_tac =
  hsl_with_asm (hsl_asm_is `st0 = word 0:int32`) (fun e ->
    let v0 = REWRITE_RULE[VAL_WORD_0] (AP_TERM `val:int32->num` e) in
    FIRST_X_ASSUM(fun th ->
      if hsee_cv_is_frame th then
        ASSUME_TAC(REWRITE_RULE[v0; ARITH_EQ; COND_CLAUSES] th)
      else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if has_const_named "COND" (concl th) && hsl_is_app "X0" th &&
         not(hsl_is_app "MAYCHANGE" th)
      then ASSUME_TAC(REWRITE_RULE[v0; ARITH_EQ; COND_CLAUSES] th)
      else NO_TAC));;

let hsee_cv_choose_tac =
  FIRST_X_ASSUM(fun th ->
    if is_exists(concl th) then
      X_CHOOSE_THEN `m':num` (X_CHOOSE_THEN `h':H` (fun th2 ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS th2))) th
    else NO_TAC);;

let hsee_cv_ctx0_tac =
  hsl_with_asm (fun th -> try
      fst(dest_const(fst(strip_comb(concl th)))) =
        "s2n_handshake_hashes_gcc13_O2" &&
      rand(concl th) = `s:armstate` with _ -> false) (fun th ->
    let ws = MATCH_MP S2N_HSL_HH_WS th in
    let ws' = REWRITE_RULE[s2n_hash_state_gcc13_O2] ws in
    let c = find (fun c -> try
        is_eq(concl c) && rand(concl c) = `(ctx:num->int64) 0` with _ -> false)
      (CONJUNCTS ws') in
    ASSUME_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] c));;

let hsee_cv_carved_repr_tm =
  subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
   `s2n_hsee_carves_repr (heap_repr:H->armstate->bool)
      (live:H->(int64#num)list) bl (h':H) (s':armstate)`;;

let hsee_cv_repr_tac =
  hsl_with_asm (hsl_asm_is hsee_cv_carved_repr_tm) (fun rp ->
    MP_TAC(SPECL [hsee_cv_bl_tm; `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `h':H`; `s':armstate`]
             S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAP; FST] THEN
      hsl_with_asm (fun th -> hsl_is_app "PAIRWISE" th &&
                              can (find_term (fun t -> t = `sec:int64`)) (concl
                                th))
       (fun th -> MP_TAC th THEN REWRITE_TAC[PAIRWISE; ALL] THEN
                  CONV_TAC TAUT);
      ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS(EQ_MP th rp))));;

let hsee_cv_live_h'_tac =
  hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
  hsl_with_asm (hsl_asm_is `(heap_repr:H->armstate->bool) (h':H)
    (s':armstate)`) (fun hr' ->
    let a1 = CONJUNCT1(REWRITE_RULE[allocator_model] am) in
    let r = MP (SPECL [`h':H`; `s':armstate`] a1) hr' in
    MAP_EVERY ASSUME_TAC (CONJUNCTS r)));;

let hsee_cv_allmem_h_tac =
  SUBGOAL_THEN (subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
     `ALL (\x:int64#num. MEM x ((live:H->(int64#num)list) (h:H))) bl`)
       ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let hsee_cv_memeq_tac =
  SUBGOAL_THEN `!x:int64#num. MEM x ((live:H->(int64#num)list) (h':H)) <=>
                              MEM x (live (h:H))` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [hsee_cv_bl_tm; `live:H->(int64#num)list`; `h:H`;
                        `h':H`] S2N_HSEE_LIVE_EQ) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let hsee_cv_cases_tac =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && hsl_is_app "X0" th then
      DISJ_CASES_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `sg:byte list` (X_CHOOSE_THEN `rnd:num` (fun t ->
             MAP_EVERY ASSUME_TAC (CONJUNCTS t)))))
        ASSUME_TAC th
    else NO_TAC);;

(* ----------------------------------------------------------------------- *)
(* The signature, the header, the written bytes and the cursors of the     *)
(* successful outcome: the fields of the connection and the first four     *)
(* bytes of handshake.io are kept by the frame of the theorem (a list of   *)
(* regions apart from them), and the footprint hypothesis of the foot      *)
(* gives the rest of the invariant.                                        *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_k8 = CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP)
and hsee_cv_k64 = CONJUNCT1 S2N_HSL_FRAME_KEEP
and hsee_cv_k32 = CONJUNCT1(CONJUNCT2 S2N_HSL_FRAME_KEEP);;

let hsee_cv_c1_asm =
  hsl_with_asm (hsl_asm_is (hsee_cv_fr hsee_cv_L1)) ACCEPT_TAC;;

let hsee_cv_nov_w_tac =
  REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN
  FIRST [HSEE_NOV_TAC 3; HSEE_CARVES_TAC 3];;

let hsee_cv_contained_field k m =
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`; mk_small_numeral m,`m:num`]
    `contained (word_add (conn:int64) (word k),(m:num)) (conn,4280)`)
   ASSUME_TAC THENL [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC;
                     ALL_TAC];;

let hsee_cv_kept64 k =
  hsee_cv_contained_field k 8 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes64 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes64 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_cv_L1;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_cv_k64) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [hsee_cv_nov_w_tac; hsee_cv_c1_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_cv_kept32 k =
  hsee_cv_contained_field k 4 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes32 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes32 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_cv_L1;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_cv_k32) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [hsee_cv_nov_w_tac; hsee_cv_c1_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_cv_nowrap_facts_tac =
  SUBGOAL_THEN `val(conn:int64) + 4280 <= 2 EXP 64` ASSUME_TAC THENL
   [hsee_cv_nowrap_tac `conn:int64`; ALL_TAC] THEN
  SUBGOAL_THEN `val(hs:int64) + 496 <= 2 EXP 64` ASSUME_TAC THENL
   [hsee_cv_nowrap_tac `hs:int64`; ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64` ASSUME_TAC
    THENL
   [hsee_cv_nowrap_tac `bdata:int64`; ALL_TAC];;

let hsee_cv_hdr_tac =
  SUBGOAL_THEN `contained (bdata:int64,4) (bdata,val(bsize:int32))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`bdata:int64`; `0`; `4`; `val(bsize:int32)`]
             S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    HSEE_USE [`4 <= val(bsize:int32)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(bdata:int64,4)) s' =
                read (memory :> bytes(bdata,4)) s` ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_cv_L1; `bdata:int64`; `4`; `s:armstate`;
                  `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL_APPEND; ALL] THEN
        hsl_with_asm (hsl_asm_is `val(wc:int32) = 4`) (fun th ->
          REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THENL
         [HSEE_NOV_TAC 3; HSEE_NOV_TAC 3; HSEE_NOV_TAC 3; HSEE_NOV_TAC 3;
          MATCH_MP_TAC S2N_HSEE_NOV_HEAD THEN
          EXISTS_TAC `val(bsize:int32)` THEN
          REPEAT CONJ_TAC THENL
           [ARITH_TAC;
            HSEE_USE [`52 <= val(bsize:int32)`] THEN ARITH_TAC;
            HSEE_USE [`52 <= val(bsize:int32)`] THEN ARITH_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          HSEE_NOV_TAC 3; HSEE_CARVES_TAC 3];
        hsee_cv_c1_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* ----------------------------------------------------------------------- *)
(* The two facts of the key and the chain that the gap had (D1b-iv): every *)
(* key of the configuration has a size of at most 17405 (the last conjunct *)
(* of s2n_lib_prims), and the chain of the last Certificate message of the *)
(* trace is the chain of every certificate that the stored pointer selects *)
(* (the second conjunct of s2n_int_choice, whose antecedent the abstract   *)
(* machine gives: S2N_HSEE_CV_HAS_CERT).                                   *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_d4_tac =
  W(fun (asl,_) ->
    let gs = hsee_cv_gs asl in
  hsl_with_asm (hsl_is_app "s2n_int_choice") (fun chth ->
  hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
  hsl_with_asm (hsl_is_app "tls_srv_next_event") (fun nx ->
  hsl_with_asm (hsl_is_app "s2n_lib_prims") (fun lp ->
    let ch = MP (REWRITE_RULE[s2n_int_choice; LET_DEF; LET_END_DEF] chth) ne in
    let tie' = REWRITE_RULE gs
      (find (fun t -> is_imp(concl t) && has_const_named "tls_ms_cert"
                        (concl t)) (CONJUNCTS ch)) in
    let hc = MATCH_MP S2N_HSEE_CV_HAS_CERT
               (REWRITE_RULE[S2N_HSEE_SEND_EV_CV] nx) in
    let both = MP tie' hc in
    let al = CONJUNCT2 both in
    let gp = REWRITE_RULE[tls_g_tr]
      (CONV_RULE(DEPTH_CONV BETA_CONV)
        (EQ_MP (SYM (ISPECL [rand(rator(concl al)); rand(concl al)]
                            ALL_MEM)) al)) in
    let cs = CONJUNCTS(REWRITE_RULE[s2n_lib_prims] lp) in
    let kth = find (fun t -> concl t =
      `!k. val((ksz:num->int32) k) <= 17405`) cs in
    let kb = MP (ISPECL [`ksz:num->int32`; `tls_cfg_certs cfg`]
                   S2N_HSEE_KSZ_ALL) kth in
    MAP_EVERY ASSUME_TAC [gp; kb])))));;

(* the facts that the gap had and the invariant gives: the live blocks of   *)
(* the configuration, the chain and key and its private key (s2n_int_heap),  *)
(* the private key and the configuration (s2n_cfg_ok)                        *)

let hsee_cv_gapfacts_tac =
  W(fun (asl,_) ->
    let gs = hsee_cv_gs asl in
  hsl_with_asm (hsl_asm_is
    `MEM cert (s2n_certs_at (s2n_default_certs config s) (tls_cfg_certs cfg)
      cak)`)
   (fun memat ->
  hsl_with_asm (hsl_is_app "s2n_cfg_ok") (fun cok ->
  hsl_with_asm (hsl_is_app "s2n_int_heap") (fun hp ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 8))) s = config`)
   (fun gcfg ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add cak (word 8))) s = pkey`)
   (fun gpk ->
  hsl_with_asm (hsl_asm_is `read (memory :> bytes64 pkey) s = epk`)
   (fun gepk ->
    X_CHOOSE_THEN `ts:num` (fun memt ->
      let sp1 = ISPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                        `live:H->(int64#num)list`; `h:H`;
                        `tls_ev_msgs tr`; `s:armstate`; `config:int64`;
                        `cak:int64`; `pkey:int64`; `ts:num`]
                       S2N_HSEE_HEAP_BLOCKS in
      let hb = MP (MP (MP (MP sp1 gcfg) gpk) memt) hp in
      let sp2 = ISPECL [`pc:num`; `conn:int64`; `s:armstate`; `ts:num`;
                        `cak:int64`; `config:int64`; `pkey:int64`;
                        `epk:int64`] S2N_HSEE_CFG_OK_PKEY in
      let ok = MP (MP (MP (MP (MP sp2 gcfg) gpk) gepk) memt) cok in
      let sp3 = ISPECL [`pc:num`; `conn:int64`; `s:armstate`;
                        `config:int64`] S2N_HSEE_CFG_OK_VFY in
      let vf = MP (MP sp3 gcfg) cok in
      MAP_EVERY ASSUME_TAC
        (map (REWRITE_RULE gs)
           (CONJUNCTS hb @ CONJUNCTS ok @ CONJUNCTS vf)))
    (MATCH_MP S2N_HSEE_CERTS_AT_MEM memat))))))));;

let hsee_cv_gap_inst_tac =
  hsl_with_asm (fun th -> is_forall(concl th) &&
      has_const_named "s2n_certs_at" (concl th) &&
      has_const_named "tls_cert_chain" (concl th)) (fun gp ->
  hsl_with_asm (hsl_asm_is
    `MEM cert (s2n_certs_at (s2n_default_certs config s) (tls_cfg_certs cfg)
      cak)`)
   (fun mem ->
  hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
      can (find_term (fun t -> t = `ksz:num->int32`)) (concl th) &&
      has_const_named "tls_cfg_certs" (concl th)) (fun kb ->
  hsl_with_asm (hsl_is_app "s2n_int_hio") (fun hio ->
  hsl_with_asm (hsl_asm_is `~(tls_nfin (tls_ev_msgs tr) = 2)`) (fun nf ->
  hsl_with_asm (hsl_asm_is `wc = word 4:int32`) (fun w4 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun gbs ->
    let tie = REWRITE_RULE[tls_g_tr] (MP (SPEC `cert:tls_cert` gp) mem) in
    let memc = MATCH_MP S2N_HSEE_CERTS_AT_MEM_CS mem in
    let kz = CONV_RULE BETA_CONV
      (MP (SPEC `cert:tls_cert`
            (EQ_MP (SYM (ISPECL [rand(rator(concl kb)); rand(concl kb)]
                                ALL_MEM)) kb)) memc) in
    let cap = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                         `tls_ev_msgs tr`; `s:armstate`] S2N_HSEE_HIO_CAP)
                 (CONJ (REWRITE_RULE[tls_g_tr] hio) nf) in
    MAP_EVERY ASSUME_TAC [tie; kz; REWRITE_RULE[gbs] cap] THEN
    SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
     [REWRITE_TAC[w4] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `val((ksz:num->int32) (tls_cert_key cert)) < 2 EXP 16`
     ASSUME_TAC THENL
     [HSEE_USE [`val((ksz:num->int32) (tls_cert_key cert)) <= 17405`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(wc:int32) + 4 + val((ksz:num->int32) (tls_cert_key
                    cert)) <= val(bsize:int32)` ASSUME_TAC THENL
     [HSEE_USE [`val(wc:int32) = 4`; `17413 <= val(bsize:int32)`;
                `val((ksz:num->int32) (tls_cert_key cert)) <= 17405`] THEN
      ARITH_TAC;
      ALL_TAC])))))));;

let hsee_cv_siglen_tac =
  SUBGOAL_THEN `LENGTH (sg:byte list) < 2 EXP 16` ASSUME_TAC THENL
   [HSEE_USE [`LENGTH (sg:byte list) <= val((ksz:num->int32) (tls_cert_key
     cert))`;
              `val((ksz:num->int32) (tls_cert_key cert)) < 2 EXP 16`] THEN
    ARITH_TAC;
    ALL_TAC];;

let hsee_cv_W = subst [hsee_cv_bl_tm,`bl:(int64#num)list`]
 `APPEND [word_sub (sp:int64) (word (sk + n)),sk + n; tlsb:int64,36;
          ka:int64,kl; word_add (conn:int64) (word 1900),8;
          word_add (bdata:int64) (word (val(wc:int32))),val(bsize:int32) - val
            wc;
          word_add (hs:int64) (word 440),24]
   (s2n_hsee_carves bl (regions:(int64#num)list))`;;

let hsee_cv_ag_tac =
  SUBGOAL_THEN (subst [hsee_cv_W,`W:(int64#num)list`]
    `!a:int64. ALL (nonoverlapping (a,1)) W
               ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`)
   ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL_APPEND; ALL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [hsee_cv_L1; `a:int64`; `s:armstate`; `s':armstate`]
             hsee_cv_k8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC; HSEE_NOV_TAC 3];
        hsee_cv_c1_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the relations R of the foot at the final state *)

let hsee_cv_rs1_tac =
  hsl_with_asm (fun th -> try concl th =
     `read (memory :> bytes64 (word_add hs (word (440 + 32)))) s =
       (ctx:num->int64) 0`
     with _ -> false) (fun c0 ->
  hsl_with_asm (hsl_asm_is `read (memory :> bytes(ka,kl)) s' = m'`) (fun mk ->
  hsl_with_asm (fun th -> hsl_is_app "evp_sign_frame" th) (fun ef ->
    ASSUME_TAC(REWRITE_RULE[GSYM c0; GSYM mk] ef))));;

let hsee_cv_rs2_tac =
  hsl_with_asm (fun th -> try concl th =
     `read (memory :> bytes64 (word_add hs (word (440 + 32)))) s =
       (ctx:num->int64) 0`
     with _ -> false) (fun c0 ->
  hsl_with_asm (hsl_asm_is `read (memory :> bytes(ka,kl)) s' = m'`) (fun mk ->
  hsl_with_asm (hsl_asm_is `val(prf:int32) = tls_suite_prf (s2n_conn_suite conn
    s)`) (fun pe ->
  hsl_with_asm (fun th -> try
      fst(dest_const(fst(strip_comb(concl th)))) =
        "s2n_handshake_hashes_gcc13_O2" &&
      rand(concl th) = `s':armstate` with _ -> false) (fun hh ->
    let ws = MATCH_MP S2N_HSL_HH_WS hh in
    let ws' = CONV_RULE(DEPTH_CONV BETA_CONV) ws in
    ASSUME_TAC(REWRITE_RULE[GSYM c0; GSYM mk; pe; COND_CLAUSES] ws')))));;

let hsee_cv_rs3_tac =
  hsl_with_asm (hsl_asm_is `(\blk:int64#num. read (memory :> bytes blk) s) =
    cont`) (fun ce ->
  hsl_with_asm (fun th -> try
     hsl_is_app "ALL" th && has_const_named "s2n_hsee_carves_live" (concl th)
       &&
     can (find_term (fun t -> t = `cont:int64#num->num`)) (concl th) &&
     can (find_term (fun t -> t = `s':armstate`)) (concl th)
     with _ -> false) (fun al ->
    ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (REWRITE_RULE[GSYM ce] al))));;

let hsee_cv_jrest_tac =
  hsl_with_asm (fun th -> hsl_is_app "s2n_hsl_blind2" th &&
                          not(has_const_named "s2n_hsee_cv_blocks" (concl th)))
   (fun bl ->
    MP_TAC(SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind2] bl)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_TAC);;

let hsee_cv_body = `tls_certificate_verify (iana:int16,sg:byte list)`;;
let hsee_cv_m =
 `tls_handshake (tls_msg_certificate_verify,
                 tls_certificate_verify (iana:int16,sg:byte list))`;;
let hsee_cv_r = `HandshakeEvent SendCertificateVerify`;;

let HSEE_CV_LEGAL_TAC =
  hsl_with_asm (hsl_asm_is `P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
    dps`)
   (fun pe ->
  hsl_with_asm (hsl_asm_is `tls_sent_sh (tls_ev_msgs tr)`) (fun ssh ->
  hsl_with_asm (hsl_is_app "s2n_int_choice") (fun chc ->
  hsl_with_asm (hsl_asm_is `val(prf:int32) = tls_suite_prf (s2n_conn_suite conn
    s)`)
   (fun pv ->
  hsl_with_asm (hsl_asm_is `mode = word 0:int32`) (fun m0 ->
  hsl_with_asm (hsl_asm_is `~(val(sga:int32) = 226)`) (fun nsga ->
  hsl_with_asm (hsl_asm_is `val(halg:int32) = tls_scheme_halg (iana:int16)`)
   (fun hv ->
  hsl_with_asm (fun th -> concl th = `val(sga:int32) = 224 \/ val sga = 225 <=>
    tls_scheme_pss (iana:int16)`)
   (fun pss ->
  hsl_with_asm (hsl_asm_is `tls_ms_ch (tls_ev_msgs tr) = SOME ch`) (fun hch ->
  hsl_with_asm (hsl_asm_is `tls_cert_legal cfg ch cert iana`) (fun legal ->
  hsl_with_asm (fun th -> try
      concl th = `tls_opt_chain (tls_ms_cert (tls_ev_msgs tr)) = tls_cert_chain
        cert`
      with _ -> false) (fun chain ->
  hsl_with_asm (hsl_asm_is `(sg:byte list) =
     (SIGN:evp_sign_ctx->byte list->num->byte list)
     (s2n_pkey_evp_sign_ctx_gcc13_O2 dps (tls_cert_key cert) (sga:int32)
        (val(halg:int32)))
     (H (val halg) (APPEND (if val sga = 226 then [] else [])
        (tls_certificate_verify_content (~(val(mode:int32) = 1))
           (tls_transcript_hash (H (val(prf:int32))) (tls_ev_msgs tr)))))
     (rnd:num)`)
   (fun sge ->
  hsl_with_asm (hsl_asm_is `LENGTH (sg:byte list) < 2 EXP 16`) (fun slen ->
  hsl_with_asm (hsl_asm_is `tls_inv_abs P cfg (TlsGhost ss tr [] ri ro R rest S
    inp)`) (fun inv0 ->
  hsl_with_asm (hsl_asm_is `tls_prefix_len (tls_ev_msgs tr)`) (fun plen ->
  hsl_with_asm (hsl_asm_is `tls_srv_next_event tr (s2n_hsl_send_ev
    tls_msg_certificate_verify F)`) (fun nx ->
    let (_,args) = strip_comb (rand(concl pe)) in
    let ste = MATCH_MP S2N_HSL_CONN_SUITE_MS (CONJ ssh chc) in
    let pv' = REWRITE_RULE[ste] pv in
    let v0 = REWRITE_RULE[VAL_WORD_0] (AP_TERM `val:int32->num` m0) in
    let sge' = REWRITE_RULE[v0; ARITH_EQ] sge in
    let sig0 = SPECL (args @ [`\(a:num) (k:num). []:byte list`;
                              `cert:tls_cert`; `iana:int16`; `sga:int32`;
                              `halg:int32`; `val(prf:int32)`;
                              `tls_ms_suite (tls_ev_msgs tr)`;
                              `tls_ev_msgs tr`; `rnd:num`; `sg:byte list`])
                 S2N_HSEE_CV_SIG_OK in
    let sig1 = CONV_RULE(DEPTH_CONV BETA_CONV) sig0 in
    let sigf = MP sig1 (end_itlist CONJ [nsga; hv; pss; pv'; sge']) in
    let sigf' = REWRITE_RULE[GSYM pe] sigf in
    let wfs = MP (SPECL [`iana:int16`; `sg:byte list`] S2N_HSEE_CV_WF) slen in
    let cvok = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_ev_msgs tr`;
                          `ch:tls_client_hello`; `cert:tls_cert`;
                          `iana:int16`; `sg:byte list`] S2N_HSEE_CV_CVOK)
                (end_itlist CONJ [hch; legal; chain; sigf'; slen]) in
    let ok = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                        `tls_ev_msgs tr`; `iana:int16`; `sg:byte list`]
                   S2N_HSEE_CV_OK)
               (CONJ (CONJUNCT1 wfs) (CONJ (CONJUNCT2 wfs) cvok)) in
    let ev = MP (SPEC hsee_cv_body S2N_HSEE_CV_EVENT) (CONJUNCT2 wfs) in
    let nonh = SPEC hsee_cv_body S2N_HSEE_CV_NONHELLO in
    let inv = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                         `tr:tls_ev list`; `ri:tls_rec list`;
                         `ro:tls_rec list`; `R:byte list`;
                         `rest:byte list`; `S:byte list`; `inp:byte list`;
                         hsee_cv_m; hsee_cv_r] TLS_INV_ABS_MSG_FLIGHT)
                (end_itlist CONJ [inv0;
                   REWRITE_RULE[S2N_HSEE_SEND_EV_CV] nx; ev; nonh; plen; ok])
                     in
    MAP_EVERY ASSUME_TAC [sigf'; wfs; ok; inv; ev]))))))))))))))));;

let hsee_cv_stuffer_facts_tac =
  W(fun (asl,_) ->
    let gs = hsee_cv_gs asl in
  hsl_with_asm (hsl_asm_is
    `s2n_int_stuffer (word_add (conn:int64) (word 1872))
       (live:H->(int64#num)list) (h:H) (s:armstate)`) (fun th ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE gs (hsee_norm_stuffer_rule th)))));;

let hsee_cv_kept8 k =
  hsee_cv_contained_field k 1 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes8 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes8 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_cv_L1;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_cv_k8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [hsee_cv_nov_w_tac; hsee_cv_c1_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_cv_kept8_1908 = hsee_cv_kept8 1908;;

let hsee_cv_post_io_tac =
  hsl_with_asm (hsl_asm_is `LENGTH (sg:byte list) < 2 EXP 16`) (fun slen ->
  let clen = MP (SPECL [`iana:int16`; `sg:byte list`] S2N_HSEE_CV_LENGTH) slen
    in
  REWRITE_TAC[s2n_srv_io_hmsg; s2n_srv_io_msg] THEN
  CONJ_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1896))) s' =
       read (memory :> bytes32 (word_add conn (word 1896))) s`)
     (fun kept ->
      hsl_with_asm (hsl_asm_is
        `read (memory :> bytes32 (word_add conn (word 1896))) s = word 0`)
       (fun z -> REWRITE_TAC[kept; z]));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [hsl_with_asm (fun th ->
       try is_eq(concl th) &&
           lhand(concl th) =
           `read (memory :> bytes32 (word_add conn (word 1900))) s'`
       with _ -> false) (fun wc' ->
      hsl_with_asm (hsl_asm_is `val(wc:int32) = 4`) (fun v4 ->
        REWRITE_TAC[wc'; v4; LENGTH_APPEND; clen] THEN
        CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN
        AP_TERM_TAC THEN ARITH_TAC));
    ALL_TAC] THEN
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`)
   (fun kept ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
     (fun gh ->
      REWRITE_TAC[kept; gh; LENGTH_APPEND; S2N_HSEE_BYTELIST_APPEND] THEN
      CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN
      REWRITE_TAC[clen] THEN
      CONJ_TAC THENL
       [hsl_with_asm (hsl_asm_is
          `read (memory :> bytes(bdata:int64,4)) s' =
           read (memory :> bytes(bdata,4)) s`) (fun hk ->
        hsl_with_asm (fun th ->
          try is_eq(concl th) && has_const_named "bytelist" (concl th) &&
              lhand(concl th) =
              `read (memory :> bytelist
                (read (memory :> bytes64 (word_add conn (word 1872))) s,
                 4)) s`
          with _ -> false) (fun pre ->
          ACCEPT_TAC(TRANS (MATCH_MP S2N_HSEE_BYTELIST_KEPT hk)
                           (REWRITE_RULE[gh] pre))));
        hsl_with_asm (fun th ->
          try is_eq(concl th) && has_const_named "bytelist" (concl th) &&
              has_const_named "tls_certificate_verify" (concl th) &&
              rand(lhand(concl th)) = `s':armstate`
          with _ -> false) (fun tl ->
          hsl_with_asm (hsl_asm_is `val(wc:int32) = 4`) (fun v4 ->
            ACCEPT_TAC(REWRITE_RULE[v4] tl)))])));;

let hsee_cv_len = `val(wc:int32) + 4 + LENGTH (sg:byte list)`;;

let hsee_cv_stuffer_tac =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`) (fun k1 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
   (fun g1 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s' =
     read (memory :> bytes32 (word_add conn (word 1880))) s`) (fun k2 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun g2 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1896))) s' =
     read (memory :> bytes32 (word_add conn (word 1896))) s`) (fun k3 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1896))) s = word 0`)
   (fun rc0 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes8 (word_add conn (word 1908))) s' =
     read (memory :> bytes8 (word_add conn (word 1908))) s`) (fun k4 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes8 (word_add conn (word 1908))) s = fl`)
   (fun g4 ->
  hsl_with_asm (fun th ->
    try is_eq(concl th) &&
        lhand(concl th) =
        `read (memory :> bytes32 (word_add conn (word 1900))) s'`
    with _ -> false) (fun wc' ->
  hsl_with_asm (fun th ->
    try is_eq(concl th) &&
        lhand(concl th) =
        `read (memory :> bytes32 (word_add conn (word 1904))) s'`
    with _ -> false) (fun hwm' ->
  hsl_with_asm (fun th -> try concl th = `!x:int64#num. MEM x
    ((live:H->(int64#num)list) (h':H)) <=> MEM x (live (h:H))` with _ -> false)
    (fun me ->
    REWRITE_TAC[k1; g1; k2; g2; k3; rc0; k4; g4; wc'; hwm'] THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN (subst [hsee_cv_len,`ln:num`]
      `val(word ln:int32) = ln`) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_VAL_WORD32 THEN
      HSEE_USE [`val(wc:int32) + 4 + val((ksz:num->int32) (tls_cert_key cert))
        <=
                 val(bsize:int32)`;
                `LENGTH (sg:byte list) <= val((ksz:num->int32) (tls_cert_key
                  cert))`;
                `val(bsize:int32) < 2 EXP 32`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (subst [hsee_cv_len,`ln:num`]
      `val(word (MAX (val(hwm:int32)) ln):int32) = MAX (val hwm) ln`)
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_VAL_WORD32 THEN
      HSEE_USE [`val(wc:int32) + 4 + val((ksz:num->int32) (tls_cert_key cert))
        <=
                 val(bsize:int32)`;
                `LENGTH (sg:byte list) <= val((ksz:num->int32) (tls_cert_key
                  cert))`;
                `val(hwm:int32) <= val(bsize:int32)`;
                `val(bsize:int32) < 2 EXP 32`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    hsl_with_asm (hsl_asm_is (subst [hsee_cv_len,`ln:num`]
      `val(word ln:int32) = ln`)) (fun f1 ->
    hsl_with_asm (hsl_asm_is (subst [hsee_cv_len,`ln:num`]
      `val(word (MAX (val(hwm:int32)) ln):int32) = MAX (val hwm) ln`))
     (fun f2 ->
      REWRITE_TAC[VAL_WORD_0; LE_0; f1; f2])) THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      HSEE_USE [`val(wc:int32) + 4 + val((ksz:num->int32) (tls_cert_key cert))
        <=
                 val(bsize:int32)`;
                `LENGTH (sg:byte list) <= val((ksz:num->int32) (tls_cert_key
                  cert))`;
                `val(hwm:int32) <= val(bsize:int32)`] THEN
      ARITH_TAC;
      DISCH_TAC THEN DISJ2_TAC THEN REWRITE_TAC[me] THEN
      FIRST_ASSUM ACCEPT_TAC])))))))))));;

let hsee_cv_rest_args =
  [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
   `pkv:num->int64->num option`; `ka:int64`; `kl:num`; `mds:num->int64`;
   `mdr:num->int64->num->byte list->bool`;
   `blkv:num->int64->num option`;
   `aeadv:num->int64->(num#byte list)option`;
   `cipv:num->int64->C option`; `kv:num->int64->kex_obj option`;
   `P:tls_prims`; `cfg:tls_cfg`; `conn:int64`; `recvf:int64`; `sendf:int64`;
   `rctx:int64`; `sctx:int64`; `io:int64`; `iol:num`;
   `inpf:num->byte list`; `outpf:num->byte list`;
   `live:H->(int64#num)list`];;

let hsee_cv_rest_tac =
  hsl_with_asm (fun th -> hsl_is_app "s2n_hsl_rest" th &&
                          not(is_forall(concl th)) &&
                          rand(concl th) = `s':armstate`)
   (fun j ->
  hsl_with_asm (hsl_asm_is `tls_prefix_len (tls_ev_msgs tr)`) (fun plen ->
  hsl_with_asm (hsl_asm_is `tls_sent_sh (tls_ev_msgs tr)`) (fun ssh ->
  hsl_with_asm (fun th -> try concl th =
     `!x:int64#num. MEM x ((live:H->(int64#num)list) (h':H)) <=>
                    MEM x (live (h:H))` with _ -> false) (fun me ->
    let nonh = SPEC hsee_cv_body S2N_HSEE_CV_NONHELLO in
    let iff = MP (SPECL (hsee_cv_rest_args @
                  [`h:H`; `ss:byte list`; `tr:tls_ev list`; `ri:tls_rec list`;
                   `ro:tls_rec list`; `R:byte list`; `rest:byte list`;
                   `S:byte list`; `inp:byte list`; hsee_cv_m;
                   `s':armstate`]) S2N_HSL_REST_MSG)
                (end_itlist CONJ [nonh; plen; ssh;
                                  SPEC hsee_cv_body S2N_HSEE_CV_NOTCERT]) in
    let lv = MP (SPECL (hsee_cv_rest_args @
                  [`h:H`; `h':H`;
                   subst [hsee_cv_m,`MM:byte list`]
                     `TlsGhost ss tr [EvMsg F MM] ri ro R rest S inp`;
                   `s':armstate`]) S2N_HSEE_REST_LIVE) me in
    REWRITE_TAC[lv] THEN ACCEPT_TAC (MP iff j)))));;

(* ----------------------------------------------------------------------- *)
(* The antecedent and the postcondition of the lift.                       *)
(* ----------------------------------------------------------------------- *)

let HSEE_CV_PRE_TAC =
  HSEE_CV_INTRO_TAC THEN HSEE_CV_FOOT_TAC THEN
  hsee_cv_next_tac THEN hsee_cv_core_tac THEN hsee_cv_env_tac THEN
  hsee_cv_certrel_tac THEN hsee_cv_certrel2_tac THEN
  hsee_cv_suite_tac THEN hsee_cv_ph_tac THEN hsee_cv_prfval_tac THEN
  hsee_cv_hl_tac THEN hsee_cv_hashes_tac THEN hsee_cv_subst_fn_ghosts THEN
  hsee_cv_lib_tac THEN hsee_cv_triple_tac THEN hsee_cv_mdref_tac THEN
  hsee_cv_heapfacts_tac THEN hsee_cv_secfacts_tac THEN
  hsee_cv_gapfacts_tac THEN
  hsee_cv_memfacts_tac THEN HSEE_CV_BLOCKS_TAC THEN HSEE_CV_PAIRS_TAC THEN
  hsee_cv_nov0_tac THEN hsee_cv_okbl_tac THEN hsee_cv_novea_tac THEN
  hsee_cv_carve_tac THEN hsee_cv_cfacts_tac THEN hsee_cv_mode_tac THEN
  hsee_cv_wc_tac THEN hsee_cv_async_tac THEN hsee_cv_reset_tac THEN
  hsee_cv_d4_tac THEN hsee_cv_gap_inst_tac THEN
  REPEAT CONJ_TAC THEN HSEE_CV_PRE_CLOSE_TAC;;

(* the conjunct s2n_int_hio: the blob of handshake.io and bit 0 of its     *)
(* flags are as before the call (the frame of the theorem has the cursors  *)
(* only), and the live blocks are the same set                             *)

let hsee_cv_flags_tac =
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
     read (memory :> bytes8 (word_add conn (word 1908))) s`) (fun k ->
    REWRITE_TAC[k]);;

let hsee_cv_hio_tac =
  hsl_with_asm (fun th -> try concl th =
     `!x:int64#num. MEM x ((live:H->(int64#num)list) (h':H)) <=>
                    MEM x (live (h:H))` with _ -> false) (fun me ->
    REWRITE_TAC[tls_g_tr] THEN
    REWRITE_TAC[MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                           `h':H`; `tls_ev_msgs tr`; `s':armstate`]
                     S2N_HSEE_INT_HIO_LIVE) me]) THEN
  HSEE_HIO_KEEP_TAC hsee_cv_flags_tac;;

(* the successful outcome: the signature of the transcript hash with the   *)
(* key of the certificate is written after the header of the message, and  *)
(* the message is a legal CertificateVerify after the last event           *)

let hsee_cv_success_tac =
  hsee_cv_nowrap_facts_tac THEN HSEE_CV_PAIRS_TAC THEN
  hsee_cv_kept64 1872 THEN hsee_cv_kept32 1880 THEN hsee_cv_kept32 1896 THEN
  hsee_cv_kept32 1884 THEN
  hsee_cv_hdr_tac THEN hsee_cv_d4_tac THEN hsee_cv_gap_inst_tac THEN
  hsee_cv_siglen_tac THEN
  hsee_cv_ag_tac THEN hsee_cv_rs1_tac THEN hsee_cv_rs2_tac THEN
  hsee_cv_rs3_tac THEN hsee_cv_jrest_tac THEN HSEE_CV_LEGAL_TAC THEN
  hsee_cv_stuffer_facts_tac THEN hsee_cv_kept8_1908 THEN
  hsee_cv_kept8 1888 THEN
  hsee_cv_kept64 1752 THEN hsee_cv_kept32 1760 THEN hsee_cv_kept32 1764 THEN
  hsee_cv_kept8 1768 THEN hsee_cv_kept32 1776 THEN hsee_cv_kept32 1780 THEN
  hsee_cv_kept32 1784 THEN hsee_cv_kept8 1788 THEN
  hsee_cv_kept32 2028 THEN hsee_cv_kept32 2032 THEN hsee_cv_kept32 2060 THEN
  hsee_cv_kept32 1660 THEN hsee_cv_kept64 1712 THEN hsee_cv_kept32 1736 THEN
  hsee_cv_kept32 1740 THEN hsee_cv_kept32 1696 THEN hsee_cv_kept32 1792 THEN
  hsee_cv_kept64 1672 THEN hsee_cv_kept32 1700 THEN
  DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [hsee_keepo_tac; ALL_TAC] THEN
  EXISTS_TAC `ss:byte list` THEN
  EXISTS_TAC `tls_certificate_verify (iana:int16,sg:byte list)` THEN
  REPEAT CONJ_TAC THENL
   [REFL_TAC;
    hsee_cv_post_io_tac;
    REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if hsl_is_app "tls_inv_abs" th && has_const_named "EvMsg" (concl th)
        then ACCEPT_TAC th else NO_TAC);
      hsee_cv_rest_tac;
      hsee_cv_stuffer_tac;
      hsee_cv_hio_tac];
    REWRITE_TAC[S2N_HSEE_SEND_EV_CV] THEN FIRST_ASSUM ACCEPT_TAC;
    (* F5 (D1b-xv): the trace with the message has no HelloRetryRequest     *)
    (* with a cookie                                                        *)
    S2N_NC_NOTSH_TAC
      (REWRITE_TAC[S2N_HSEE_SEND_EV_CV] THEN FIRST_ASSUM ACCEPT_TAC)];;

let HSEE_CV_POST_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  HSEE_PRE_FACTS_TAC THEN HSEE_FIELDS_TAC THEN HSEE_CV_FOOT_TAC THEN
  hsee_cv_next_tac THEN hsee_cv_core_tac THEN hsee_cv_gapfacts_tac THEN
  hsee_cv_st0_tac THEN hsee_cv_suite_tac THEN
  hsee_cv_ph_tac THEN hsee_cv_prfval_tac THEN hsee_cv_hl_tac THEN
  hsee_cv_hashes_tac THEN hsee_cv_subst_fn_ghosts THEN
  hsee_cv_heapfacts_tac THEN hsee_cv_secfacts_tac THEN
  hsee_cv_memfacts_tac THEN HSEE_CV_BLOCKS_TAC THEN
  hsee_cv_nov0_tac THEN hsee_cv_okbl_tac THEN hsee_cv_cfacts_tac THEN
  hsee_cv_mode_tac THEN hsee_cv_wc_tac THEN HSEE_CV_FRAME_TAC THEN
  hsee_cv_choose_tac THEN hsee_cv_ctx0_tac THEN hsee_cv_repr_tac THEN
  hsee_cv_live_h'_tac THEN hsee_cv_allmem_h_tac THEN hsee_cv_memeq_tac THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `h':H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [hsl_with_asm (fun th -> try concl th =
      `!x:int64#num. MEM x ((live:H->(int64#num)list) (h':H)) <=>
                     MEM x (live (h:H))` with _ -> false) (fun me ->
      REWRITE_TAC[me] THEN FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  hsee_cv_cases_tac THENL
   [hsee_cv_success_tac; DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* the lemma: the lift of the theorem of the handler *)

let HSEE_CV_LEMMA_TAC =
  hsee_intro_tac THEN hsee_ghost_tac THEN HSEE_CV_GHOSTS_TAC THEN
  HSEE_EXISTS1_TAC hsee_cv_rel THEN CONJ_TAC THENL
   [HSEE_CV_EXISTS_TAC;
    X_GEN_TAC `cert:tls_cert` THEN HSL_LIFT_TAC hsee_cv_inst THEN
    CONJ_TAC THENL [HSEE_CV_PRE_TAC; HSEE_CV_POST_TAC]];;
