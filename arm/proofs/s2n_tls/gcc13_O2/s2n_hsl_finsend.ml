(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The tactics of the lift of s2n_tls13_server_finished_send, the handler of *)
(* the server's Finished message, to the contract s2n_hs_send_contract_rep   *)
(* with the message type 20 (the lemma is in                                 *)
(* s2n_contracts_discharged_hsfin.ml), from the assumed statement of the     *)
(* theorem strengthened with the state of the hash workspace and the high    *)
(* water mark (s2n_tls13_server_finished_send_ws_spec.ml).                   *)
(*                                                                           *)
(* The ghost values are read at the entry state: the version of the          *)
(* protocol, the secure parameters, the cipher suite and its PRF, the        *)
(* handshake hashes, the contexts of the hash of the PRF and of the          *)
(* workspace, the finished key, the blob and the cursors of handshake.io     *)
(* and the library state (the flag of FIPS mode, the state of AWS-LC). The   *)
(* antecedent and the precondition of the theorem follow from the invariant, *)
(* the footprint (s2n_hsl_fin_foot) and the facts of s2n_hsl_fin.ml. After   *)
(* the handler: with the version of TLS 1.3 the digest group can fail (the   *)
(* result is -1) or the 32 or 48 bytes of the verify_data are in the blob    *)
(* and the abstract machine has the Finished message in flight               *)
(* (S2N_HSL_FIN_ABS), while the rest of the invariant is that of the entry   *)
(* state by the blindness of the footprint; with another version the         *)
(* handler fails.                                                            *)
(*                                                                           *)
(* The contract keeps the output stuffer out and the words of the handshake  *)
(* state and of the input side (s2n_hsl_keepo conn s = kepto, nineteen       *)
(* fields): after the handler each of them is the same read, as they are     *)
(* outside the footprint of the theorem (HSL_KEEPO_TAC with                  *)
(* HSL_FIN_KEEP_PROOF, in the success branch). The last conjunct of the      *)
(* success part, the event of the message in flight (D1b-vi), is that of the *)
(* sender: the message decodes (HSL_FIN_EV_TAC).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ccs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_fin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_nocookie.ml";;

(* bytes of a list that a frame does not touch, and appended lists *)

let S2N_HSL_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_HSL_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_HSL_FRAME_BYTELIST = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytelist(a,k)) s' = read (memory :> bytelist(a,k)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`W:(int64#num)list`; `a:int64`; `k:num`;
                 `s:armstate`; `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  SIMP_TAC[]);;

let hsl_fin_thm =
  SPECL [`conn:int64`; `actual:byte`; `sec:int64`; `cs:int64`; `prf:int32`;
         `hs:int64`; `fctx:int64`; `T`;
         `tls_transcript ((H:num->byte list->byte list) (val(prf:int32)))
            (tls_ev_msgs tr)`;
         `tctx:int64`;
         `fb:byte list`; `bdata:int64`; `bsize:int32`; `wc:int32`;
         `hwm:int32`; `fl:byte`; `fips:byte`; `mds:num->int64`;
         `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
         `ra:int64`; `sp:int64`; `imp "__tls_get_addr":int64`;
         `imp "memset":int64`; `imp "EVP_MD_CTX_new":int64`;
         `imp "EVP_MD_CTX_free":int64`; `imp "EVP_DigestInit_ex":int64`;
         `imp "EVP_MD_CTX_md":int64`; `imp "EVP_DigestUpdate":int64`;
         `imp "EVP_MD_CTX_size":int64`; `imp "EVP_DigestFinal_ex":int64`;
         `imp "EVP_DigestFinalXOF":int64`; `imp "EVP_MD_CTX_copy_ex":int64`;
         `imp "memmove":int64`; `sk:num`; `ka:int64`; `kl:num`;
         `mdr:num->int64->num->byte list->bool`; `mo:num->K`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
        S2N_TLS13_SERVER_FINISHED_SEND_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let HSL_FIN_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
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

let HSL_FIN_GHOST_TAC =
  GHOST_INTRO_TAC `actual:byte`
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__actual_protocol_version)))` THEN
  GHOST_INTRO_TAC `sec:int64`
   `read (memory :> bytes64
          (word_add conn (word s2n_connection__secure)))` THEN
  GHOST_INTRO_TAC `cs:int64`
   `read (memory :> bytes64 (word_add sec
      (word s2n_crypto_parameters__cipher_suite)))` THEN
  GHOST_INTRO_TAC `prf:int32`
   `read (memory :> bytes32
          (word_add cs (word s2n_cipher_suite__prf_alg)))` THEN
  GHOST_INTRO_TAC `hs:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake__hashes)))` THEN
  GHOST_INTRO_TAC `tctx:int64`
   `read (memory :> bytes64 (word_add hs
      (word(s2n_handshake_hashes__hash_workspace +
            s2n_hash_state__digest__high_level__evp__ctx))))` THEN
  GHOST_INTRO_TAC `fctx:int64`
   `read (memory :> bytes64
          (word_add hs (word(56 * (val(prf:int32) - 1) + 32))))` THEN
  GHOST_INTRO_TAC `fb:byte list`
   `read (memory :> bytelist (word_add conn
      (word s2n_connection__handshake__server_finished),
      EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2))` THEN
  GHOST_INTRO_TAC `bdata:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake__io__blob__data)))` THEN
  GHOST_INTRO_TAC `bsize:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__blob__size)))` THEN
  GHOST_INTRO_TAC `wc:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor)))` THEN
  GHOST_INTRO_TAC `hwm:int32`
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__high_water_mark)))` THEN
  GHOST_INTRO_TAC `fl:byte`
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__handshake__io__growable)))` THEN
  GHOST_INTRO_TAC `fips:byte`
   `read (memory :> bytes8 (word(pc + data_s2n_fips_mode_enabled)))` THEN
  GHOST_INTRO_TAC `m:num` `read (memory :> bytes(ka,kl))`;;

let hsl_hs_v = mk_var("hs",`:int64`)
and hsl_sec_v = mk_var("sec",`:int64`);;

let HSL_FIN_PRE_FACTS_TAC =
  HSL_CCS_SEND_PRE_FACTS_TAC THEN
  (* the hash function of the primitives *)
  SUBGOAL_THEN `tls_p_H (P:tls_prims) = (H:tls_hashf)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_prims_of; tls_p_H]; ALL_TAC] THEN
  (* the trace has messages up to the ServerHello *)
  FIRST_ASSUM(fun th ->
    if hsl_is_app "tls_srv_next_event" th then
      STRIP_ASSUME_TAC(MATCH_MP TLS_NEXT_FIN_FACTS th) else NO_TAC) THEN
  SUBGOAL_THEN `~(tr:tls_ev list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `~(tls_ev_msgs tr = [])` then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_ev_msgs];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `~(tr:tls_ev list = []) ==> 52 <= val(bsize:int32)` then
      ASSUME_TAC(MP th (ASSUME `~(tr:tls_ev list = [])`)) else NO_TAC);;

let hsl_with_asms tms f =
  W(fun (asl,_) ->
    f (map (fun tm -> snd(find (fun (_,th) -> concl th = tm) asl)) tms));;

let hsl_fin_ghost_tms =
  [`read (memory :> bytes64 (word_add conn (word 176))) s = sec`;
   `read (memory :> bytes64 (word_add sec (word 0))) s = cs`;
   `read (memory :> bytes32 (word_add cs (word 96))) s = prf`;
   `read (memory :> bytes64 (word_add conn (word 1912))) s = hs`;
   `read (memory :> bytes64 (word_add hs (word (440 + 32)))) s = tctx`;
   `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`;
   `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`;
   `read (memory :> bytes (ka,kl)) s = m`];;

let HSL_FIN_PRE_FACTS2_TAC =
  (* the foot: the suite, the library state, the blob is not the hashes *)
  hsl_with_asms hsl_fin_ghost_tms (fun gs ->
   hsl_with_asm (hsl_is_app "s2n_hsl_fin_foot") (fun th ->
     STRIP_ASSUME_TAC(REWRITE_RULE (gs @ [ALL])
       (REWRITE_RULE[s2n_hsl_fin_foot; s2n_hsl_suite_ok; LET_DEF;
                     LET_END_DEF] th)))) THEN
  (* the core of the internal part *)
  hsl_with_asm (hsl_is_app "s2n_hsl_int_core_nohio") (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_ri;
       tls_g_rest; tls_g_inp; tls_g_S; tls_g_fl; tls_g_ss; tls_g_ro; tls_g_R;
       APPEND_NIL] th)) THEN
  (* the library: the digest contracts, the slots of the data *)
  hsl_with_asm (hsl_is_app "s2n_lib_prims") (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_lib_digest]
      (CONJUNCT1(REWRITE_RULE[s2n_lib_prims] th)))) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (MATCH_MP S2N_HSL_ENV_GOT_FIN th)));;

let hsl_fin_conjs_tac th = MAP_EVERY ASSUME_TAC (CONJUNCTS th);;

let HSL_FIN_PRE_FACTS3_TAC =
  (* the PRF of the suite *)
  hsl_with_asm (fun th -> concl th =
      `(prf:int32) = word(tls_suite_prf (s2n_conn_suite conn s))`) (fun e ->
    hsl_fin_conjs_tac (MATCH_MP S2N_HSL_PRF_VAL e)) THEN
  (* the hash states of the algorithm of the PRF and of the workspace *)
  hsl_with_asm (hsl_is_app "s2n_int_hashes") (fun hh ->
   hsl_with_asms
    [`~(tls_ev_msgs tr = [])`;
     `read (memory :> bytes64 (word_add conn (word 1912))) s = hs`;
     `val(prf:int32) = 4 \/ val prf = 5`;
     `val(prf:int32) = tls_suite_prf (s2n_conn_suite conn s)`;
     `read (memory :> bytes64 (word_add hs (word (440 + 32)))) s = tctx`;
     `read (memory :> bytes64
            (word_add hs (word (56 * (val(prf:int32) - 1) + 32)))) s = fctx`;
     `read (memory :> bytes (ka,kl)) s = m`;
     `tls_p_H (P:tls_prims) = (H:tls_hashf)`]
    (fun [nn;gh;p45;pe;gt;gf;gm;tp] ->
      STRIP_ASSUME_TAC(REWRITE_RULE[gm; S2N_ABSORBED_NIL; tp]
        (MATCH_MP S2N_HSL_FIN_HASHES
          (end_itlist CONJ [hh; nn; gh; p45; SYM pe; gt; gf]))))) THEN
  (* the secure parameters exist once the ServerHello is sent *)
  hsl_with_asm (hsl_is_app "s2n_rel_rec") (fun rr ->
   hsl_with_asms
    [`read (memory :> bytes64 (word_add conn (word 176))) s = sec`;
     `tls_sent_sh (tls_ev_msgs tr)`]
    (fun [gs; sent] ->
      STRIP_ASSUME_TAC(REWRITE_RULE[gs]
        (MATCH_MP S2N_HSL_REL_REC_SEC (CONJ rr sent))))) THEN
  (* the lengths of the digests *)
  hsl_with_asm (hsl_is_app "s2n_hash_sizes_law") (fun law ->
   hsl_with_asm (fun th -> concl th =
     `val(prf:int32) = tls_suite_prf (s2n_conn_suite conn s)`) (fun pe ->
     STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_HL_EQ (CONJ pe law))));;

let HSL_FIN_PRE_FACTS4_TAC =
  (* the hashes and the secure parameters are live blocks *)
  hsl_with_asm (fun th -> has_const_named "LET" (concl th)) (fun th ->
   hsl_with_asms
    [`read (memory :> bytes64 (word_add conn (word 1912))) s = hs`;
     `read (memory :> bytes64 (word_add conn (word 176))) s = sec`;
     `~(hs:int64 = word 0)`; `~(sec:int64 = word 0)`]
    (fun [gh; gs; nh; ns] ->
      let th' = REWRITE_RULE[LET_DEF; LET_END_DEF; gh; gs] th in
      let [_;hh;_;ss] = CONJUNCTS th' in
      MAP_EVERY ASSUME_TAC [MP hh nh; MP ss ns])) THEN
  (* their blocks: facts, and the disjointness from the environment *)
  hsl_with_asm hsl_is_all_live_blocks (fun allth ->
   hsl_with_asms [`MEM (hs:int64,496) (live (h:H))`;
                  `MEM (sec:int64,952) (live (h:H))`] (fun [memh; mems] ->
     MAP_EVERY STRIP_ASSUME_TAC
       [hsl_blockfacts allth memh (lhand(concl memh));
        hsl_blockfacts allth mems (lhand(concl mems))])) THEN
  SUBGOAL_THEN `~((conn:int64,4280) = (hs:int64,496))` ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((bdata:int64,val(bsize:int32)) = (hs:int64,496))`
    ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN
    FIRST_ASSUM(fun th -> if concl th = `~(bdata:int64 = hs)` then
                  MP_TAC th else NO_TAC) THEN MESON_TAC[];
    ALL_TAC] THEN
  hsl_with_asm hsl_is_pairwise_nov (fun pw ->
   hsl_with_asms [`MEM (conn:int64,4280) (live (h:H))`;
                  `MEM (bdata:int64,val(bsize:int32)) (live (h:H))`;
                  `MEM (hs:int64,496) (live (h:H))`;
                  `~((conn:int64,4280) = (hs:int64,496))`;
                  `~((bdata:int64,val(bsize:int32)) = (hs:int64,496))`]
    (fun [memc; memb; memh; nch; nbh] ->
      MAP_EVERY (fun th -> ASSUME_TAC(MATCH_MP S2N_HSL_PAIRWISE_NONOV
                    (CONJ pw th)))
        [CONJ memc (CONJ memh nch); CONJ memb (CONJ memh nbh)])) THEN
  W(fun (asl,_) ->
    let alls = filter hsl_is_all_nov_regions (map snd asl) in
    let exh = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_hs_v th) asl)
    and exs = snd(find (fun (_,th) -> hsl_is_ex_contained hsl_sec_v th) asl)
    in MAP_EVERY (fun a -> MAP_EVERY (fun ex ->
         ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex a)))
       [exh; exs]) alls);;

let HSL_FIN_PRE_FACTS5_TAC =
  (* the write cursor is 4 (the header written) *)
  SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
   [hsl_with_asm (fun th -> concl th =
        `(wc:int32) = word(SUC(SUC(SUC(SUC 0))))`) (fun th ->
      ASM_REWRITE_TAC[th; ARITH_RULE `SUC(SUC(SUC(SUC 0))) = 4`; VAL_WORD;
                      DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);
    ALL_TAC] THEN
  (* FIPS mode is off *)
  hsl_with_asms
   [`read (memory :> bytes8 (word (pc + 1147217))) s = word 0`;
    `read (memory :> bytes8 (word (pc + 1147217))) s = fips`]
   (fun [a;b] -> ASSUME_TAC(TRANS (SYM b) a)) THEN
  (* the digest lengths of the tables agree *)
  hsl_with_asms
   [`HL (val(prf:int32)) = tls_suite_hl (s2n_conn_suite conn s)`;
    `EL (val(prf:int32)) s2n_hash_digest_sizes_gcc13_O2 =
     tls_suite_hl (s2n_conn_suite conn s)`]
   (fun [a;b] -> ASSUME_TAC(TRANS a (SYM b))) THEN
  (* the room for the verify_data in handshake.io *)
  SUBGOAL_THEN
   `~(val(bsize:int32) < val(wc:int32) +
      EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2)` ASSUME_TAC THENL
   [hsl_with_asms
     [`EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2 =
       tls_suite_hl (s2n_conn_suite conn s)`; `val(wc:int32) = 4`]
     (fun [a;b] ->
       REWRITE_TAC[a; b] THEN
       MP_TAC(SPEC `s2n_conn_suite conn s` S2N_HSL_HL_LE) THEN
       UNDISCH_TAC `52 <= val(bsize:int32)` THEN ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [hsl_with_asm (fun th -> concl th = `val(wc:int32) = 4`) (fun a ->
      REWRITE_TAC[a] THEN UNDISCH_TAC `52 <= val(bsize:int32)` THEN
      ARITH_TAC);
    ALL_TAC];;

let HSL_FIN_NORM_TAC =
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

let HSL_FIN_ATOM_TAC =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  (fun (asl,w) ->
    if (try fst(dest_const(rator(rator w))) = "ALL" with _ -> false)
    then HSL_NOVLIST_TAC (asl,w) else failwith "no ALL") ORELSE
  HSL_NOWRAP_TAC hsl_bdata_v;;

let HSL_FIN_FIPS_TAC =
  hsl_with_asm (fun th -> concl th = `(fips:byte) = word 0`) (fun th ->
    REWRITE_TAC[th] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[]);;

let HSL_FIN_ROOM_TAC =
  hsl_with_asm (fun th -> concl th =
    `~(val(bsize:int32) < val(wc:int32) +
       EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2)`) (fun th ->
    REWRITE_TAC[th]);;

let HSL_FIN_NORMEQ_TAC =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && has_const_named "read" (concl th) then
      ACCEPT_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th) else NO_TAC);;

let HSL_FIN_ANT_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN
  HSL_FIN_PRE_FACTS_TAC THEN HSL_FIN_PRE_FACTS2_TAC THEN
  HSL_FIN_PRE_FACTS3_TAC THEN HSL_FIN_PRE_FACTS4_TAC THEN
  HSL_FIN_PRE_FACTS5_TAC THEN HSL_FIN_NORM_TAC THEN
  CONJ_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [HSL_FIN_ATOM_TAC; HSL_FIN_FIPS_TAC THEN NO_TAC;
         HSL_FIN_ROOM_TAC THEN NO_TAC; HSL_FIN_NORMEQ_TAC];;

let hsl_blind2_w_of asl =
  let b = snd(find (fun (_,th) -> try fst(dest_const(fst(strip_comb
              (concl th)))) = "s2n_hsl_blind2" with _ -> false) asl) in
  match snd(strip_comb(concl b)) with
    [_;w;_;_] -> w
  | _ -> failwith "hsl_blind2_w";;

let hsl_win_template =
  `ALL (\w. ALL (nonoverlapping w) (regions:(int64#num)list) \/
            EX (contained w) ((live:H->(int64#num)list) h)) Wv`;;

let HSL_FIN_AFTER_FACTS_TAC =
  (* the stack window of the theorem is inside that of the contract *)
  SUBGOAL_THEN
   `contained (word_sub (sp:int64) (word (sk + 1248)),sk + 1248)
              (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [UNDISCH_TAC `1248 <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(sp:int64)` THEN ARITH_TAC];
    ALL_TAC] THEN
  (* the workspace, the cursors and the bytes of the blob are inside blocks *)
  SUBGOAL_THEN `contained (word_add (hs:int64) (word 440),24) (hs,496)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_add (conn:int64) (word 1900),8) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_add (bdata:int64) (word (val(wc:int32))),
               tls_suite_hl (s2n_conn_suite conn s))
              (bdata,val(bsize:int32))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THENL
     [MP_TAC(SPEC `s2n_conn_suite conn s` S2N_HSL_HL_LE) THEN
      UNDISCH_TAC `52 <= val(bsize:int32)` THEN
      UNDISCH_TAC `val(wc:int32) = 4` THEN ARITH_TAC;
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC];
    ALL_TAC];;

let hsl_ex_contained_tm x l =
  mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                  mk_comb(`contained:int64#num->int64#num->bool`,x)),l);;

let HSL_FIN_AFTER_FACTS2_TAC =
  MAP_EVERY (fun (x,blk) ->
    SUBGOAL_THEN (hsl_ex_contained_tm x `(live:H->(int64#num)list) h`)
      ASSUME_TAC THENL
     [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC blk THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (hsl_ex_contained_tm x `regions:(int64#num)list`)
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [x; blk; `regions:(int64#num)list`]
                    S2N_HSL_EX_CONTAINED_SUB) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC])
   [`(word_add (hs:int64) (word 440),24)`, `(hs:int64,496)`;
    `(word_add (conn:int64) (word 1900),8)`, `(conn:int64,4280)`;
    `(word_add (bdata:int64) (word (val(wc:int32))),
      tls_suite_hl (s2n_conn_suite conn s))`,
    `(bdata:int64,val(bsize:int32))`] THEN
  W(fun (asl,_) ->
    let w = hsl_blind2_w_of asl in
    let tm = subst [w,`Wv:(int64#num)list`] hsl_win_template in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      FIRST [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
             DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

let HSL_FIN_AFTER_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  HSL_FIN_PRE_FACTS_TAC THEN HSL_FIN_PRE_FACTS2_TAC THEN
  HSL_FIN_PRE_FACTS3_TAC THEN HSL_FIN_PRE_FACTS4_TAC THEN
  HSL_FIN_PRE_FACTS5_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "COND" (concl th) || hsl_is_app "MAYCHANGE" th then
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th else th) THEN
  HSL_FIN_AFTER_FACTS_TAC THEN HSL_FIN_AFTER_FACTS2_TAC THEN
  ASM_CASES_TAC `actual = word 34:byte`;;

let hsl_regs_frame_tm lst =
  subst [lst,`Wl:(int64#num)list`]
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) Wl)) s s'`;;

let hsl_agree_tm w =
  subst [w,`Wl:(int64#num)list`]
   `!a:int64. ALL (nonoverlapping (a,1)) Wl
              ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`;;

let HSL_FIN_NOV_FROM_W_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
          MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
          EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC])];;

let HSL_FIN_KEEP_TAC wlist =
  SUBGOAL_THEN (hsl_regs_frame_tm wlist) ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if hsl_is_c_frame th then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  W(fun (asl,_) ->
    let w = hsl_blind2_w_of asl in
    SUBGOAL_THEN (hsl_agree_tm w) ASSUME_TAC THENL
     [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
      MP_TAC(SPECL [wlist; `a:int64`; `s:armstate`; `s':armstate`] hsl_k8) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSL_FIN_NOV_FROM_W_TAC;
          FIRST_ASSUM(fun th -> if concl th = hsl_regs_frame_tm wlist
                                then ACCEPT_TAC th else NO_TAC)];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC]);;

let hsl_wlistB =
  `[word_sub (sp:int64) (word (sk + 1248)),sk + 1248;
    word_add (hs:int64) (word 440),24;
    word_add (conn:int64) (word 1900),8;
    word_add (bdata:int64) (word (val(wc:int32))),
      tls_suite_hl (s2n_conn_suite conn s);
    ka:int64,kl; tlsb:int64,36]`;;

let hsl_wlistA =
  `[word_sub (sp:int64) (word (sk + 1248)),sk + 1248; tlsb:int64,36]`;;

(* the length of the verify_data is that of the digest of the suite *)

let HSL_FIN_HL_REWRITE_TAC =
  hsl_with_asm (fun th -> concl th =
      `EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2 =
       tls_suite_hl (s2n_conn_suite conn s)`) (fun a2 ->
    RULE_ASSUM_TAC(fun th ->
      if has_const_named "s2n_hmac_digest_sizes_gcc13_O2" (concl th) &&
         concl th <> concl a2 then REWRITE_RULE[a2] th else th));;

let HSL_FIN_CASE34_TAC =
  FIRST_X_ASSUM(fun case -> if concl case = `actual = word 34:byte` then
    RULE_ASSUM_TAC(fun th ->
      if has_const_named "COND" (concl th) &&
         vfree_in `actual:byte` (concl th) then REWRITE_RULE[case] th
      else th) THEN ASSUME_TAC case else NO_TAC) THEN
  HSL_FIN_HL_REWRITE_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_exists(concl th) && has_const_named "MAX" (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC);;

let HSL_FIN_HEAP_TAC =
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) s'` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
     hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      hsl_with_asm hsl_is_agree (fun ag ->
       hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
                               has_const_named "EX" (concl th) &&
                               has_const_named "contained" (concl th))
        (fun win ->
          ACCEPT_TAC(MATCH_MP S2N_HSL_HEAP_KEEP
            (CONJ am (CONJ hr (CONJ win ag))))))));
    ALL_TAC];;

(* the frame of the contract from that of the theorem, whose stack window   *)
(* is sk + k bytes (the window sk + n of the contract holds it)              *)

let HSL_FIN_FRAME_K_TAC k =
  let kt = mk_small_numeral k in
  let stk = mk_pair(mk_comb(mk_comb(`word_sub:int64->int64->int64`,
                                    `sp:int64`),
                            mk_comb(`word:num->int64`,
                              mk_comb(mk_comb(`(+):num->num->num`,`sk:num`),
                                      kt))),
                    mk_comb(mk_comb(`(+):num->num->num`,`sk:num`), kt)) in
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (sp:int64) (word (sk + n)),sk + n)`, stk]
                     c' in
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
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let sub1 = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "subsumed"
      with _ -> false) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;

let HSL_FIN_FRAME_TAC = HSL_FIN_FRAME_K_TAC 1248;;

(* the failure of the digest group: only the heap and the frame *)

let HSL_FIN_FAIL_K_TAC k wlist =
  HSL_FIN_KEEP_TAC wlist THEN HSL_FIN_HEAP_TAC THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `h:H` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISJ1_TAC THEN
    FIRST_ASSUM(fun th -> if hsl_is_app "X0" th &&
        (try rand(concl th) = `word 4294967295:int64` with _ -> false)
      then ACCEPT_TAC th else NO_TAC);
    HSL_FIN_FRAME_K_TAC k];;

let HSL_FIN_FAIL_TAC = HSL_FIN_FAIL_K_TAC 1248;;

let HSL_FIN_CASENOT34_TAC =
  FIRST_X_ASSUM(fun case -> if concl case = `~(actual = word 34:byte)` then
    RULE_ASSUM_TAC(fun th ->
      if has_const_named "COND" (concl th) &&
         vfree_in `actual:byte` (concl th) then REWRITE_RULE[case] th
      else th) THEN ASSUME_TAC case else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && hsl_is_app "X0" th &&
       has_const_named "tls_s2n_errno" (concl th) = false &&
       not(has_const_named "MAX" (concl th))
    then STRIP_ASSUME_TAC th else NO_TAC);;

let HSL_FIN_BODY_TAC =
  hsl_with_asms [`s2n_int_choice cfg conn (tls_ev_msgs tr) s`;
                 `tls_sent_sh (tls_ev_msgs tr)`]
   (fun [ch; sent] ->
     ASSUME_TAC(MATCH_MP S2N_HSL_CONN_SUITE_MS (CONJ sent ch))) THEN
  ABBREV_TAC
   `body = tls_finished
     (tls_hmac (s2n_hmac_hash_gcc13_O2 (H:tls_hashf) (val(prf:int32)))
        (s2n_hmac_block_gcc13_O2 (val prf)) (fb:byte list)
        (H (val prf) (tls_transcript (H (val prf)) (tls_ev_msgs tr))))` THEN
  (* the length of the body *)
  SUBGOAL_THEN `LENGTH(body:byte list) = tls_suite_hl (s2n_conn_suite conn s)`
    ASSUME_TAC THENL
   [hsl_with_asm (fun th -> concl th =
      `read (memory :> bytelist (word_add (bdata:int64) (word (val(wc:int32))),
              tls_suite_hl (s2n_conn_suite conn s))) s' = body`) (fun th ->
      ACCEPT_TAC(MATCH_MP S2N_HSL_BYTELIST_LENGTH th));
    ALL_TAC] THEN
  (* the finished key *)
  SUBGOAL_THEN
   `(fb:byte list) =
    tls_finished_key (H:tls_hashf) (tls_ms_suite (tls_ev_msgs tr))
      (tls_s_hs_secret H (tls_ms_suite (tls_ev_msgs tr)) ss
         (tls_sh_prefix (tls_ev_msgs tr)))` ASSUME_TAC THENL
   [hsl_with_asms
     [`s2n_int_secrets P conn ss (tls_ev_msgs tr) s`;
      `tls_sent_sh (tls_ev_msgs tr)`;
      `s2n_conn_suite conn s = tls_ms_suite (tls_ev_msgs tr)`;
      `tls_p_H (P:tls_prims) = (H:tls_hashf)`;
      `read (memory :> bytelist (word_add conn (word 1929),
         tls_suite_hl (s2n_conn_suite conn s))) s = fb`]
     (fun [sec; sent; cse; tp; gfb] ->
       let sfin = REWRITE_RULE[tp] (MATCH_MP S2N_HSL_SECRETS_SFIN
                                      (CONJ sec sent)) in
       let gfb' = REWRITE_RULE[cse] gfb in
       ACCEPT_TAC(TRANS (SYM gfb') sfin));
    ALL_TAC] THEN
  (* the body is the verify_data of the abstract machine *)
  SUBGOAL_THEN
   `(body:byte list) =
    tls_verify_data (H:tls_hashf) (tls_ms_suite (tls_ev_msgs tr))
      (tls_s_hs_secret H (tls_ms_suite (tls_ev_msgs tr)) ss
         (tls_sh_prefix (tls_ev_msgs tr))) (tls_ev_msgs tr)` ASSUME_TAC THENL
   [hsl_with_asms
     [`val(prf:int32) = tls_suite_prf (s2n_conn_suite conn s)`;
      `s2n_conn_suite conn s = tls_ms_suite (tls_ev_msgs tr)`;
      `(fb:byte list) =
       tls_finished_key (H:tls_hashf) (tls_ms_suite (tls_ev_msgs tr))
         (tls_s_hs_secret H (tls_ms_suite (tls_ev_msgs tr)) ss
            (tls_sh_prefix (tls_ev_msgs tr)))`;
      `tls_finished
        (tls_hmac (s2n_hmac_hash_gcc13_O2 (H:tls_hashf) (val(prf:int32)))
           (s2n_hmac_block_gcc13_O2 (val prf)) (fb:byte list)
           (H (val prf) (tls_transcript (H (val prf)) (tls_ev_msgs tr)))) =
       body`]
     (fun [pe; cse; fbe; bd] ->
       let th = SPEC `tls_ev_msgs tr` (MATCH_MP S2N_HSL_FIN_BODY
         (CONJ (REWRITE_RULE[cse] pe) fbe)) in
       ACCEPT_TAC(TRANS (SYM bd) th));
    ALL_TAC];;

let HSL_FIN_KEEP_PROOF kth a =
  MP_TAC(SPECL [hsl_wlistB; a; `s:armstate`; `s':armstate`] kth) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if concl th = hsl_regs_frame_tm hsl_wlistB
                            then ACCEPT_TAC th else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

(* the arithmetic of the sizes, as facts without the casts *)

let HSL_FIN_SIZES_TAC =
  SUBGOAL_THEN `tls_suite_hl (s2n_conn_suite conn s) <= 48` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC S2N_HSL_HL_LE; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(wc:int32) + tls_suite_hl (s2n_conn_suite conn s) <= val(bsize:int32)`
    ASSUME_TAC THENL
   [MP_TAC(SPEC `s2n_conn_suite conn s` S2N_HSL_HL_LE) THEN
    UNDISCH_TAC `52 <= val(bsize:int32)` THEN
    UNDISCH_TAC `val(wc:int32) = 4` THEN ARITH_TAC;
    ALL_TAC];;

(* the facts about the message in handshake.io at s' *)

let HSL_FIN_KEEP_BYTELIST_PROOF a k =
  MP_TAC(SPECL [hsl_wlistB; a; k; `s:armstate`; `s':armstate`]
               S2N_HSL_FRAME_BYTELIST) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if concl th = hsl_regs_frame_tm hsl_wlistB
                            then ACCEPT_TAC th else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let HSL_FIN_KEEPS_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s' =
    read (memory :> bytes32 (word_add conn (word 1896))) s` ASSUME_TAC THENL
   [HSL_FIN_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1896)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
    read (memory :> bytes64 (word_add conn (word 1872))) s` ASSUME_TAC THENL
   [HSL_FIN_KEEP_PROOF hsl_k64 `word_add (conn:int64) (word 1872)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s' =
    read (memory :> bytes32 (word_add conn (word 1880))) s` ASSUME_TAC THENL
   [HSL_FIN_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1880)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1884))) s' =
    read (memory :> bytes32 (word_add conn (word 1884))) s` ASSUME_TAC THENL
   [HSL_FIN_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1884)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1888))) s' =
    read (memory :> bytes8 (word_add conn (word 1888))) s` ASSUME_TAC THENL
   [HSL_FIN_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1888)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
    read (memory :> bytes8 (word_add conn (word 1908))) s` ASSUME_TAC THENL
   [HSL_FIN_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1908)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist (bdata:int64,4)) s' =
    read (memory :> bytelist (bdata,4)) s` ASSUME_TAC THENL
   [HSL_FIN_KEEP_BYTELIST_PROOF `bdata:int64` `4`;
    ALL_TAC];;

let HSL_FIN_WC4_TAC =
  SUBGOAL_THEN `(wc:int32) = word 4` ASSUME_TAC THENL
   [hsl_with_asm (fun th -> concl th =
        `(wc:int32) = word(SUC(SUC(SUC(SUC 0))))`) (fun th ->
      ASM_REWRITE_TAC[th; ARITH_RULE `SUC(SUC(SUC(SUC 0))) = 4`]);
    ALL_TAC];;

let HSL_FIN_Q_INTRO_TAC =
  CONJ_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `h:H` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISJ2_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [HSL_KEEPO_CLOSE_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ss:byte list`; `body:byte list`] THEN
    CONJ_TAC THENL [REFL_TAC; ALL_TAC];
    HSL_FIN_FRAME_TAC];;

let hsl_hdr4 = prove
 (`LENGTH [word 20:byte; word 0; word 0; word 0] = 4`,
  REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let HSL_FIN_HMSG_TAC =
  REWRITE_TAC[s2n_srv_io_hmsg; s2n_srv_io_msg; LENGTH_APPEND;
              S2N_HSL_BYTELIST_APPEND] THEN
  hsl_with_asms
   [`read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s' =
     read (memory :> bytes32 (word_add conn (word 1896))) s`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s = word 0`;
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`;
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s = bdata`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s' =
     word_add wc (word (tls_suite_hl (s2n_conn_suite conn s)))`;
    `(wc:int32) = word 4`;
    `LENGTH(body:byte list) = tls_suite_hl (s2n_conn_suite conn s)`;
    `read (memory :> bytelist (bdata:int64,4)) s' =
     read (memory :> bytelist (bdata,4)) s`;
    `read (memory :> bytelist (word_add (bdata:int64) (word (val(wc:int32))),
              tls_suite_hl (s2n_conn_suite conn s))) s' = body`]
   (fun [krc; rc0; kdat; gdat; wcs; wc4; elen; khdr; bod] ->
     W(fun (asl,_) ->
       let hdr = snd(find (fun (_,th) -> try
         lhand(concl th) = `read (memory :> bytelist (read (memory :> bytes64
           (word_add (conn:int64) (word 1872))) s,
           SUC (SUC (SUC (SUC 0))))) s` with _ -> false) asl) in
       let hdr' = REWRITE_RULE[gdat; ARITH_RULE `SUC(SUC(SUC(SUC 0))) = 4`]
                    hdr in
       let v4 = prove(`val(word 4:int32) = 4`,
          REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV) in
       let bod' = REWRITE_RULE[wc4; v4] bod in
       REWRITE_TAC[krc; rc0; kdat; gdat; wcs; wc4; hsl_hdr4; elen; WORD_ADD;
                   v4; khdr; hdr'; bod']));;

let HSL_FIN_ABS_TAC =
  MATCH_MP_TAC S2N_HSL_FIN_ABS THEN REPEAT CONJ_TAC THEN
  ASM_REWRITE_TAC[];;

let hsl_fin_rel_tm =
  `s2n_hsl_digest_rel mdr (mo:num->K) tctx m
     (read (memory :> bytes(ka,kl)) s') /\
   s2n_hash_state_gcc13_O2 pc mds mdr (read (memory :> bytes(ka,kl)) s')
     (word_add hs (word 440)) tctx
     (tls_suite_prf (s2n_conn_suite conn s)) F [] s'`;;

let HSL_FIN_REST_TAC =
  hsl_with_asms
   [`val(prf:int32) = tls_suite_prf (s2n_conn_suite conn s)`;
    `read (memory :> bytes (ka,kl)) s' = m'`]
   (fun [a10; qa] ->
     SUBGOAL_THEN hsl_fin_rel_tm ASSUME_TAC THENL
      [REWRITE_TAC[s2n_hsl_digest_rel; GSYM a10; qa] THEN ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_blind2") (fun bth ->
   hsl_with_asm hsl_is_agree (fun ag ->
    hsl_with_asm (fun th -> concl th = hsl_fin_rel_tm) (fun rel ->
     hsl_with_asms [`tls_prefix_len (tls_ev_msgs tr)`;
                    `tls_sent_sh (tls_ev_msgs tr)`] (fun [pl; sent] ->
      let old = CONV_RULE(DEPTH_CONV BETA_CONV)
        (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind2] bth))
            (CONJ ag rel)) in
      let nh = REWRITE_RULE[tls_msg_finished]
                 (SPEC `body:byte list` TLS_NONHELLO_FINISHED)
      and nc = REWRITE_RULE[tls_msg_finished]
                 (SPEC `body:byte list` TLS_NONCERT_FINISHED) in
      REWRITE_TAC[MATCH_MP S2N_HSL_REST_MSG
                    (CONJ nh (CONJ pl (CONJ sent nc)))] THEN
      ACCEPT_TAC old))));;

let hsl_max_le = prove
 (`!a b c:num. MAX a b <= c <=> a <= c /\ b <= c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
  ASM_ARITH_TAC);;

let hsl_le_max = prove
 (`!a b c:num. c <= MAX a b <=> c <= a \/ c <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
  ASM_ARITH_TAC);;

let HSL_FIN_STUFFER_TAC =
  (* the stuffer at s *)
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
    W(fun (asl,_) ->
      let ghs = map snd (filter (fun (_,t) -> hsl_is_read_eq_s t) asl) in
      STRIP_ASSUME_TAC(REWRITE_RULE ghs (hsl_norm_stuffer_rule th)))
    else NO_TAC) THEN
  (* the values of the cursors at s' *)
  SUBGOAL_THEN
   `val(word_add (wc:int32) (word (tls_suite_hl (s2n_conn_suite conn s)))) =
    4 + tls_suite_hl (s2n_conn_suite conn s)` ASSUME_TAC THENL
   [hsl_with_asm (fun th -> concl th = `(wc:int32) = word 4`) (fun wc4 ->
      REWRITE_TAC[wc4; GSYM WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
      MATCH_MP_TAC MOD_LT THEN
      MP_TAC(SPEC `s2n_conn_suite conn s` S2N_HSL_HL_LE) THEN ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word(MAX (val(hwm:int32))
              (val(wc:int32) + tls_suite_hl (s2n_conn_suite conn s))):int32) =
    MAX (val hwm) (val wc + tls_suite_hl (s2n_conn_suite conn s))`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    MP_TAC(SPEC `s2n_conn_suite conn s` S2N_HSL_HL_LE) THEN
    UNDISCH_TAC `val(wc:int32) = 4` THEN REWRITE_TAC[MAX] THEN
    COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  hsl_with_asms
   [`read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s' =
     read (memory :> bytes32 (word_add conn (word 1896))) s`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1896))) s = word 0`;
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`;
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872))) s = bdata`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s' =
     read (memory :> bytes32 (word_add conn (word 1880))) s`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1880))) s = bsize`;
    `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s' =
     read (memory :> bytes8 (word_add conn (word 1908))) s`;
    `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) s = fl`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1900))) s' =
     word_add wc (word (tls_suite_hl (s2n_conn_suite conn s)))`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1904))) s' =
     word (MAX (val(hwm:int32)) (val(wc:int32) +
                                 tls_suite_hl (s2n_conn_suite conn s)))`;
    `val(word_add (wc:int32) (word (tls_suite_hl (s2n_conn_suite conn s)))) =
     4 + tls_suite_hl (s2n_conn_suite conn s)`;
    `val(word(MAX (val(hwm:int32))
              (val(wc:int32) + tls_suite_hl (s2n_conn_suite conn s))):int32) =
     MAX (val hwm) (val wc + tls_suite_hl (s2n_conn_suite conn s))`;
    `val(wc:int32) = 4`;
    `val(hwm:int32) <= val(bsize:int32)`;
    `val(wc:int32) + tls_suite_hl (s2n_conn_suite conn s) <= val(bsize:int32)`;
    `bit 0 (fl:byte) ==> bdata:int64 = word 0 \/
       MEM (bdata,val(bsize:int32)) ((live:H->(int64#num)list) h)`]
   (fun [krc; rc0; kdat; gdat; ksz; gsz; kfl; gfl; wcs; hwms; n1; n2; v4;
         hle; sz; old] ->
     REWRITE_TAC[krc; rc0; kdat; gdat; ksz; gsz; kfl; gfl; wcs; hwms; n1; n2;
                 VAL_WORD_0] THEN
     REPEAT CONJ_TAC THENL
      [ARITH_TAC;
       REWRITE_TAC[hsl_le_max] THEN DISJ2_TAC THEN MP_TAC v4 THEN ARITH_TAC;
       REWRITE_TAC[hsl_max_le] THEN CONJ_TAC THENL
        [ACCEPT_TAC hle; ACCEPT_TAC sz];
       ACCEPT_TAC old]);;

(* the last conjunct of the success part of the contract (D1b-vi): the       *)
(* event of the message in flight is the event of the sender (the body has   *)
(* the length of a digest, at most 48 bytes, so that the message decodes)    *)

let HSL_FIN_EV_TAC =
  REWRITE_TAC[S2N_HSL_SEND_EV_FIN] THEN
  MP_TAC(SPEC `body:byte list` TLS_EV_EVENT_FINISHED) THEN
  REWRITE_TAC[tls_msg_finished] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  hsl_with_asms
   [`LENGTH(body:byte list) = tls_suite_hl (s2n_conn_suite conn s)`;
    `tls_suite_hl (s2n_conn_suite conn s) <= 48`]
   (fun [a; b] ->
     REWRITE_TAC[a] THEN MP_TAC b THEN CONV_TAC NUM_REDUCE_CONV THEN
     ARITH_TAC);;

let HSL_FIN_SUCC_TAC =
  HSL_FIN_KEEP_TAC hsl_wlistB THEN HSL_FIN_HEAP_TAC THEN
  HSL_FIN_BODY_TAC THEN HSL_FIN_SIZES_TAC THEN HSL_FIN_KEEPS_TAC THEN
  HSL_KEEPO_TAC HSL_FIN_KEEP_PROOF THEN
  HSL_FIN_WC4_TAC THEN HSL_FIN_Q_INTRO_TAC THEN
  CONJ_TAC THENL
   [HSL_FIN_HMSG_TAC;
    CONJ_TAC THENL
     [REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN
      CONJ_TAC THENL
       [HSL_FIN_ABS_TAC;
        CONJ_TAC THENL
         [HSL_FIN_REST_TAC;
          CONJ_TAC THENL [HSL_FIN_STUFFER_TAC; HSL_HIO_KEEP_TAC]]];
      CONJ_TAC THENL
       [HSL_FIN_EV_TAC;
        (* F5 (D1b-xv): the trace with the message has no HelloRetryRequest *)
        (* with a cookie                                                    *)
        S2N_NC_NOTSH_TAC HSL_FIN_EV_TAC]]];;

let HSL_FIN_AFTER_TAC =
  HSL_FIN_AFTER_INTRO_TAC THENL
   [HSL_FIN_CASE34_TAC THENL
     [HSL_FIN_SUCC_TAC; HSL_FIN_FAIL_TAC hsl_wlistB];
    HSL_FIN_CASENOT34_TAC THEN HSL_FIN_FAIL_TAC hsl_wlistA];;
