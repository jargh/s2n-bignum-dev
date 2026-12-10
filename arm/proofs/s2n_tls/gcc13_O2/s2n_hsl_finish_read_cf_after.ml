(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_after.ml";;

(* ========================================================================= *)
(* AFTER of the lift of s2n_finish_read, kind CF (the client's Finished):    *)
(* the closers of the atoms of the invariant at the final state that the     *)
(* generic closers (hfr_atom_all) leave and that concern the AEAD and cipher *)
(* contexts of AWS-LC's region, the IVs and sequence numbers of the record   *)
(* layer, the pointer of the client's parameters and the clauses of the out  *)
(* buffer and of the key exchange.                                           *)
(*                                                                           *)
(* USE. In the CF state after the facts of the hio, p0, suite and hashes     *)
(* steps, and before the invariant is unfolded into atoms:                   *)
(*                                                                           *)
(*   hfrcf_klen_fact_tac THEN hfrcf_facts_tac                                *)
(*                                                                           *)
(* (about 90 s: the key size of the cipher of the suite, then nine facts of  *)
(* the client's application key, the sequence numbers, the suite and the     *)
(* messages up to the server's Finished of the final trace). The atoms are   *)
(* then closed by the tactics below, which take flem = S2N_HFR_FRAME_BYTES_  *)
(* R1 and facts = hfr_trace_facts_of_cf (fst goal) like hfr_atom_all:        *)
(*                                                                           *)
(*  hfrcf_aead_tac  the atoms about the decoders aeadv, blkv, cipv and kv of *)
(*                  the region (ka,kl) at the final state: the contexts of   *)
(*                  the initial and the secure parameters are not NULL, have *)
(*                  a block of at least 584 bytes and an AEAD object, the    *)
(*                  initial ones are zeroed (SOME(0,[])), the server's has   *)
(*                  the key of the server application secret and the         *)
(*                  client's that of the client application secret           *)
(*  hfrcf_rec_tac   s2n_rel_rec for nfin = 2: the implicit IVs and the       *)
(*                  sequence numbers of the secure parameters                *)
(*  hfrcf_ptr_tac   the pointer of the client's parameters (conn + 576) is   *)
(*                  the secure one once a Finished is in the trace           *)
(*  hfrcf_out_tac   the clause of the empty out buffer (data NULL), refuted  *)
(*                  from the entry                                           *)
(*  hfrcf_kex_tac   the key exchange clause for a ServerHello in flight,     *)
(*                  whose antecedent is false with nothing in flight         *)
(*                                                                           *)
(* They fail at once on an atom of another shape, so they can end the FIRST  *)
(* list of the dispatcher.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HFRCF_SUBLIST_APPEND = prove
 (`!(ms:(byte list)list) (m:byte list).
     SUB_LIST(0,LENGTH ms) (APPEND ms [m]) = ms`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; SUB_LIST_CLAUSES]);;

(* the messages up to the server's Finished: appending the client's        *)
(* Finished (the second one) changes nothing                                *)

let S2N_HFRCF_SFIN_APPEND = prove
 (`!(ms:(byte list)list) (m:byte list).
     tls_nfin ms = 1 /\ tls_nfin (APPEND ms [m]) = 2
     ==> tls_ms_to_sfin (APPEND ms [m]) = tls_ms_to_sfin ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ms_to_sfin] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH_EQ; SUB_0] THEN
  REWRITE_TAC[ARITH_RULE `!n. (n + SUC 0) - 1 = n`;
              S2N_HFRCF_SUBLIST_APPEND; SUB_LIST_LENGTH]);;

(* the key and the IV of a traffic secret in the form of the postcondition *)
(* of the key schedule (the hash, the block and the digest size of the      *)
(* number of the algorithm of the PRF, the key size of the cipher) and in   *)
(* the form of the invariant (tls_traffic_key, tls_traffic_iv)              *)

let S2N_HFRCF_TK = prove
 (`!(H:num->byte list->byte list) (cst:int16) (alg:int32) (kms:byte)
    (secret:byte list).
     val alg = tls_suite_prf cst /\
     tls_suite_hl cst = EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 /\
     val kms = tls_suite_klen cst
     ==> tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val alg))
           (s2n_hmac_block_gcc13_O2 (val alg))
           (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) secret
           (tls_ascii "key") [] (val kms) =
         tls_traffic_key H cst secret`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_traffic_key] THEN
  ASM_REWRITE_TAC[s2n_hmac_hash_gcc13_O2; s2n_hmac_block_gcc13_O2] THEN
  REWRITE_TAC[tls_suite_block; tls_suite_prf] THEN
  ASM_CASES_TAC `cst:int16 = word 0x1302` THEN
  ASM_REWRITE_TAC[tls_suite_prf] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let S2N_HFRCF_TIV = prove
 (`!(H:num->byte list->byte list) (cst:int16) (alg:int32) (secret:byte list).
     val alg = tls_suite_prf cst /\
     tls_suite_hl cst = EL (val alg) s2n_hmac_digest_sizes_gcc13_O2
     ==> tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val alg))
           (s2n_hmac_block_gcc13_O2 (val alg))
           (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) secret
           (tls_ascii "iv") [] 12 =
         tls_traffic_iv H cst secret`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_traffic_iv] THEN
  ASM_REWRITE_TAC[s2n_hmac_hash_gcc13_O2; s2n_hmac_block_gcc13_O2] THEN
  REWRITE_TAC[tls_suite_block; tls_suite_prf] THEN
  ASM_CASES_TAC `cst:int16 = word 0x1302` THEN
  ASM_REWRITE_TAC[tls_suite_prf] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* an 8-byte sequence number in network order is zero iff the 64-bit word   *)
(* at its address is                                                        *)

let S2N_HFRCF_B64_ZERO = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word 0 <=>
     read (memory :> bytes(a,8)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `read memory (s:armstate)`]
           READ_BYTES_BOUND) THEN
  SPEC_TAC(`read (bytes (a:int64,8)) (read memory (s:armstate))`,`n:num`) THEN
  GEN_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 18446744073709551616`] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_HFRCF_TLS_UINT8_0 = prove
 (`tls_uint 8 0 = bytelist_of_num 8 0`,
  REWRITE_TAC[tls_uint] THEN CONV_TAC(DEPTH_CONV BYTELIST_OF_NUM_CONV) THEN
  REWRITE_TAC[REVERSE; APPEND]);;

let S2N_HFRCF_SEQ0 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytelist(a,8)) s = tls_uint 8 0 <=>
     read (memory :> bytes64 a) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HFRCF_B64_ZERO; S2N_HFRCF_TLS_UINT8_0] THEN
  REWRITE_TAC[READ_BYTES_EQ_BYTELIST] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Helpers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let hfrcf_find (name:string) (asl:(string*thm) list) (p:term->bool) : thm =
  try snd (find (fun (_,th) -> p (concl th)) asl)
  with Failure _ -> failwith ("hfrcf: no assumption " ^ name);;

let hfrcf_eqc (c:term) = fun x -> x = c;;

let hfrcf_has_const (nm:string) (tm:term) =
  can (find_term (fun t ->
        try fst(dest_const t) = nm with Failure _ -> false)) tm;;

let hfrcf_mentions_var (nm:string) (tm:term) =
  can (find_term (fun t -> is_var t && fst(dest_var t) = nm)) tm;;

(* the equation ~(x = y) or ~(y = x) among the assumptions, as ~(x = y) *)
let hfrcf_neq (asl:(string*thm) list) (x:term) (y:term) : thm =
  try snd (find (fun (_,th) -> concl th = mk_neg(mk_eq(x,y))) asl)
  with Failure _ ->
    let th = snd (find (fun (_,th) ->
                 concl th = mk_neg(mk_eq(y,x))) asl) in
    NOT_INTRO(DISCH (mk_eq(x,y))
      (MP (NOT_ELIM th) (SYM (ASSUME (mk_eq(x,y))))));;

(* ------------------------------------------------------------------------- *)
(* The key size of the suite of the connection (val kms = tls_suite_klen    *)
(* cst): the instance of S2N_HFR_SUITE3I (the three suites of TLS 1.3, as   *)
(* in hfr_cbs_tac) gives the three cases of the cipher.                     *)
(* ------------------------------------------------------------------------- *)

let hfrcf_klen_fact_tac : tactic =
  fun (asl,w) ->
    let fnd name p = hfrcf_find name asl p in
    let env = fnd "env" (fun c -> c = `s2n_srv_env pc imp hs12 sm12 s`) in
    let envu = REWRITE_RULE[s2n_srv_env; s2n_lib_static; s2n_lib_init] env in
    let tab = find (fun c -> has_const_named "s2n_lib_static_tab" (concl c))
                (CONJUNCTS envu) in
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
    let r1 = fnd "r1" (hfrcf_eqc
      `read (memory :> bytes64 (word_add cs (word 48))) s = ra`) in
    let r2 = fnd "r2" (hfrcf_eqc
      `read (memory :> bytes64 (word_add ra (word 0))) s = ciph`) in
    let r3 = fnd "r3" (hfrcf_eqc
      `read (memory :> bytes8 (word_add ciph (word 48))) s = kms`) in
    let r4 = fnd "r4" (hfrcf_eqc
      `read (memory :> bytes64 (word_add ciph (word 72))) s = fdec`) in
    let r5 = fnd "r5" (hfrcf_eqc
      `read (memory :> bytes64 (word_add ciph (word 80))) s = fenc`) in
    let s3i = MP (SPECL [`pc:num`; `imp:string->int64`; `hs12:num`;
                         `sm12:num`; `s:armstate`; `cs:int64`; `cst:int16`;
                         `ra:int64`; `ciph:int64`; `fenc:int64`;
                         `fdec:int64`; `kms:byte`] S2N_HFR_SUITE3I)
                 (end_itlist CONJ [env; su3; be16; r1; r2; r3; r4; r5]) in
    let th = TAC_PROOF((asl, `val (kms:byte) = tls_suite_klen (cst:int16)`),
      MP_TAC s3i THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
                   (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
      ASM_REWRITE_TAC[tls_suite_klen; VAL_WORD; DIMINDEX_8] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
    ASSUME_TAC th (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The facts of the final state for the client's application key: the        *)
(* conjuncts of the postcondition of the key schedule (the failure case      *)
(* removed), the traffic key and IV in the form of the invariant, the        *)
(* sequence numbers as byte lists, the unchanged server IV, and the suite    *)
(* and the messages up to the server's Finished of the trace with the        *)
(* client's Finished.                                                        *)
(* ------------------------------------------------------------------------- *)

let hfrcf_ks_post (asl:(string*thm) list) : thm list =
  let th = hfrcf_find "ks post" asl (fun c ->
    is_disj c && is_conj (lhand c) &&
    (try lhand (lhand (lhand c)) =
           `(aeadv:num->int64->(num#byte list)option) m' actxc`
     with Failure _ -> false)) in
  let th' = CONV_RULE (DEPTH_CONV WORD_RED_CONV) th in
  hfr_conjs (REWRITE_RULE[OR_CLAUSES] th');;

let hfrcf_facts (asl:(string*thm) list) : thm list =
  let fnd = hfrcf_find in
  let valalg = fnd "valalg" asl (hfrcf_eqc
    `val (alg:int32) = tls_suite_prf (cst:int16)`) in
  let hl2 = fnd "hl2" asl (hfrcf_eqc
    `tls_suite_hl (cst:int16) =
     EL (val (alg:int32)) s2n_hmac_digest_sizes_gcc13_O2`) in
  let klen = fnd "klen" asl (hfrcf_eqc
    `val (kms:byte) = tls_suite_klen (cst:int16)`) in
  let ph = fnd "ph" asl (hfrcf_eqc `tls_p_H P = (H:tls_hashf)`) in
  let hp = SYM ph in
  let ks = hfrcf_ks_post asl in
  if length ks <> 4 then failwith "hfrcf_facts: ks post" else
  let [k1;k2;k3;k4] = ks in
  let tk = MATCH_MP S2N_HFRCF_TK (CONJ valalg (CONJ hl2 klen))
  and tiv = MATCH_MP S2N_HFRCF_TIV (CONJ valalg hl2) in
  let k5 = REWRITE_RULE[tk] (REWRITE_RULE[hp] k1)
  and k6 = REWRITE_RULE[tiv] (REWRITE_RULE[hp] k3) in
  (* the sequence numbers *)
  let k7 = REWRITE_RULE[GSYM S2N_HFRCF_SEQ0] k4 in
  let a542 = fnd "a542" asl (hfrcf_eqc
    `read (memory :> bytelist (word_add sec (word 944),8)) s =
     tls_uint 8 0`) in
  let a779 = fnd "a779" asl (hfrcf_eqc
    `read (memory :> bytes64 (word_add sec (word 944))) s = sseq0`) in
  let a118 = fnd "a118" asl (hfrcf_eqc
    `read (memory :> bytes64 (word_add sec (word 944))) s' = sseq0`) in
  let sseq0 = TRANS (SYM a779) (REWRITE_RULE[S2N_HFRCF_SEQ0] a542) in
  let k8 = REWRITE_RULE[GSYM S2N_HFRCF_SEQ0] (TRANS a118 sseq0) in
  (* the server IV *)
  let a119 = fnd "a119" asl (hfrcf_eqc
    `read (memory :> bytelist (word_add sec (word 920),12)) s' = siv0`) in
  let a543 = fnd "a543" asl (fun c -> is_eq c && lhand c = `siv0:byte list`
                  && hfrcf_has_const "tls_traffic_iv" c) in
  let k9 = TRANS a119 a543 in
  (* the suite and the messages up to the server's Finished *)
  let mne = fnd "mne" asl (hfrcf_eqc `~(m:byte list = [])`) in
  let hd20 = fnd "hd20" asl (hfrcf_eqc `HD (m:byte list) = word 20:byte`) in
  let nh = MP (SPEC `m:byte list` S2N_HFR_NONHELLO_CF) (CONJ mne hd20) in
  let a324 = fnd "a324" asl (hfrcf_eqc
    `tls_ms_suite (tls_ev_msgs (tr:tls_ev list)) = cst`) in
  let app = SPECL [`tr:tls_ev list`; `T`; `m:byte list`]
              TLS_EV_MSGS_APPEND_MSG in
  let k10 = REWRITE_RULE[GSYM app]
      (TRANS (SPEC `tls_ev_msgs (tr:tls_ev list)`
                (MATCH_MP TLS_MS_SUITE_APPEND nh)) a324) in
  let nf1 = fnd "nf1" asl (hfrcf_eqc
    `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 1`) in
  let nf2 = fnd "nf2" asl (hfrcf_eqc
    `tls_nfin (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg true m])) = 2`) in
  let k11 = REWRITE_RULE[GSYM app]
      (MATCH_MP S2N_HFRCF_SFIN_APPEND (CONJ nf1 (REWRITE_RULE[app] nf2))) in
  [k5; k2; k6; k7; k8; k9; k10; k11];;

let hfrcf_facts_tac : tactic = fun (asl,w) ->
  MAP_EVERY ASSUME_TAC (hfrcf_facts asl) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The normalisation of an atom at the final state: the reads outside the    *)
(* frame as those of the entry state, the region at the return as that of    *)
(* the entry through the middle region (the ties of the decoders), the       *)
(* contexts that the key schedule does not change as those of the entry,     *)
(* and the suite and the messages up to the server's Finished of the final   *)
(* trace as those of the entry.                                              *)
(* ------------------------------------------------------------------------- *)

(* the ties of the decoders of the middle region and the entry region *)
let hfrcf_ties (asl:(string*thm) list) : thm list =
  mapfilter (fun (_,th) ->
    let c = concl th in
    if is_eq c && is_comb (lhand c) && rand (lhand c) = `mc:num` &&
       is_comb (rand c) && rand (rand c) = `mreg:num`
    then th else failwith "no") asl;;

(* aeadv m' x = aeadv mreg x for the contexts x other than the client's new *)
(* one that occur in the goal                                               *)
let hfrcf_aead_insts (asl:(string*thm) list) (w:term) : thm list =
  let aeadv = `aeadv:num->int64->(num#byte list)option` in
  let frame = hfrcf_find "aead frame" asl (fun c ->
    is_forall c &&
    (try let (v,b) = dest_forall c in
         is_imp b && is_eq (rand b) &&
         lhand(rand b) = mk_comb(mk_comb(aeadv,`m':num`),v) &&
         rand(rand b) = mk_comb(mk_comb(aeadv,`mc:num`),v)
     with Failure _ -> false)) in
  let tie = hfrcf_find "aeadv tie" asl (hfrcf_eqc
    `(aeadv:num->int64->(num#byte list)option) mc = aeadv mreg`) in
  let xs = setify (mapfilter (fun t ->
    if is_comb t && is_comb (rator t) && rator (rator t) = aeadv &&
       rand (rator t) = `m':num` && rand t <> `actxc:int64`
    then rand t else failwith "no") (find_terms (fun t -> true) w)) in
  map (fun x ->
    let ne = hfrcf_neq asl x `actxc:int64` in
    TRANS (MP (SPEC x frame) ne) (AP_THM tie x)) xs;;

let hfrcf_norm_tac (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  let k5 = hfrcf_find "k5" asl (hfrcf_eqc
    `(aeadv:num->int64->(num#byte list)option) m' actxc =
     SOME (tls_suite_aead cst,
           tls_traffic_key (tls_p_H P) cst
             (tls_c_ap_secret (tls_p_H P) cst ss
                (tls_ms_to_sfin (tls_ev_msgs tr))))`) in
  let k10 = hfrcf_find "k10" asl (hfrcf_eqc
    `tls_ms_suite (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg true m])) =
     cst`) in
  let k11 = hfrcf_find "k11" asl (hfrcf_eqc
    `tls_ms_to_sfin (tls_ev_msgs (APPEND (tr:tls_ev list)
                                         [EvMsg true m])) =
     tls_ms_to_sfin (tls_ev_msgs tr)`) in
  (REPEAT (hfr_keep_round flem) THEN
   (fun (asl,w) ->
      GEN_REWRITE_TAC DEPTH_CONV
        (hfr_dec_eqs asl @ hfrcf_ties asl @ hfr_geqs asl) (asl,w)) THEN
   (fun (asl,w) ->
      GEN_REWRITE_TAC DEPTH_CONV
        (k5 :: k10 :: k11 :: hfrcf_aead_insts asl w) (asl,w)) THEN
   REWRITE_TAC (facts @ hfr_arith_lite))
  (asl,w);;

let hfrcf_close_tac : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
         (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
         (REWRITE_TAC[distinctness "option"] THEN NO_TAC)];;

(* ------------------------------------------------------------------------- *)
(* The closers.                                                              *)
(* ------------------------------------------------------------------------- *)

(* the decoders of AWS-LC's region: aeadv, blkv, cipv, kv *)
let hfrcf_aead_tac (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  if not (exists (fun nm -> hfrcf_mentions_var nm w)
            ["aeadv"; "cipv"; "blkv"; "kv"])
  then failwith "hfrcf_aead_tac: no decoder" else
  (hfrcf_norm_tac flem facts THEN hfrcf_close_tac) (asl,w);;

(* the IVs and the sequence numbers of the record layer (s2n_rel_rec) *)
let hfrcf_rec_tac (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  if not (hfrcf_has_const "tls_traffic_iv" w) then
    failwith "hfrcf_rec_tac: no IV" else
  (hfrcf_norm_tac flem facts THEN hfrcf_close_tac) (asl,w);;

(* the pointer of the client's parameters (s2n_int_misc) *)
let hfrcf_ptr_tac (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  if not (is_eq w && lhand w =
          `read (memory :> bytes64 (word_add conn (word 576))) s'`)
  then failwith "hfrcf_ptr_tac: not the client pointer" else
  (hfrcf_norm_tac flem facts THEN hfrcf_close_tac) (asl,w);;

(* the key exchange clause for a ServerHello in flight: with nothing in     *)
(* flight there is none and the antecedent is false                         *)
let hfrcf_kex_tac (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  if not (is_imp w &&
          (try fst(dest_const(fst(strip_comb(lhand w)))) = "tls_opt_all"
           with Failure _ -> false) &&
          hfrcf_has_const "s2n_fl_msg" (lhand w))
  then failwith "hfrcf_kex_tac: not the ServerHello implication" else
  (REWRITE_TAC[s2n_fl_msg; TLS_DEC_TYPED_NIL; tls_opt_all] THEN NO_TAC)
    (asl,w);;

(* the clause of s2n_int_out for the empty out buffer (data NULL): at the   *)
(* entry it says that the pointers of the server's and the client's         *)
(* parameters are the initial ones, while they are the secure ones (the     *)
(* ServerHello is in the trace), so the antecedent is false and the out     *)
(* buffer of the final state, which the call keeps, is not empty            *)
let hfrcf_out_tac (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  if not (is_imp w && lhand w =
          `read (memory :> bytes64 (word_add conn (word 1752))) s' = word 0`)
  then failwith "hfrcf_out_tac: not the out clause" else
  let ent = hfrcf_find "entry out clause" asl (fun c ->
    is_imp c && lhand c =
      `read (memory :> bytes64 (word_add conn (word 1752))) s = word 0`) in
  let sptr = hfrcf_find "sptr0 = sec" asl (hfrcf_eqc
    `(sptr0:int64) = sec`) in
  let ne = hfrcf_neq asl `sec:int64`
    `read (memory :> bytes64 (word_add conn (word 168))) s` in
  (hfr_keep_iter_tac flem THEN DISCH_TAC THEN
   (fun (asl1,w1) ->
      let a1 = snd (find (fun (_,th) -> concl th =
        `read (memory :> bytes64 (word_add conn (word 1752))) s = word 0`)
        asl1) in
      let cs = CONJUNCTS (MP ent a1) in
      let c1 = find (fun th -> concl th = `sptr0 =
        read (memory :> bytes64 (word_add conn (word 168))) s`) cs in
      let eq = TRANS (SYM sptr) c1 in
      CONTR_TAC (MP (NOT_ELIM ne) eq) (asl1,w1)))
  (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The Finished kind: lemmas for the secrets and the keys of the final       *)
(* state.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* the derivation of the library (alg, the hashes of the HMAC) is that of the
   RFC for the suite of the connection *)
let S2N_HFR_TSU_DS = prove
 (`!(alg:int32) (c:int16) H (sb:byte list) (label:string)
    (ms:(byte list)list).
     val alg = tls_suite_prf c
     ==> s2n_tsu_ds_gcc13_O2 H (val alg) sb label ms = tls_ds H c sb label ms`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_tsu_ds_gcc13_O2; tls_ds; s2n_hmac_hash_gcc13_O2;
              s2n_hmac_block_gcc13_O2; tls_suite_hl; tls_suite_block;
              s2n_hmac_digest_sizes_gcc13_O2] THEN
  UNDISCH_TAC `val (alg:int32) = tls_suite_prf c` THEN
  REWRITE_TAC[tls_suite_prf] THEN COND_CASES_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* the slot offsets of the secrets as numerals *)
let hfr_slot_tm_conv : conv = fun tm ->
  match tm with
    Comb(Comb(Const("s2n_tls13_secret_slot_gcc13_O2",_),_),_) ->
      (REWRITE_CONV[s2n_tls13_secret_slot_gcc13_O2] THENC
       DEPTH_CONV NUM_RED_CONV THENC REWRITE_CONV[]) tm
  | _ -> failwith "hfr_slot_tm_conv";;

(* the equations that take the final transcript (the client's Finished
   appended to a transcript with the server's) to the entry's transcript *)
let hfr_cf_ms_eqs (asl:(string*thm) list) : thm list =
  let fnd c = snd (find (fun (_,t) -> concl t = c) asl) in
  let hd20 = fnd `HD (m:byte list) = word 20` and nm = fnd `~(m:byte list =
    [])` in
  let nh = TAC_PROOF((asl, `tls_nonhello_msg (m:byte list)`),
    REWRITE_TAC[tls_nonhello_msg; hd20; nm; tls_msg_client_hello;
                tls_msg_server_hello] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]) in
  let msuite = fnd `tls_ms_suite (tls_ev_msgs (tr:tls_ev list)) = cst` in
  let plen = fnd `tls_prefix_len (tls_ev_msgs (tr:tls_ev list))` in
  let nf1 = fnd `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 1` in
  let nf2 = fnd `tls_nfin (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg true
    m])) = 2` in
  let e_suite = TAC_PROOF((asl,
      `tls_ms_suite (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg true m])) =
        cst`),
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
    MP_TAC(SPECL [`tls_ev_msgs (tr:tls_ev list)`; `m:byte list`]
                 TLS_MS_SUITE_APPEND) THEN
    ANTS_TAC THENL [ACCEPT_TAC nh; DISCH_THEN SUBST1_TAC THEN ACCEPT_TAC
      msuite]) in
  let e_prefix = TAC_PROOF((asl,
      `tls_sh_prefix (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg true m])) =
       tls_sh_prefix (tls_ev_msgs tr)`),
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
    MATCH_MP_TAC TLS_SH_PREFIX_APPEND THEN CONJ_TAC THENL
     [ACCEPT_TAC nh; ACCEPT_TAC plen]) in
  let e_sfin = TAC_PROOF((asl,
      `tls_ms_to_sfin (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg true m])) =
       tls_ms_to_sfin (tls_ev_msgs tr)`),
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
    MATCH_MP_TAC S2N_HFRCF_SFIN_APPEND THEN
    CONJ_TAC THENL
     [ACCEPT_TAC nf1;
      ACCEPT_TAC(REWRITE_RULE[TLS_EV_MSGS_APPEND_MSG] nf2)]) in
  [e_suite; e_prefix; e_sfin];;

(* the secrets of the final state (CF): the application secrets are in
   their slots (kept from the entry), the resumption secret was written by
   the secrets update, the extract secret type is 3 *)
let hfr_cl_secrets_cf (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  let fnd c = snd (find (fun (_,t) -> concl t = c) asl) in
  let eqs = hfr_cf_ms_eqs asl in
  let ph = fnd `tls_p_H P = (H:tls_hashf)` in
  let hl2 = fnd `tls_suite_hl cst = EL (val (alg:int32))
    s2n_hmac_digest_sizes_gcc13_O2` in
  let valalg = fnd `val (alg:int32) = tls_suite_prf cst` in
  let smeq = fnd `sm = word 2:int32` in
  let mt = fnd `s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val
    (htype:int32)) (val (mn:int32)) = 13` in
  let sbeq = fnd `sb = tls_master_secret (tls_p_H P) cst ss` in
  let a300 = snd (find (fun (_,t) ->
    is_cond (concl t) &&
    can (find_term (fun x -> try fst(dest_const x) = "s2n_tsu_ds_gcc13_O2"
                             with Failure _ -> false)) (concl t)) asl) in
  let tsu = REWRITE_RULE [smeq; mt] a300 in
  let est3 = CONJUNCT1 tsu in
  let tsuds = MATCH_MP S2N_HFR_TSU_DS valalg in
  let res = REWRITE_RULE [tsuds; sbeq; GSYM ph] (CONJUNCT2 tsu) in
  let estv = TAC_PROOF((asl, `val (est:int32) = 3`),
    REWRITE_TAC[est3; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV) in
  (* the handshake secrets of the entry: given by an implication with the
     ServerHello *)
  let sh = fnd `tls_sent_sh (tls_ev_msgs (tr:tls_ev list))` in
  let hsf = List.concat (mapfilter (fun (_,t) ->
    let c = concl t in
    if is_imp c && lhand c = concl sh then CONJUNCTS (MP t sh) else failwith
      "no")
    asl) in
  (DISJ2_TAC THEN
   REWRITE_TAC (eqs @ [hl2; tls_res_master]) THEN
   CONV_TAC (DEPTH_CONV hfr_slot_tm_conv) THEN
   hfr_triv_tac facts THEN
   REPEAT CONJ_TAC THEN
   (fun g ->
     try FIRST [FIRST_ASSUM ACCEPT_TAC;
          ACCEPT_TAC res;
          (hfr_keep_dec0 flem THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC estv;
                  (REWRITE_TAC[estv] THEN NO_TAC);
                  (REWRITE_TAC[ph] THEN FIRST_ASSUM ACCEPT_TAC);
                  (REWRITE_TAC[ph] THEN FIRST (map ACCEPT_TAC hsf))])] g
     with Failure _ -> ALL_TAC g)) (asl,w);;

(* the secrets atom: a disjunction with s2n_rel_secrets as its first part *)
let hfr_is_secrets_atom (w:term) : bool =
  is_disj w &&
  can (find_term (fun t ->
    try fst(dest_const t) = "s2n_rel_secrets" with Failure _ -> false)) w;;

let hfr_cl_secrets_cf_g (flem:thm) (facts:thm list) : tactic = fun g ->
  if hfr_is_secrets_atom (snd g)
  then (hfr_cl_secrets_cf flem facts THEN NO_TAC) g
  else failwith "hfr_cl_secrets_cf_g";;

(* the dispatcher of the atoms of the Finished kind *)
let hfr_atom_all_cf (flem:thm) (facts:thm list) : tactic = fun g ->
  FIRST [(hfr_atom_all flem facts THEN NO_TAC);
         hfr_cl_secrets_cf_g flem facts] g;;

(* the statements of the file have no free variables *)
let () =
  let ths = [S2N_HFRCF_SUBLIST_APPEND; S2N_HFRCF_SFIN_APPEND; S2N_HFRCF_TK;
    S2N_HFRCF_TIV; S2N_HFRCF_B64_ZERO; S2N_HFRCF_TLS_UINT8_0; S2N_HFRCF_SEQ0;
    S2N_HFR_TSU_DS] in
  if exists (fun th -> frees (concl th) <> []) ths
  then failwith "s2n_hsl_finish_read_cf_after.ml: free variables in a theorem";
  ();;
