(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_process_client_hello_spec.ml.                 *)
(*                                                                           *)
(* The function has 257 instructions, many paths, and large states (the      *)
(* connection has 4280 bytes, and the processing of the extensions changes   *)
(* it in ways that only the statement of the callee describes), so the proof *)
(* goes backwards through the code, in tails. A tail T_X is the theorem of   *)
(* the code from a label L_X, at which paths meet, to the return of the      *)
(* function, for the state that the paths to L_X leave: its statement        *)
(* (S2N_PRCH_TAIL_X_STMT_FN () or S2N_PRCH_TAIL_X_STMT) is built by a        *)
(* function of the variables, the pure facts, the atoms of the precondition  *)
(* (the memory facts that the tail needs), the postcondition and the frame,  *)
(* because of its size. The tails and their labels are A2 (0x51828), A1      *)
(* (0x5181c), B (0x51794), C (0x5177c), D (0x5175c), E (0x51738), F          *)
(* (0x5172c), G (0x51704; G' adds the unchanged parts of the connection), H *)
(* (0x516e4, with H_A for an actual protocol version of at most TLS 1.2 and  *)
(* H_B above it), I (0x516cc), P3 (0x516a4) and P1 (the entry 0x51640).      *)
(*                                                                           *)
(* A tail is proved by the initial state, a segment S_X (the code from L_X   *)
(* to the next call or label, proved for the variables of the tail, and in a *)
(* version S_X' that keeps the atoms of the memory that the later tails      *)
(* need, with ENSURES_FRAME_INVARIANT and the generic tactics of the kept    *)
(* atoms), the call of the callee through S2N_CONTRACT_SIM_TAC (whose        *)
(* statement is the theorem of the callee, an assumed statement of the spec  *)
(* files, so that the theorem has them as hypotheses), and the next tail by  *)
(* the same tactic. The contents of the connection after the writes of the   *)
(* function, and the fields of the connection that the callees read, are     *)
(* carried as numbers (s2n_prch_splice_gcc13_O2, s2n_elp_bytes_gcc13_O2),    *)
(* with lemmas for their parts, and with tactics (the atoms of the tails)    *)
(* that derive the facts of the callee's precondition from them.             *)
(*                                                                           *)
(* The last theorem is the tail P1 for the statement of the spec file, in    *)
(* which the terms that occur many times are abbreviated by variables (the   *)
(* equations at the start of the antecedent): they are substituted, and the  *)
(* tail applies.                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_PROCESS_CLIENT_HELLO_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_process_client_hello"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Tactics and lemmas for the proofs of the tails.                           *)
(* ------------------------------------------------------------------------- *)

(* Resolve guarded assumptions p ==> q whose antecedent conjuncts are all    *)
(* assumptions, adding q (repeat for nesting).                               *)
let S2N_PRCH_UNGUARD_ONCE =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let ok c =
      is_imp c &&
      (let p,q = dest_imp c in forall (fun x -> mem x facts) (conjuncts p)) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if not(ok c) then failwith "S2N_PCH_UNGUARD_ONCE" else
      let p,q = dest_imp c in
      let ps = conjuncts p in
      STRIP_ASSUME_TAC(MP th (end_itlist CONJ
        (map (fun x -> snd(find (fun (_,t) -> concl t = x) asl)) ps)))));;

let S2N_PRCH_UNGUARD = REPEAT S2N_PRCH_UNGUARD_ONCE;;

(* Keep the pure facts as they are (for rewriting callee instances) and add  *)
(* the copies with the ALL lists expanded (drivers of NONOVERLAPPING_TAC).   *)
let S2N_PRCH_EXPAND_COPIES =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let th' = REWRITE_RULE[ALL] th in
      if concl th' = concl th then failwith "same" else th') asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* split the conjunctions among the assumptions (keeping the pieces)         *)
let S2N_PRCH_SPLIT_CONJS =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      if is_conj(concl th) then th else failwith "noconj") asl in
    MAP_EVERY (fun th -> FIRST_X_ASSUM(fun t -> if t = th then ALL_TAC else
      NO_TAC) THEN STRIP_ASSUME_TAC th) ths);;

(* for each assumption !t. t < 4 ==> P t add P ct, from ct < 4               *)
let S2N_PRCH_INST_LT4 ct =
  let lt4 = mk_comb(mk_comb(`(<):num->num->bool`,ct),`4`) in
  SUBGOAL_THEN lt4 ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_forall c &&
         (let v,b = dest_forall c in
          is_imp b && (let a = lhand b in a = mk_comb(mk_comb(`(<):num->num->
            bool`,v),`4`)))
      then MP (SPEC ct th) (ASSUME lt4) else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* rewrite (with ths) the assumptions that mention a constant                *)
let S2N_PRCH_REWRITE_MENTIONING name ths =
  W(fun (asl,w) ->
    let mentions t = can (find_term (fun u -> is_const u && fst(dest_const u) =
      name)) t in
    MAP_EVERY (fun (_,th) ->
      if mentions (concl th) then
        FIRST_X_ASSUM(fun t -> if t = th then ASSUME_TAC(REWRITE_RULE ths th)
          else NO_TAC)
      else ALL_TAC) asl);;

let S2N_PRCH_WORD_PC_NZ = prove
 (`!pc k. pc + k < 2 EXP 64 /\ 0 < k ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(pc + k) MOD 2 EXP 64 = pc + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_PRCH_FALLBACK_MEM = prove
 (`!ok sp sch (n:num).
     s2n_sig_fallback_gcc13_O2 ok sp sch n = word 0 \/
     ?i. i < n /\ s2n_sig_fallback_gcc13_O2 ok sp sch n = (sch:num->int64) i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_sig_fallback_gcc13_O2];
    REWRITE_TAC[s2n_sig_fallback_gcc13_O2] THEN
    COND_CASES_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `n:num` THEN REWRITE_TAC[LT]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
     (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
    DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LT] THEN
    ASM_ARITH_TAC]);;

(* name the value of a read at a state: adds the assumption rt = v           *)
let S2N_PRCH_NAME_READ v rt =
  SUBGOAL_THEN (mk_exists(v,mk_eq(rt,v))) (X_CHOOSE_TAC v) THENL
   [EXISTS_TAC rt THEN REFL_TAC; ALL_TAC];;

(* the variables of a theorem, as the ilist of its application at the same   *)
(* names (the state placeholder s for returnaddress and stackpointer)        *)
let S2N_PRCH_ILIST th = fst(strip_forall(concl th));;

(* for each assumption x = word 0 or ~(x = word 0), the val form, which      *)
(* resolves CBZ and CBNZ                                                     *)
let S2N_PRCH_VALS =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    if is_eq c' && (let r = rand c' in is_comb r && is_const(rator r) &&
                    fst(dest_const(rator r)) = "word" && rand r = `0`) &&
       (let ty = type_of (lhand c') in
        match ty with Tyapp("word",_) -> true | _ -> false)
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_PRCH_BGT32 = prove
 (`!mn:int32.
     (~(val (word_sub (word_zx(word_zx mn:int64):int32) (word 0)) = 0) /\
      (ival (word_sub (word_zx(word_zx mn:int64):int32) (word 0)) < &0 <=>
       ~(ival (word_zx(word_zx mn:int64):int32) - &0 =
         ival (word_sub (word_zx(word_zx mn:int64):int32) (word 0))))) <=>
     0 < val mn /\ val mn < 2 EXP 31`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; INT_SUB_RZERO] THEN
  REWRITE_TAC[TAUT `(p <=> ~ q) <=> ~(p <=> q)`; ival; DIMINDEX_32] THEN
  MP_TAC(ISPEC `mn:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_CASES_TAC `val(mn:int32) < 2147483648` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_LT_REFL] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_LT_SUB_RADD] THEN
  REWRITE_TAC[INT_ARITH `a + &4294967296:int = &4294967296 + a`] THEN
  ASM_ARITH_TAC);;

let S2N_PRCH_NZ_ADD = prove
 (`!(a:int64) k. 0 < val a + k /\ val a + k < 2 EXP 64
                 ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add a (word k):int64 = word(val a + k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(val(a:int64) + k) MOD 2 EXP 64 = val a + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tails A1 and A2: the statements.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_PRCH_TAIL_A1_STMT_FN =
 let t =
 `!(conn:(64)word) (sec:(64)word) (a_cs:(64)word) (mode:(32)word) (a_v:(8)word)
   (a_kex:(64)word) (a_auth:(32)word) (a_eph:(8)word) (a_cur:(64)word)
   (a_ptype:(32)word) (config:(64)word) (override:(64)word) (cpolicy:(64)word)
   (a_prefs:(64)word) (a_count:num) (a_sarr:(64)word) (a_sch:num->(64)word)
   (a_iana:num->(16)word) (a_hash:num->(32)word) (a_alg:num->(32)word)
   (a_minv:num->(8)word) (a_maxv:num->(8)word) (a_lnid:num->(16)word)
   (a_curve:num->(64)word) (a_cnid:num->(32)word) (a_cflags:(8)word)
   (fflags:(8)word) (fex:(8)word) (fwc:(8)word) (fem:num->(64)word) (fwm:num->
   (64)word) (dc:num->(64)word) (a_pk:num->(64)word) (a_ch:num->(64)word)
   (a_hd:num->(64)word) (a_hpt:num->(32)word) (a_hnid:num->(32)word)
   (a_ss:((16)word)list) (a_ok:num->bool) (pc:num) (returnaddress:(64)word)
   (stackpointer:(64)word) (tga:(64)word) (tlsb:(64)word) (ea:(64)word)
   (el:num) (ev:num) (x29_init:(64)word) (x19_init:(64)word)
   (x20_init:(64)word).
     aligned 4096 (word pc:int64) /\
     pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     (!i. a_ok i <=> s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 a_cflags \/ ~(config
       = word 0) /\ bit 1 fflags) mode a_auth a_kex a_eph (\t.
       s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)) a_pk a_ch
       a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i)
       (a_lnid i) (a_cnid i)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208)) [word
       pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word(pc
       + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       [word pc,libs2n_size; word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(sec = word 0) ==> ALL (nonoverlapping
       (sec,8)) [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
       (~(a_cs = word 0) ==> ALL (nonoverlapping (a_cs,s2n_cipher_suite_size))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ (~(a_kex
       = word 0) ==> ALL (nonoverlapping (a_kex,1)) [word_sub stackpointer
       (word 208),208; tlsb,libs2n_tls_size]))) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,s2n_config_size)) [word_sub stackpointer (word
       208),208; tlsb,libs2n_tls_size] /\ (~(override = word 0 /\ cpolicy =
       word 0) ==> ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override), s2n_security_policy_size)) [word_sub stackpointer (word
       208),208; tlsb,libs2n_tls_size] /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ (!i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 208),208; tlsb,libs2n_tls_size]))))) /\
     (!t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc
       t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2 fex
       fwc (fem t) (fwm t) (dc t), 16)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping
       (word_add (a_ch t) (word 8),8)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping
       (a_hd t,68)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size]))) /\
     64 <= val stackpointer /\ val stackpointer + 64 <= 2 EXP 64 /\ 208 <= val
       stackpointer /\
     ~(conn = word 0) /\ ~(sec = word 0) /\ ~(a_cs = word 0) /\ ~(config = word
       0) /\ ~(mode = word 1) /\ ~(a_kex = word(pc + data_s2n_rsa)) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       208),208; conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word(pc +
       libs2n_data),libs2n_data_size; ea,el; config,s2n_config_size] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 64),128) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),128)) [word
       pc,libs2n_size; word(pc + got_tls_get_addr),8; word(pc +
       got_s2n_null_sig_scheme),8; word(pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word(pc +
       got_tls_get_addr),8; word(pc + got_s2n_null_sig_scheme),8; word(pc +
       data_s_s2n_stack_traces_enabled),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,libs2n_size;
       word(pc + got_tls_get_addr),8; word(pc +
       data_s_s2n_stack_traces_enabled),1; word_sub stackpointer (word 64),128;
       tlsb,libs2n_tls_size; ea,el] /\
     (!x. ~(x = word 0) /\ (x = word(pc + data_s2n_ecdsa_sha1) \/ x = word(pc +
       data_s2n_rsa_pkcs1_md5_sha1) \/ ?i. i < a_count /\ x = a_sch i) ==>
       nonoverlapping (word_sub stackpointer (word 64),128) (word_add x (word
       s2n_signature_scheme__sig_alg),4) /\ ALL (nonoverlapping (word_add x
       (word s2n_signature_scheme__sig_alg),4)) [conn,s2n_connection_size;
       tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x5181c) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64(word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64(word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64(word_add stackpointer (word 24))) s =
                 x20_init /\
               (~(conn = word 0) ==> read (memory :> bytes64(word_add conn
                 (word s2n_connection__secure))) s = sec /\ read (memory :>
                 bytes32(word_add conn (word s2n_connection__mode))) s = mode
                 /\ read (memory :> bytes8(word_add conn (word
                 s2n_connection__actual_protocol_version))) s = a_v /\ read
                 (memory :> bytes64(word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme))) s
                 = a_cur /\ read (memory :> bytes32(word_add conn (word
                 s2n_connection__handshake_params__client_cert_pkey_type))) s =
                 a_ptype /\ read (memory :> bytes64(word_add conn (word
                 s2n_connection__config))) s = config /\ read (memory :>
                 bytes64(word_add conn (word
                 s2n_connection__security_policy_override))) s = override /\
                 read (memory :> bytes8 conn) s = a_cflags /\ read (memory :>
                 bytes8(word_add conn (word
                 s2n_connection__handshake_params__exact_sni_match_exists))) s
                 = fex /\ read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__wc_sni_match_exists))) s =
                 fwc /\ (!t. t < 4 ==> read (memory :> bytes64(word_add conn
                 (word (s2n_connection__handshake_params__exact_sni_matches + 8
                 * t)))) s = fem t /\ read (memory :> bytes64(word_add conn
                 (word (s2n_connection__handshake_params__wc_sni_matches + 8 *
                 t)))) s = fwm t) /\ s2n_sig_scheme_list_gcc13_O2 (word_add
                 conn (word
                 s2n_connection__handshake_params__peer_sig_scheme_list)) a_ss
                 s /\ (~(sec = word 0) ==> read (memory :> bytes64 sec) s =
                 a_cs /\ (~(a_cs = word 0) ==> read (memory :> bytes64(word_add
                 a_cs (word s2n_cipher_suite__key_exchange_alg))) s = a_kex /\
                 read (memory :> bytes32(word_add a_cs (word
                 s2n_cipher_suite__auth_method))) s = a_auth /\ (~(a_kex = word
                 0) ==> read (memory :> bytes8 a_kex) s = a_eph))) /\ (~(config
                 = word 0) ==> read (memory :> bytes64(word_add config (word
                 s2n_config__security_policy))) s = cpolicy /\ read (memory :>
                 bytes8 config) s = fflags /\ (!t. t < 4 ==> read (memory :>
                 bytes64(word_add config
                 (word(s2n_config__default_certs_by_type + 8 * t)))) s = dc t)
                 /\ (~(override = word 0 /\ cpolicy = word 0) ==> read (memory
                 :> bytes64(word_add (if override = word 0 then cpolicy else
                 override) (word s2n_security_policy__signature_preferences)))
                 s = a_prefs /\ (~(a_prefs = word 0) ==> read (memory :> bytes8
                 a_prefs) s = word a_count /\ read (memory :> bytes64(word_add
                 a_prefs (word s2n_signature_preferences__signature_schemes)))
                 s = a_sarr /\ (!i. i < a_count ==> read (memory :>
                 bytes64(word_add a_sarr (word(8 * i)))) s = a_sch i /\
                 (~(a_sch i = word 0) ==> read (memory :> bytes16 (a_sch i)) s
                 = a_iana i /\ read (memory :> bytes32 (word_add (a_sch i)
                 (word s2n_signature_scheme__hash_alg))) s = a_hash i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word
                 s2n_signature_scheme__sig_alg))) s = a_alg i /\ read (memory
                 :> bytes8 (word_add (a_sch i) (word
                 s2n_signature_scheme__minimum_protocol_version))) s = a_minv i
                 /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 s2n_signature_scheme__maximum_protocol_version))) s = a_maxv i
                 /\ read (memory :> bytes16 (word_add (a_sch i) (word
                 s2n_signature_scheme__libcrypto_nid))) s = a_lnid i /\ read
                 (memory :> bytes64 (word_add (a_sch i) (word
                 s2n_signature_scheme__signature_curve))) s = a_curve i /\ read
                 (memory :> bytes32 (word_add (a_curve i) (word
                 s2n_ecc_named_curve__libcrypto_nid))) s = a_cnid i)))))) /\
               (!t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t)
                 (fwm t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)))
                 s = a_ch t /\ read (memory :> bytes64(word_add
                 (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t))
                 (word s2n_cert_chain_and_key__private_key))) s = a_pk t /\
                 (~(a_ch t = word 0) ==> read (memory :> bytes64(word_add (a_ch
                 t) (word s2n_cert_chain__head))) s = a_hd t /\ (~(a_hd t =
                 word 0) ==> read (memory :> bytes32 (a_hd t)) s = a_hpt t /\
                 read (memory :> bytes32(word_add (a_hd t) (word
                 s2n_cert__info__public_key_nid))) s = a_hnid t))) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa))) s = word(pc +
                 data_s2n_rsa) /\
               read (memory :> bytes64(word(pc + got_s2n_null_sig_scheme))) s =
                 word(pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_md5_sha1)))
                 s = word(pc + data_s2n_rsa_pkcs1_md5_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_ecdsa_sha1))) s =
                 word(pc + data_s2n_ecdsa_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_sha1))) s =
                 word(pc + data_s2n_rsa_pkcs1_sha1) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8 (word(pc +
                 data_s_s2n_stack_traces_enabled))) s = word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\
               (if ~(s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype
                       config override cpolicy a_prefs a_count a_iana a_ok
                       a_ss = NONE)
                then read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word(s2n_prch_code_gcc13_O2
                           (s2n_prch_sa_err_gcc13_O2 pc a_v mode
                             a_ptype config override cpolicy a_prefs a_count
                             a_iana a_ok a_ss))
                else s2n_prch_sa_stored_gcc13_O2 pc a_v a_auth
                      mode a_ptype a_count a_sch a_iana a_ok a_ss
                      (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                       s) /\
                     s2n_prch_sc_post_gcc13_O2 pc conn
                      (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                       s)
                      (read (memory :> bytes32(word_add
                        (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                         s) (word s2n_signature_scheme__sig_alg))) s)
                      fex fwc fem fwm dc tlsb s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
                      memory :> bytes(word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme),24);
                      memory :> bytes(tlsb,libs2n_tls_size)])` in
 fun () -> t;;

let S2N_PRCH_EXEC_FN = fun () -> S2N_PROCESS_CLIENT_HELLO_GCC13_O2_EXEC;;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_process_client_hello"; "s2n_select_certs_for_server_auth";
   "s2n_connection__handshake_params__our_chain_and_key"];;

(* the slot of the chosen chain: out = conn + 1432                           *)
let () = assert (layout "s2n_connection__handshake_params__our_chain_and_key"
                 = 1432);;

let S2N_PRCH_TAIL_A2_STMT_FN =
 let t = `!(conn:int64) (scheme:int64) (alg:int32) (ex:byte) (wc:byte)
   (em:num->int64)
   (wm:num->int64) (config:int64) (dc:num->int64) pc returnaddress stackpointer
     tga
   tlsb ea el ev x29_init x19_init x20_init.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     64 <= val stackpointer /\ val stackpointer + 64 <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 64),128) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_s2n_null_sig_scheme),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_s2n_null_sig_scheme),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),128))
         [conn,s2n_connection_size; config,s2n_config_size] /\
     (~(scheme = word 0)
      ==> nonoverlapping (word_sub stackpointer (word 64),128)
            (word_add scheme (word s2n_signature_scheme__sig_alg),4) /\
          ALL (nonoverlapping (word_add conn (word 1432),8))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 64),128; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x51828) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64(word_add stackpointer (word 8))) s =
               returnaddress /\
               read (memory :> bytes64(word_add stackpointer (word 16))) s =
               x19_init /\
               read (memory :> bytes64(word_add stackpointer (word 24))) s =
               x20_init /\
               read (memory :> bytes64(word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme)))
                    s = scheme /\
               read (memory :> bytes32(word_add scheme
                      (word s2n_signature_scheme__sig_alg))) s = alg /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__exact_sni_match_exists)))
                    s = ex /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__wc_sni_match_exists)))
                    s = wc /\
               (!t. t < 4
                    ==> read (memory :> bytes64(word_add conn (word
                          (s2n_connection__handshake_params__exact_sni_matches
                           + 8 * t)))) s = em t /\
                        read (memory :> bytes64(word_add conn (word
                          (s2n_connection__handshake_params__wc_sni_matches
                           + 8 * t)))) s = wm t) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               (!t. t < 4
                    ==> read (memory :> bytes64(word_add config (word
                          (s2n_config__default_certs_by_type + 8 * t)))) s =
                        dc t) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_s2n_null_sig_scheme))) s =
               word(pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\
               s2n_prch_sc_post_gcc13_O2 pc conn scheme alg ex wc em wm dc
                tlsb s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)] ,,
           (if scheme = word 0 \/
               4 <= s2n_scfsa_cert_type_gcc13_O2 pc scheme alg
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if s2n_compatible_cert_gcc13_O2 ex wc
                     (em(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
                     (wm(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
                     (dc(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)) = word 0
            then MAYCHANGE [memory :> bytes(word_add conn (word 1432),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn (word 1432),8)]))` in
 fun () -> t;;

(* ------------------------------------------------------------------------- *)
(* Tail A2, from 0x51828: the call of s2n_select_certs_for_server_auth and   *)
(* the epilogue.                                                             *)
(* ------------------------------------------------------------------------- *)

(* proof of the tail A2: from 0x51828, the call of                           *)
(* s2n_select_certs_for_server_auth and the epilogue                         *)
let S2N_PRCH_A2_CT = `s2n_scfsa_cert_type_gcc13_O2 pc scheme alg`;;

let S2N_PRCH_A2_COMPAT = `s2n_compatible_cert_gcc13_O2 ex wc
  (em(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
  (wm(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
  (dc(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)) = word 0`;;

let s2n_prch_a2_ct_tm sch = subst [sch,`scheme:int64`] S2N_PRCH_A2_CT;;

let S2N_PRCH_A2_FLOW sch extra =
  S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_UNGUARD THEN
  extra THEN
  ARM_STEPS_TAC (S2N_PRCH_EXEC_FN()) (1--3) THEN
  S2N_SUBROUTINE_SIM_TAC
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_EXEC_FN(),
   S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  [`conn:int64`; `word_add conn (word 1432):int64`; sch;
   `alg:int32`; `ex:byte`; `wc:byte`;
   subst [s2n_prch_a2_ct_tm sch,`ct:num`] `read (memory :> bytes64 (word_add
     conn (word (1440 + 8 * ct)))) s:int64`;
   subst [s2n_prch_a2_ct_tm sch,`ct:num`] `read (memory :> bytes64 (word_add
     conn (word (1472 + 8 * ct)))) s:int64`;
   `config:int64`;
   subst [s2n_prch_a2_ct_tm sch,`ct:num`] `read (memory :> bytes64 (word_add
     config (word (24 + 8 * ct)))) s:int64`;
   `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 4 THEN
  ARM_STEPS_TAC (S2N_PRCH_EXEC_FN()) (5--8) THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[s2n_prch_sc_post_gcc13_O2] THEN
  ASM_REWRITE_TAC[];;

let S2N_PRCH_TAIL_A2 = prove(S2N_PRCH_TAIL_A2_STMT_FN(),
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ASM_CASES_TAC `scheme:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN S2N_PRCH_A2_FLOW `word 0:int64` ALL_TAC;
    ASM_CASES_TAC `4 <= s2n_scfsa_cert_type_gcc13_O2 pc scheme alg` THENL
     [S2N_PRCH_A2_FLOW `scheme:int64` ALL_TAC;
      ASM_CASES_TAC S2N_PRCH_A2_COMPAT THENL
       [S2N_PRCH_A2_FLOW `scheme:int64` (S2N_PRCH_INST_LT4 S2N_PRCH_A2_CT);
        S2N_PRCH_A2_FLOW `scheme:int64` (S2N_PRCH_INST_LT4
          S2N_PRCH_A2_CT)]]]);;

(* ------------------------------------------------------------------------- *)
(* Tail A1, from 0x5181c: the call of s2n_signature_algorithm_select.        *)
(* ------------------------------------------------------------------------- *)

(* proof of the tail A1: from 0x5181c, the call of                           *)
(* s2n_signature_algorithm_select                                            *)
let S2N_PRCH_A1_ILIST =
  [`conn:int64`; `sec:int64`; `a_cs:int64`; `mode:int32`; `a_v:byte`;
   `a_kex:int64`; `a_auth:int32`; `a_eph:byte`; `a_cur:int64`;
   `a_ptype:int32`; `config:int64`; `override:int64`; `cpolicy:int64`;
   `a_prefs:int64`; `a_count:num`; `a_sarr:int64`; `a_sch:num->int64`;
   `a_iana:num->int16`; `a_hash:num->int32`; `a_alg:num->int32`;
   `a_minv:num->byte`; `a_maxv:num->byte`; `a_lnid:num->int16`;
   `a_curve:num->int64`; `a_cnid:num->int32`; `a_cflags:byte`;
   `fflags:byte`; `fex:byte`; `fwc:byte`; `fem:num->int64`; `fwm:num->int64`;
   `dc:num->int64`; `a_pk:num->int64`; `a_ch:num->int64`; `a_hd:num->int64`;
   `a_hpt:num->int32`; `a_hnid:num->int32`; `a_ss:int16 list`;
   `a_ok:num->bool`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_PRCH_A1_SA_THM =
  REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]
   S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PRCH_A1_PRE =
  S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_UNGUARD THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PRCH_SPLIT_CONJS THEN
  ARM_STEPS_TAC (S2N_PRCH_EXEC_FN()) (1--2) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_EXEC_FN(), S2N_PRCH_A1_SA_THM)
   S2N_PRCH_A1_ILIST 3;;

let S2N_PRCH_A2_ILIST_A1 =
  let sl = `read (memory :> bytes64 (word_add conn (word 1416))) s:int64` in
  [`conn:int64`; sl; `alg4:int32`;
   `fex:byte`; `fwc:byte`; `fem:num->int64`; `fwm:num->int64`;
   `config:int64`; `dc:num->int64`; `pc:num`; `returnaddress:int64`;
   `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`; `x29_init:int64`; `x19_init:int64`; `x20_init:int64`];;

let S2N_PRCH_A1_APPLY_A2_RAW =
  S2N_CONTRACT_SIM_TAC (S2N_PRCH_EXEC_FN()) S2N_PRCH_TAIL_A2
    S2N_PRCH_A2_ILIST_A1 5;;

(* the frame of the tail is conditional: split on its conditions             *)
let S2N_PRCH_A1_APPLY_A2 sch =
  let alg = `alg4:int32` in
  let ct = subst [sch,`x:int64`; alg,`a:int32`]
    `s2n_scfsa_cert_type_gcc13_O2 pc (x:int64) (a:int32)` in
  let c1 = subst [ct,`ct:num`] `4 <= (ct:num)` in
  let c2 = subst [ct,`ct:num`]
    `s2n_compatible_cert_gcc13_O2 fex fwc ((fem:num->int64) (ct:num))
      ((fwm:num->int64) ct) ((dc:num->int64) ct) = word 0` in
  S2N_PRCH_NAME_READ `alg4:int32`
    (subst [sch,`x:int64`] `read (memory :> bytes32 (word_add (x:int64) (word
      20))) s4:int32`) THEN
  ASM_CASES_TAC c1 THENL
   [S2N_PRCH_A1_APPLY_A2_RAW;
    ASM_CASES_TAC c2 THEN S2N_PRCH_A1_APPLY_A2_RAW];;

(* the scheme x is not NULL and is a member: instantiate the fact for SC     *)
let S2N_PRCH_A1_INST_X x mem_tac =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && can (find_term (fun u -> is_const u && fst(dest_const u)
      = "nonoverlapping")) c &&
       (let v,b = dest_forall c in is_imp b && is_conj(lhand b))
    then MP_TAC(SPEC x th) else failwith "no") THEN
  ANTS_TAC THENL [mem_tac; STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES];;

let S2N_PRCH_A1_DROP_OKDEF =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && is_iff(snd(dest_forall c)) &&
       rator(lhand(snd(dest_forall c))) = `a_ok:num->bool`
    then ALL_TAC else NO_TAC);;

let S2N_PRCH_A1_END =
  S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_prch_sa_err_gcc13_O2; s2n_prch_sa_stored_gcc13_O2] THEN
  ASM_REWRITE_TAC[];;

let S2N_PRCH_A1_SLOT_NORM =
  S2N_PRCH_REWRITE_MENTIONING "s2n_sig_scheme_slot_gcc13_O2"
   [s2n_sig_scheme_slot_gcc13_O2; ASSUME `~(mode:int32 = word 1)`];;

(* v <= 32: the legacy default scheme                                        *)
let S2N_PRCH_A1_LEAF_V32 auth_case =
  S2N_PRCH_A1_PRE THEN S2N_PRCH_A1_SLOT_NORM THEN ARM_STEPS_TAC
    (S2N_PRCH_EXEC_FN()) [4] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(word(pc + 1026864):int64 = word 0) /\ ~(word(pc +
    1027200):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_PRCH_WORD_PC_NZ THEN ASM_ARITH_TAC; ALL_TAC]
     THEN
  (if auth_case then
     S2N_PRCH_A1_INST_X `word(pc + 1026864):int64` (ASM_REWRITE_TAC[] THEN
       CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISJ1_TAC THEN REFL_TAC])
   else
     S2N_PRCH_A1_INST_X `word(pc + 1027200):int64` (ASM_REWRITE_TAC[] THEN
       CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISJ2_TAC THEN DISJ1_TAC THEN
       REFL_TAC])) THEN
  S2N_PRCH_A1_APPLY_A2 (if auth_case then `word(pc + 1026864):int64` else
    `word(pc + 1027200):int64`) THEN
  S2N_PRCH_A1_END;;

let S2N_PRCH_A1_ERR_LEAF =
  S2N_PRCH_A1_PRE THEN ARM_STEPS_TAC (S2N_PRCH_EXEC_FN()) (4--9) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_prch_sa_err_gcc13_O2] THEN
  ASM_REWRITE_TAC[s2n_prch_code_gcc13_O2; distinctness "option"];;

let S2N_PRCH_A1_OK_NZ =
  SUBGOAL_THEN `!(k:num). (a_ok:num->bool) k ==> ~((a_sch:num->int64) k = word
    0)` ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_forall c && is_iff(snd(dest_forall c)) &&
         rator(lhand(snd(dest_forall c))) = `a_ok:num->bool`
      then MP_TAC(SPEC `k:num` th) else NO_TAC) THEN
    REWRITE_TAC[s2n_sig_scheme_ok_gcc13_O2] THEN CONV_TAC TAUT;
    ALL_TAC];;

(* offered scheme: the slot is a_sch i for the i that the callee found       *)
let S2N_PRCH_A1_OFFERED =
  S2N_PRCH_A1_PRE THEN S2N_PRCH_A1_SLOT_NORM THEN
  ARM_STEPS_TAC (S2N_PRCH_EXEC_FN()) [4] THEN
  SUBGOAL_THEN `~((a_sch:num->int64) i = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let c = concl th in
      if not(is_forall c) && not(is_iff c) &&
         can (find_term (fun u -> u = `s2n_sig_scheme_ok_gcc13_O2`)) c &&
         can (find_term (fun u -> u = `(a_sch:num->int64) i`)) c
      then ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_sig_scheme_ok_gcc13_O2] th))
      else NO_TAC);
    ALL_TAC] THEN
  S2N_PRCH_A1_INST_X `(a_sch:num->int64) i`
   (ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]) THEN
  S2N_PRCH_A1_APPLY_A2 `(a_sch:num->int64) i` THEN S2N_PRCH_A1_END THEN
  EXISTS_TAC `i:num` THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];;

(* no offered scheme but a valid one: the fallback                           *)
let S2N_PRCH_A1_FB = `s2n_sig_fallback_gcc13_O2 a_ok (\i. (a_sch:num->int64) i
  = word(pc + data_s2n_rsa_pkcs1_sha1) \/ a_sch i = word(pc +
  data_s2n_ecdsa_sha1)) a_sch a_count`;;

let S2N_PRCH_A1_FALLBACK =
  S2N_PRCH_A1_PRE THEN S2N_PRCH_A1_SLOT_NORM THEN
  ARM_STEPS_TAC (S2N_PRCH_EXEC_FN()) [4] THEN S2N_PRCH_A1_OK_NZ THEN
  SUBGOAL_THEN (mk_neg(mk_eq(S2N_PRCH_A1_FB,`word 0:int64`))) ASSUME_TAC THENL
   [MP_TAC(SPECL [`a_ok:num->bool`;
      `\i. (a_sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/ a_sch i
        = word(pc + data_s2n_ecdsa_sha1)`;
      `a_sch:num->int64`; `a_count:num`] S2N_SIG_FALLBACK_GCC13_O2_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a_ok:num->bool`;
      `\i. (a_sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/ a_sch i
        = word(pc + data_s2n_ecdsa_sha1)`;
      `a_sch:num->int64`; `a_count:num`] S2N_PRCH_FALLBACK_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  S2N_PRCH_A1_INST_X S2N_PRCH_A1_FB
   (ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    FIRST_ASSUM ACCEPT_TAC) THEN
  S2N_PRCH_A1_APPLY_A2 S2N_PRCH_A1_FB THEN S2N_PRCH_A1_END;;

let S2N_PRCH_TAIL_A1 = prove(S2N_PRCH_TAIL_A1_STMT_FN(),
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN
  ASM_CASES_TAC `val (a_v:byte) <= 32` THENL
   [ASM_CASES_TAC `a_auth:int32 = word 1` THENL
     [S2N_PRCH_A1_LEAF_V32 true; S2N_PRCH_A1_LEAF_V32 false];
    ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
     [S2N_PRCH_A1_ERR_LEAF;
      ASM_CASES_TAC `a_prefs:int64 = word 0` THENL
       [S2N_PRCH_A1_ERR_LEAF;
        ASM_CASES_TAC `?i. i < a_count /\ a_ok i /\ MEM ((a_iana:num->int16) i)
          (a_ss:int16 list)` THENL
         [S2N_PRCH_A1_OFFERED;
          ASM_CASES_TAC `?i. i < a_count /\ (a_ok:num->bool) i` THENL
           [S2N_PRCH_A1_FALLBACK; S2N_PRCH_A1_ERR_LEAF]]]]]);;

(* ------------------------------------------------------------------------- *)
(* Tail B, from 0x51794: the test of the chosen PSK.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PRCH_TAIL_B_STMT_FN =
 let t =
 `!(conn:(64)word) (sec:(64)word) (a_cs:(64)word) (mode:(32)word) (a_v:(8)word)
   (a_kex:(64)word) (a_auth:(32)word) (a_eph:(8)word) (a_cur:(64)word)
   (a_ptype:(32)word) (config:(64)word) (override:(64)word) (cpolicy:(64)word)
   (a_prefs:(64)word) (a_count:num) (a_sarr:(64)word) (a_sch:num->(64)word)
   (a_iana:num->(16)word) (a_hash:num->(32)word) (a_alg:num->(32)word)
   (a_minv:num->(8)word) (a_maxv:num->(8)word) (a_lnid:num->(16)word)
   (a_curve:num->(64)word) (a_cnid:num->(32)word) (a_cflags:(8)word)
   (fflags:(8)word) (fex:(8)word) (fwc:(8)word) (fem:num->(64)word) (fwm:num->
   (64)word) (dc:num->(64)word) (a_pk:num->(64)word) (a_ch:num->(64)word)
   (a_hd:num->(64)word) (a_hpt:num->(32)word) (a_hnid:num->(32)word)
   (a_ss:((16)word)list) (a_ok:num->bool) (pc:num) (returnaddress:(64)word)
   (stackpointer:(64)word) (tga:(64)word) (tlsb:(64)word) (ea:(64)word)
   (el:num) (ev:num) (x29_init:(64)word) (x19_init:(64)word)
   (x20_init:(64)word) (psk:(64)word).
     aligned 4096 (word pc:int64) /\
     pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     (!i. a_ok i <=> s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 a_cflags \/ ~(config
       = word 0) /\ bit 1 fflags) mode a_auth a_kex a_eph (\t.
       s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)) a_pk a_ch
       a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i)
       (a_lnid i) (a_cnid i)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208)) [word
       pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word(pc
       + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       [word pc,libs2n_size; word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(sec = word 0) ==> ALL (nonoverlapping
       (sec,8)) [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
       (~(a_cs = word 0) ==> ALL (nonoverlapping (a_cs,s2n_cipher_suite_size))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ (~(a_kex
       = word 0) ==> ALL (nonoverlapping (a_kex,1)) [word_sub stackpointer
       (word 208),208; tlsb,libs2n_tls_size]))) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,s2n_config_size)) [word_sub stackpointer (word
       208),208; tlsb,libs2n_tls_size] /\ (~(override = word 0 /\ cpolicy =
       word 0) ==> ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override), s2n_security_policy_size)) [word_sub stackpointer (word
       208),208; tlsb,libs2n_tls_size] /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ (!i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 208),208; tlsb,libs2n_tls_size]))))) /\
     (!t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc
       t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2 fex
       fwc (fem t) (fwm t) (dc t), 16)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping
       (word_add (a_ch t) (word 8),8)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping
       (a_hd t,68)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size]))) /\
     64 <= val stackpointer /\ val stackpointer + 64 <= 2 EXP 64 /\ 208 <= val
       stackpointer /\
     ~(conn = word 0) /\ ~(sec = word 0) /\ ~(a_cs = word 0) /\ ~(config = word
       0) /\ ~(mode = word 1) /\ ~(a_kex = word(pc + data_s2n_rsa)) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       208),208; conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word(pc +
       libs2n_data),libs2n_data_size; ea,el; config,s2n_config_size] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 64),128) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),128)) [word
       pc,libs2n_size; word(pc + got_tls_get_addr),8; word(pc +
       got_s2n_null_sig_scheme),8; word(pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word(pc +
       got_tls_get_addr),8; word(pc + got_s2n_null_sig_scheme),8; word(pc +
       data_s_s2n_stack_traces_enabled),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,libs2n_size;
       word(pc + got_tls_get_addr),8; word(pc +
       data_s_s2n_stack_traces_enabled),1; word_sub stackpointer (word 64),128;
       tlsb,libs2n_tls_size; ea,el] /\
     (!x. ~(x = word 0) /\ (x = word(pc + data_s2n_ecdsa_sha1) \/ x = word(pc +
       data_s2n_rsa_pkcs1_md5_sha1) \/ ?i. i < a_count /\ x = a_sch i) ==>
       nonoverlapping (word_sub stackpointer (word 64),128) (word_add x (word
       s2n_signature_scheme__sig_alg),4) /\ ALL (nonoverlapping (word_add x
       (word s2n_signature_scheme__sig_alg),4)) [conn,s2n_connection_size;
       tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x51794) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64(word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64(word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64(word_add stackpointer (word 24))) s =
                 x20_init /\
               read (memory :> bytes64(word_add conn (word
                 s2n_connection__psk_params__chosen_psk))) s = psk /\
               (~(conn = word 0) ==> read (memory :> bytes64(word_add conn
                 (word s2n_connection__secure))) s = sec /\ read (memory :>
                 bytes32(word_add conn (word s2n_connection__mode))) s = mode
                 /\ read (memory :> bytes8(word_add conn (word
                 s2n_connection__actual_protocol_version))) s = a_v /\ read
                 (memory :> bytes64(word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme))) s
                 = a_cur /\ read (memory :> bytes32(word_add conn (word
                 s2n_connection__handshake_params__client_cert_pkey_type))) s =
                 a_ptype /\ read (memory :> bytes64(word_add conn (word
                 s2n_connection__config))) s = config /\ read (memory :>
                 bytes64(word_add conn (word
                 s2n_connection__security_policy_override))) s = override /\
                 read (memory :> bytes8 conn) s = a_cflags /\ read (memory :>
                 bytes8(word_add conn (word
                 s2n_connection__handshake_params__exact_sni_match_exists))) s
                 = fex /\ read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__wc_sni_match_exists))) s =
                 fwc /\ (!t. t < 4 ==> read (memory :> bytes64(word_add conn
                 (word (s2n_connection__handshake_params__exact_sni_matches + 8
                 * t)))) s = fem t /\ read (memory :> bytes64(word_add conn
                 (word (s2n_connection__handshake_params__wc_sni_matches + 8 *
                 t)))) s = fwm t) /\ s2n_sig_scheme_list_gcc13_O2 (word_add
                 conn (word
                 s2n_connection__handshake_params__peer_sig_scheme_list)) a_ss
                 s /\ (~(sec = word 0) ==> read (memory :> bytes64 sec) s =
                 a_cs /\ (~(a_cs = word 0) ==> read (memory :> bytes64(word_add
                 a_cs (word s2n_cipher_suite__key_exchange_alg))) s = a_kex /\
                 read (memory :> bytes32(word_add a_cs (word
                 s2n_cipher_suite__auth_method))) s = a_auth /\ (~(a_kex = word
                 0) ==> read (memory :> bytes8 a_kex) s = a_eph))) /\ (~(config
                 = word 0) ==> read (memory :> bytes64(word_add config (word
                 s2n_config__security_policy))) s = cpolicy /\ read (memory :>
                 bytes8 config) s = fflags /\ (!t. t < 4 ==> read (memory :>
                 bytes64(word_add config
                 (word(s2n_config__default_certs_by_type + 8 * t)))) s = dc t)
                 /\ (~(override = word 0 /\ cpolicy = word 0) ==> read (memory
                 :> bytes64(word_add (if override = word 0 then cpolicy else
                 override) (word s2n_security_policy__signature_preferences)))
                 s = a_prefs /\ (~(a_prefs = word 0) ==> read (memory :> bytes8
                 a_prefs) s = word a_count /\ read (memory :> bytes64(word_add
                 a_prefs (word s2n_signature_preferences__signature_schemes)))
                 s = a_sarr /\ (!i. i < a_count ==> read (memory :>
                 bytes64(word_add a_sarr (word(8 * i)))) s = a_sch i /\
                 (~(a_sch i = word 0) ==> read (memory :> bytes16 (a_sch i)) s
                 = a_iana i /\ read (memory :> bytes32 (word_add (a_sch i)
                 (word s2n_signature_scheme__hash_alg))) s = a_hash i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word
                 s2n_signature_scheme__sig_alg))) s = a_alg i /\ read (memory
                 :> bytes8 (word_add (a_sch i) (word
                 s2n_signature_scheme__minimum_protocol_version))) s = a_minv i
                 /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 s2n_signature_scheme__maximum_protocol_version))) s = a_maxv i
                 /\ read (memory :> bytes16 (word_add (a_sch i) (word
                 s2n_signature_scheme__libcrypto_nid))) s = a_lnid i /\ read
                 (memory :> bytes64 (word_add (a_sch i) (word
                 s2n_signature_scheme__signature_curve))) s = a_curve i /\ read
                 (memory :> bytes32 (word_add (a_curve i) (word
                 s2n_ecc_named_curve__libcrypto_nid))) s = a_cnid i)))))) /\
               (!t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t)
                 (fwm t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)))
                 s = a_ch t /\ read (memory :> bytes64(word_add
                 (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t))
                 (word s2n_cert_chain_and_key__private_key))) s = a_pk t /\
                 (~(a_ch t = word 0) ==> read (memory :> bytes64(word_add (a_ch
                 t) (word s2n_cert_chain__head))) s = a_hd t /\ (~(a_hd t =
                 word 0) ==> read (memory :> bytes32 (a_hd t)) s = a_hpt t /\
                 read (memory :> bytes32(word_add (a_hd t) (word
                 s2n_cert__info__public_key_nid))) s = a_hnid t))) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa))) s = word(pc +
                 data_s2n_rsa) /\
               read (memory :> bytes64(word(pc + got_s2n_null_sig_scheme))) s =
                 word(pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_md5_sha1)))
                 s = word(pc + data_s2n_rsa_pkcs1_md5_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_ecdsa_sha1))) s =
                 word(pc + data_s2n_ecdsa_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_sha1))) s =
                 word(pc + data_s2n_rsa_pkcs1_sha1) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8 (word(pc +
                 data_s_s2n_stack_traces_enabled))) s = word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read SP s = word_add stackpointer
            (word 64) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\
            read X20 s = x20_init /\ read X29 s = x29_init /\
               (if ~(psk = word 0) then read X0 s = word 0
                else (if ~(s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype
                       config override cpolicy a_prefs a_count a_iana a_ok
                       a_ss = NONE)
                then read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word(s2n_prch_code_gcc13_O2
                           (s2n_prch_sa_err_gcc13_O2 pc a_v mode
                             a_ptype config override cpolicy a_prefs a_count
                             a_iana a_ok a_ss))
                else s2n_prch_sa_stored_gcc13_O2 pc a_v a_auth
                      mode a_ptype a_count a_sch a_iana a_ok a_ss
                      (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                       s) /\
                     s2n_prch_sc_post_gcc13_O2 pc conn
                      (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                       s)
                      (read (memory :> bytes32(word_add
                        (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                         s) (word s2n_signature_scheme__sig_alg))) s)
                      fex fwc fem fwm dc tlsb s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
                      memory :> bytes(word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme),24);
                      memory :> bytes(tlsb,libs2n_tls_size)])` in
 fun () -> t;;

(* proof of the tail B: from 0x51794, the test of the chosen PSK             *)
let S2N_PRCH_B_A1_THM = REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]
  S2N_PRCH_TAIL_A1;;

let S2N_PRCH_B_ILIST = S2N_PRCH_ILIST S2N_PRCH_TAIL_A1;;

let S2N_PRCH_B_APPLY_A1 =
  S2N_CONTRACT_SIM_TAC (S2N_PRCH_EXEC_FN()) S2N_PRCH_B_A1_THM S2N_PRCH_B_ILIST
    4;;

let S2N_PRCH_B_PRE =
  S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_UNGUARD THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PRCH_SPLIT_CONJS;;

let S2N_PRCH_TAIL_B = prove(S2N_PRCH_TAIL_B_STMT_FN(),
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN
  ASM_CASES_TAC `psk:int64 = word 0` THEN S2N_PRCH_VALS THENL
   [S2N_PRCH_B_PRE THEN ARM_STEPS_TAC (S2N_PRCH_EXEC_FN()) (1--3) THEN
    S2N_PRCH_B_APPLY_A1 THEN S2N_FINAL_TAC;
    S2N_PRCH_B_PRE THEN ARM_STEPS_TAC (S2N_PRCH_EXEC_FN()) (1--6) THEN
    S2N_FINAL_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Tools to take the statement of a callee apart.                            *)
(* ------------------------------------------------------------------------- *)

(* Helpers to take a callee statement apart                                  *)
let s2n_prch_stmt_parts stmt =
  let vars,body = strip_forall stmt in
  let pure,ens = dest_imp body in
  let _,[arm;pre;post;frame] = strip_comb ens in
  (vars,pure,pre,post,frame);;

let s2n_prch_pre_conjuncts pre =
  (* pre = \s. c1 /\ c2 ... *)
  let s,b = dest_abs pre in
  (s,conjuncts b);;

let s2n_prch_show_stmt stmt =
  let vars,pure,pre,post,frame = s2n_prch_stmt_parts stmt in
  let s,pcs = s2n_prch_pre_conjuncts pre in
  Printf.printf "vars=%d pure_conjs=%d pre_conjs=%d\n%!"
    (length vars) (length(conjuncts pure)) (length pcs);;

(* ------------------------------------------------------------------------- *)
(* Tail C, from 0x5177c: the HelloRetryRequest test and the comparison of    *)
(* the cipher suite with the one that was kept (up to 0x51794).              *)
(* ------------------------------------------------------------------------- *)

(* definitions used by the segment and the tail C                            *)
let S2N_PRCH_C_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_C_CTE_THM =
  let th = SPECL [`word_add stackpointer (word 40):int64`;
                  `word_add a_cs (word 24):int64`; `word 2:int32`;
                  `la:byte list`; `lb:byte list`]
             S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`pc:num`; `returnaddress:int64`]
   (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) (SPEC_ALL th));;

let S2N_PRCH_C_NZ =
  SUBGOAL_THEN `~(word_add stackpointer (word 40):int64 = word 0)` ASSUME_TAC
    THENL
   [MATCH_MP_TAC S2N_PRCH_NZ_ADD THEN
    MP_TAC(ASSUME `64 <= val(stackpointer:int64)`) THEN
    MP_TAC(ASSUME `val(stackpointer:int64) + 64 <= 2 EXP 64`) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (a_cs:int64) (word 24) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PRCH_NZ_ADD THEN
    MP_TAC(ASSUME `~(val(a_cs:int64) = 0)`) THEN
    MP_TAC(ASSUME `val(a_cs:int64) + 104 <= 2 EXP 64`) THEN ARITH_TAC;
    ALL_TAC];;

let S2N_PRCH_C_G = `0 < val(mn:int32) /\ val mn < 2 EXP 31`;;

let S2N_PRCH_C_CONTRACTS =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun u -> u = `tls_get_addr_contract`)) (concl th) &&
       not(is_forall(concl th)) && not(is_imp(concl th))
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

let S2N_PRCH_C_HRRC = `33 < val(s2n_connection_protocol_version_gcc13_O2
  (a_v:byte) (mode:int32) (cv1:byte) (sv1:byte)) /\ bit 4 (htype2:int32)`;;

let S2N_PRCH_TAIL_C_STMT0_FN =
 let t =
 `!(conn:(64)word) (sec:(64)word) (a_cs:(64)word) (mode:(32)word) (a_v:(8)word)
   (a_kex:(64)word) (a_auth:(32)word) (a_eph:(8)word) (a_cur:(64)word)
   (a_ptype:(32)word) (config:(64)word) (override:(64)word) (cpolicy:(64)word)
   (a_prefs:(64)word) (a_count:num) (a_sarr:(64)word) (a_sch:num->(64)word)
   (a_iana:num->(16)word) (a_hash:num->(32)word) (a_alg:num->(32)word)
   (a_minv:num->(8)word) (a_maxv:num->(8)word) (a_lnid:num->(16)word)
   (a_curve:num->(64)word) (a_cnid:num->(32)word) (a_cflags:(8)word)
   (fflags:(8)word) (fex:(8)word) (fwc:(8)word) (fem:num->(64)word) (fwm:num->
   (64)word) (dc:num->(64)word) (a_pk:num->(64)word) (a_ch:num->(64)word)
   (a_hd:num->(64)word) (a_hpt:num->(32)word) (a_hnid:num->(32)word)
   (a_ss:((16)word)list) (a_ok:num->bool) (pc:num) (returnaddress:(64)word)
   (stackpointer:(64)word) (tga:(64)word) (tlsb:(64)word) (ea:(64)word)
   (el:num) (ev:num) (x29_init:(64)word) (x19_init:(64)word)
   (x20_init:(64)word) (psk:(64)word) (cv1:(8)word) (sv1:(8)word)
   (htype2:(32)word) (mn:(32)word) (la:((8)word)list) (lb:((8)word)list).
     aligned 4096 (word pc:int64) /\
     pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     (!i. a_ok i <=> s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 a_cflags \/ ~(config
       = word 0) /\ bit 1 fflags) mode a_auth a_kex a_eph (\t.
       s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)) a_pk a_ch
       a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i)
       (a_lnid i) (a_cnid i)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208)) [word
       pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word(pc
       + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       [word pc,libs2n_size; word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(sec = word 0) ==> ALL (nonoverlapping
       (sec,8)) [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
       (~(a_cs = word 0) ==> ALL (nonoverlapping (a_cs,s2n_cipher_suite_size))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ (~(a_kex
       = word 0) ==> ALL (nonoverlapping (a_kex,1)) [word_sub stackpointer
       (word 208),208; tlsb,libs2n_tls_size]))) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,s2n_config_size)) [word_sub stackpointer (word
       208),208; tlsb,libs2n_tls_size] /\ (~(override = word 0 /\ cpolicy =
       word 0) ==> ALL (nonoverlapping ((if override = word 0 then cpolicy else
       override), s2n_security_policy_size)) [word_sub stackpointer (word
       208),208; tlsb,libs2n_tls_size] /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ ALL (nonoverlapping (a_sarr,8 * a_count))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ (!i. i <
       a_count /\ ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56))
       [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) [word_sub
       stackpointer (word 208),208; tlsb,libs2n_tls_size]))))) /\
     (!t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc
       t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2 fex
       fwc (fem t) (fwm t) (dc t), 16)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping
       (word_add (a_ch t) (word 8),8)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size] /\ (~(a_hd t = word 0) ==> ALL (nonoverlapping
       (a_hd t,68)) [word_sub stackpointer (word 208),208;
       tlsb,libs2n_tls_size]))) /\
     64 <= val stackpointer /\ val stackpointer + 64 <= 2 EXP 64 /\ 208 <= val
       stackpointer /\
     ~(conn = word 0) /\ ~(sec = word 0) /\ ~(a_cs = word 0) /\ ~(config = word
       0) /\ ~(mode = word 1) /\ ~(a_kex = word(pc + data_s2n_rsa)) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       208),208; conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word(pc +
       libs2n_data),libs2n_data_size; ea,el; config,s2n_config_size] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 64),128) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),128)) [word
       pc,libs2n_size; word(pc + got_tls_get_addr),8; word(pc +
       got_s2n_null_sig_scheme),8; word(pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word(pc +
       got_tls_get_addr),8; word(pc + got_s2n_null_sig_scheme),8; word(pc +
       data_s_s2n_stack_traces_enabled),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,libs2n_size;
       word(pc + got_tls_get_addr),8; word(pc +
       data_s_s2n_stack_traces_enabled),1; word_sub stackpointer (word 64),128;
       tlsb,libs2n_tls_size; ea,el] /\
     (!x. ~(x = word 0) /\ (x = word(pc + data_s2n_ecdsa_sha1) \/ x = word(pc +
       data_s2n_rsa_pkcs1_md5_sha1) \/ ?i. i < a_count /\ x = a_sch i) ==>
       nonoverlapping (word_sub stackpointer (word 64),128) (word_add x (word
       s2n_signature_scheme__sig_alg),4) /\ ALL (nonoverlapping (word_add x
       (word s2n_signature_scheme__sig_alg),4)) [conn,s2n_connection_size;
       tlsb,libs2n_tls_size]) /\
     nonoverlapping (word_sub stackpointer (word 32),32) (word pc,libs2n_size)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,s2n_connection_size) (word_sub
       stackpointer (word 32),32)) /\
     nonoverlapping (word_add a_cs (word 24),2) (word_sub stackpointer (word
       208),208) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,libs2n_size; ea,el;
       word(pc + libs2n_data),libs2n_data_size] /\
     val a_cs + s2n_cipher_suite_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x5177c) /\
               read SP s = stackpointer /\
               read X19 s = conn /\
               read (memory :> bytes64 stackpointer) s = x29_init /\
               read (memory :> bytes64(word_add stackpointer (word 8))) s =
                 returnaddress /\
               read (memory :> bytes64(word_add stackpointer (word 16))) s =
                 x19_init /\
               read (memory :> bytes64(word_add stackpointer (word 24))) s =
                 x20_init /\
               read X20 s = word_add stackpointer (word 40) /\
               (~(conn = word 0) ==> read (memory :> bytes8(word_add conn (word
                 s2n_connection__actual_protocol_version))) s = a_v /\ read
                 (memory :> bytes32(word_add conn (word s2n_connection__mode)))
                 s = mode /\ read (memory :> bytes8(word_add conn (word
                 s2n_connection__client_protocol_version))) s = cv1 /\ read
                 (memory :> bytes8(word_add conn (word
                 s2n_connection__server_protocol_version))) s = sv1 /\ read
                 (memory :> bytes32(word_add conn (word
                 s2n_connection__handshake__handshake_type))) s = htype2) /\
               read (memory :> bytes32(word_add conn (word
                 s2n_connection__handshake__message_number))) s = mn /\
               read (memory :> bytelist(word_add stackpointer (word 40),2)) s =
                 la /\
               read (memory :> bytelist(word_add a_cs (word 24),2)) s = lb /\
               read (memory :> bytes64(word_add conn (word
                 s2n_connection__psk_params__chosen_psk))) s = psk /\
               (~(conn = word 0) ==> read (memory :> bytes64(word_add conn
                 (word s2n_connection__secure))) s = sec /\ read (memory :>
                 bytes32(word_add conn (word s2n_connection__mode))) s = mode
                 /\ read (memory :> bytes8(word_add conn (word
                 s2n_connection__actual_protocol_version))) s = a_v /\ read
                 (memory :> bytes64(word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme))) s
                 = a_cur /\ read (memory :> bytes32(word_add conn (word
                 s2n_connection__handshake_params__client_cert_pkey_type))) s =
                 a_ptype /\ read (memory :> bytes64(word_add conn (word
                 s2n_connection__config))) s = config /\ read (memory :>
                 bytes64(word_add conn (word
                 s2n_connection__security_policy_override))) s = override /\
                 read (memory :> bytes8 conn) s = a_cflags /\ read (memory :>
                 bytes8(word_add conn (word
                 s2n_connection__handshake_params__exact_sni_match_exists))) s
                 = fex /\ read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__wc_sni_match_exists))) s =
                 fwc /\ (!t. t < 4 ==> read (memory :> bytes64(word_add conn
                 (word (s2n_connection__handshake_params__exact_sni_matches + 8
                 * t)))) s = fem t /\ read (memory :> bytes64(word_add conn
                 (word (s2n_connection__handshake_params__wc_sni_matches + 8 *
                 t)))) s = fwm t) /\ s2n_sig_scheme_list_gcc13_O2 (word_add
                 conn (word
                 s2n_connection__handshake_params__peer_sig_scheme_list)) a_ss
                 s /\ (~(sec = word 0) ==> read (memory :> bytes64 sec) s =
                 a_cs /\ (~(a_cs = word 0) ==> read (memory :> bytes64(word_add
                 a_cs (word s2n_cipher_suite__key_exchange_alg))) s = a_kex /\
                 read (memory :> bytes32(word_add a_cs (word
                 s2n_cipher_suite__auth_method))) s = a_auth /\ (~(a_kex = word
                 0) ==> read (memory :> bytes8 a_kex) s = a_eph))) /\ (~(config
                 = word 0) ==> read (memory :> bytes64(word_add config (word
                 s2n_config__security_policy))) s = cpolicy /\ read (memory :>
                 bytes8 config) s = fflags /\ (!t. t < 4 ==> read (memory :>
                 bytes64(word_add config
                 (word(s2n_config__default_certs_by_type + 8 * t)))) s = dc t)
                 /\ (~(override = word 0 /\ cpolicy = word 0) ==> read (memory
                 :> bytes64(word_add (if override = word 0 then cpolicy else
                 override) (word s2n_security_policy__signature_preferences)))
                 s = a_prefs /\ (~(a_prefs = word 0) ==> read (memory :> bytes8
                 a_prefs) s = word a_count /\ read (memory :> bytes64(word_add
                 a_prefs (word s2n_signature_preferences__signature_schemes)))
                 s = a_sarr /\ (!i. i < a_count ==> read (memory :>
                 bytes64(word_add a_sarr (word(8 * i)))) s = a_sch i /\
                 (~(a_sch i = word 0) ==> read (memory :> bytes16 (a_sch i)) s
                 = a_iana i /\ read (memory :> bytes32 (word_add (a_sch i)
                 (word s2n_signature_scheme__hash_alg))) s = a_hash i /\ read
                 (memory :> bytes32 (word_add (a_sch i) (word
                 s2n_signature_scheme__sig_alg))) s = a_alg i /\ read (memory
                 :> bytes8 (word_add (a_sch i) (word
                 s2n_signature_scheme__minimum_protocol_version))) s = a_minv i
                 /\ read (memory :> bytes8 (word_add (a_sch i) (word
                 s2n_signature_scheme__maximum_protocol_version))) s = a_maxv i
                 /\ read (memory :> bytes16 (word_add (a_sch i) (word
                 s2n_signature_scheme__libcrypto_nid))) s = a_lnid i /\ read
                 (memory :> bytes64 (word_add (a_sch i) (word
                 s2n_signature_scheme__signature_curve))) s = a_curve i /\ read
                 (memory :> bytes32 (word_add (a_curve i) (word
                 s2n_ecc_named_curve__libcrypto_nid))) s = a_cnid i)))))) /\
               (!t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t)
                 (fwm t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)))
                 s = a_ch t /\ read (memory :> bytes64(word_add
                 (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t))
                 (word s2n_cert_chain_and_key__private_key))) s = a_pk t /\
                 (~(a_ch t = word 0) ==> read (memory :> bytes64(word_add (a_ch
                 t) (word s2n_cert_chain__head))) s = a_hd t /\ (~(a_hd t =
                 word 0) ==> read (memory :> bytes32 (a_hd t)) s = a_hpt t /\
                 read (memory :> bytes32(word_add (a_hd t) (word
                 s2n_cert__info__public_key_nid))) s = a_hnid t))) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa))) s = word(pc +
                 data_s2n_rsa) /\
               read (memory :> bytes64(word(pc + got_s2n_null_sig_scheme))) s =
                 word(pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_md5_sha1)))
                 s = word(pc + data_s2n_rsa_pkcs1_md5_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_ecdsa_sha1))) s =
                 word(pc + data_s2n_ecdsa_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_sha1))) s =
                 word(pc + data_s2n_rsa_pkcs1_sha1) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8 (word(pc +
                 data_s_s2n_stack_traces_enabled))) s = word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read SP s = word_add stackpointer
            (word 64) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\
            read X20 s = x20_init /\ read X29 s = x29_init /\
               (if (33 < val(s2n_connection_protocol_version_gcc13_O2 a_v mode
                 cv1 sv1) /\ bit 4 htype2) /\
                    (0 < val mn /\ val mn < 2 EXP 31) /\ ~(la = lb)
                then read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb (word
                       tls_s2n_errno))) s =
                     word S2N_ERR_BAD_MESSAGE
                else (if ~(psk = word 0) then read X0 s = word 0
                else (if ~(s2n_prch_sa_err_gcc13_O2 pc a_v mode a_ptype
                       config override cpolicy a_prefs a_count a_iana a_ok
                       a_ss = NONE)
                then read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word(s2n_prch_code_gcc13_O2
                           (s2n_prch_sa_err_gcc13_O2 pc a_v mode
                             a_ptype config override cpolicy a_prefs a_count
                             a_iana a_ok a_ss))
                else s2n_prch_sa_stored_gcc13_O2 pc a_v a_auth
                      mode a_ptype a_count a_sch a_iana a_ok a_ss
                      (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                       s) /\
                     s2n_prch_sc_post_gcc13_O2 pc conn
                      (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                       s)
                      (read (memory :> bytes32(word_add
                        (read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                         s) (word s2n_signature_scheme__sig_alg))) s)
                      fex fwc fem fwm dc tlsb s))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
                      memory :> bytes(word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme),24);
                      memory :> bytes(tlsb,libs2n_tls_size)])` in
 fun () -> t;;

(* ------------------------------------------------------------------------- *)
(* Tools to keep the memory facts of a tail across a segment (frame          *)
(* invariants).                                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_prch_ens_parts w = match strip_comb w with (_,[_;p;q;c]) -> (p,q,c) | _
  -> failwith "ens_parts";;

let s2n_prch_stmt3_parts t =
  let vars,body = strip_forall t in
  let pure,ens = dest_imp body in
  vars,pure,ens;;

let (s2n_prch_vc,s2n_prch_pure_c,s2n_prch_ens_c) = s2n_prch_stmt3_parts
  (S2N_PRCH_TAIL_C_STMT0_FN());;

let (s2n_prch_vb,s2n_prch_pure_b,s2n_prch_ens_b) = s2n_prch_stmt3_parts
  (S2N_PRCH_TAIL_B_STMT_FN());;

let (s2n_prch_pB,s2n_prch_qB,s2n_prch_cB) = s2n_prch_ens_parts s2n_prch_ens_b;;

let (s2n_prch_sB,s2n_prch_pBbody) = dest_abs s2n_prch_pB;;

let s2n_prch_pB_unf =
  rhs(concl((REWRITE_CONV[s2n_sig_scheme_list_gcc13_O2] THENC
             DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) s2n_prch_pBbody));;

let s2n_prch_is_regload c =
  (match c with
     Comb(Comb(Const("aligned_bytes_loaded",_),_),_) -> true
   | _ -> false) ||
  (is_eq c &&
   (match lhs c with
      Comb(Comb(Const("read",_),Const(("PC"|"SP"|"X19"|"X20"|"X30"),_)),_) ->
        true
    | _ -> false));;

let s2n_prch_jconjs = filter (fun c -> not(s2n_prch_is_regload c)) (conjuncts
  s2n_prch_pB_unf);;

let s2n_prch_regconjs = filter s2n_prch_is_regload (conjuncts
  s2n_prch_pB_unf);;

let S2N_PRCH_J_C_conjs = filter (fun c -> not(s2n_prch_is_regload c) &&
  (match c with Comb(Comb(Comb(Const("aligned_bytes_loaded",_),_),_),_) ->
    false | _ -> true)) (conjuncts s2n_prch_pBbody);;

let S2N_PRCH_J_C_body = list_mk_conj S2N_PRCH_J_C_conjs;;

let S2N_PRCH_C_S = `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
                      memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* the keep recipe: from the frame hypothesis to the equality of reads       *)
let S2N_PRCH_KEEP_FRAME_TAC : tactic =
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,A)component) R1 R2.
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
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac;;

(* generic keep lemmas for a frame: a read at a address that does not        *)
(* overlap the memory regions of the frame is kept                           *)
let s2n_prch_frame_regions (c:term) =
  let pat = `memory :> bytes(w:int64,n:num)` in
  let ts = find_terms (fun t -> can (term_match [] pat) t) c in
  map (fun t -> dest_pair(rand(rand t))) ts;;

let s2n_prch_mk_nonov a n (w,m) =
  mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,
            mk_pair(a,n)), mk_pair(w,m));;

let S2N_PRCH_KEEP_TEMPLATES =
 [ "bytes64", (`8`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`);
   "bytes32", (`4`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`);
   "bytes16", (`2`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`);
   "bytes8", (`1`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`);
   "bytes", (`n:num`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`);
   "bytelist", (`n:num`, `!s s':armstate. FR s s'
      ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n))
        s`) ];;

let s2n_prch_mk_keep_lemma frame kind =
  let (n,body) = assoc kind S2N_PRCH_KEEP_TEMPLATES in
  let regs = s2n_prch_frame_regions frame in
  let a = `a:int64` in
  let nov = list_mk_conj (map (s2n_prch_mk_nonov a n) regs) in
  let body' = subst [frame,`FR:armstate->armstate->bool`] body in
  let stmt = mk_forall(a,mk_imp(nov,body')) in
  let stmt = if kind = "bytes" || kind = "bytelist" then mk_forall(n,stmt) else
    stmt in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_PRCH_KEEP_FRAME_TAC);;

let s2n_prch_mk_keep_lemmas frame =
  map (fun (k,_) -> k, s2n_prch_mk_keep_lemma frame k)
    S2N_PRCH_KEEP_TEMPLATES;;

(* instantiate the quantified drivers (over numbers) at the fresh numeric    *)
(* variables of the goal, when their guards hold                             *)
let S2N_PRCH_INST_FRESH vars0 =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let fvs = itlist (fun (_,th) -> union (frees (concl th))) asl (frees w) in
    let fresh = filter (fun v -> type_of v = `:num` && not (mem v vars0)) fvs
      in
    let qs = filter (fun (_,th) ->
      let c = concl th in
      is_forall c && type_of(fst(dest_forall c)) = `:num` &&
      not(is_iff(snd(dest_forall c)))) asl in
    MAP_EVERY (fun (_,th) ->
      MAP_EVERY (fun v ->
        let th' = SPEC v th in
        let c = concl th' in
        if is_imp c &&
           forall (fun x -> mem x facts) (conjuncts (lhand c))
        then STRIP_ASSUME_TAC
               (MP th' (end_itlist CONJ (map (fun x -> snd(find (fun (_,t) ->
                 concl t = x) asl)) (conjuncts (lhand c)))))
        else if is_imp c then ALL_TAC
        else STRIP_ASSUME_TAC th') fresh) qs);;

(* from contained x z and nonoverlapping y z derive nonoverlapping x y       *)
let S2N_PRCH_CONTAINED_DRIVERS =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let is_c th = match concl th with
        Comb(Comb(Const("contained",_),_),_) -> true | _ -> false in
    let is_n th = match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ -> false in
    let conts = filter is_c ths and novs = filter is_n ths in
    let facts = map concl ths in
    let news = ref [] in
    List.iter (fun c ->
      let (_,z) = dest_comb (concl c) in
      List.iter (fun nv ->
        let (na,nb) = (rand(rator(concl nv)), rand(concl nv)) in
        let nv' = if nb = z then Some nv
                  else if na = z then
                    Some(CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) nv)
                  else None in
        match nv' with
          None -> ()
        | Some th ->
            (try
               let r = MATCH_MP CONTAINED_NONOVERLAPPING (CONJ c th) in
               if not(mem (concl r) facts) && not(mem (concl r) (map concl
                 !news))
               then news := r :: !news
             with Failure _ -> ())) novs) conts;
    MAP_EVERY ASSUME_TAC !news);;

(* abbreviate the applications of function variables (a_sch i) in the        *)
(* address of the read of the goal, so that NONOVERLAPPING_TAC sees variable *)
(* bases                                                                     *)
let S2N_PRCH_ABBREV_APPS =
  W(fun (asl,w) ->
    let l = lhand w in
    let c = rand(rator l) in
    let e = match rand c with
        Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
          -> a
      | Comb(Const("bytes",_), p) -> fst(dest_pair p)
      | Comb(Const("bytelist",_), p) -> fst(dest_pair p)
      | _ -> failwith "S2N_PCH_ABBREV_APPS" in
    let is_app u =
      type_of u = `:int64` && is_comb u &&
      (let h = fst(strip_comb u) in
       is_var h || (is_const h &&
         mem (fst(dest_const h)) ["s2n_compatible_cert_gcc13_O2";
                                  "s2n_sca_eff_gcc13_O2";
                                  "s2n_sca_kex_gcc13_O2";
                                  "s2n_sca_ra_gcc13_O2";
                                    "s2n_elp_pdata_gcc13_O2"])) in
    let apps = find_terms is_app e in
    let maximal = filter (fun u -> not(exists (fun v -> v <> u &&
      can (find_term (fun x -> x = u)) v) apps)) apps in
    MAP_EVERY (fun (k,u) ->
      ABBREV_TAC (mk_eq(mk_var("addr"^string_of_int k,`:int64`),u)))
      (zip (1--length maximal) maximal));;

(* an atom read c s' = v of a conjunct of J: the read at s' is the read at s *)
let S2N_PRCH_ATOM_TAC keeps vars0 frame =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_PRCH_UNGUARD THEN S2N_PRCH_INST_FRESH vars0 THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  S2N_PRCH_ABBREV_APPS THEN S2N_PRCH_CONTAINED_DRIVERS THEN
  W(fun (asl,w) ->
    let l = lhand w in
    let s' = rand l in
    let c = rand(rator l) in
    let bc = rand c in
    let (kind, e, nopt) =
      match bc with
        Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
          -> (k, a, None)
      | Comb(Const("bytes",_), p) -> let (a,n) = dest_pair p in ("bytes", a,
        Some n)
      | Comb(Const("bytelist",_), p) -> let (a,n) = dest_pair p in ("bytelist",
        a, Some n)
      | _ -> failwith "S2N_PCH_ATOM_TAC: kind" in
    let lem = assoc kind keeps in
    let th0 = match nopt with None -> SPEC e lem | Some n -> SPEC e (SPEC n
      lem) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(f,_),t) -> f = frame && t = s' | _ -> false) (map snd asl) in
    let s = rand(rator(concl fh)) in
    MP_TAC th0 THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MP (SPECL [s;s'] th) fh)) THEN
    S2N_PRCH_UNGUARD THEN S2N_PRCH_INST_FRESH vars0 THEN S2N_PRCH_UNGUARD THEN
    ASM_REWRITE_TAC[]))];;

(* ------------------------------------------------------------------------- *)
(* The segment S_C of the tail C, and the tail C.                            *)
(* ------------------------------------------------------------------------- *)

(* the segment S_C of the tail C: from 0x5177c to the merge label 0x51794    *)
(* (the test of the chosen PSK) or to the return with the error BAD_MESSAGE  *)
let S2N_PRCH_SEG_C_COND =
 `(33 < val(s2n_connection_protocol_version_gcc13_O2 (a_v:byte) (mode:int32)
                (cv1:byte) (sv1:byte)) /\ bit 4 (htype2:int32)) /\
  (0 < val(mn:int32) /\ val mn < 2 EXP 31) /\ ~((la:byte list) = lb)`;;

let S2N_PRCH_SEG_C_PRE =
 `(\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
       read PC s = word(pc + 0x5177c) /\
       read SP s = stackpointer /\
       read X19 s = conn /\
       read (memory :> bytes64 stackpointer) s = x29_init /\
       read (memory :> bytes64(word_add stackpointer (word 8))) s =
       returnaddress /\
       read (memory :> bytes64(word_add stackpointer (word 16))) s =
       x19_init /\
       read (memory :> bytes64(word_add stackpointer (word 24))) s =
       x20_init /\
       read X20 s = word_add stackpointer (word 40) /\
       read (memory :> bytes8(word_add conn
         (word s2n_connection__actual_protocol_version))) s = a_v /\
       read (memory :> bytes32(word_add conn (word s2n_connection__mode))) s =
       mode /\
       read (memory :> bytes8(word_add conn
         (word s2n_connection__client_protocol_version))) s = cv1 /\
       read (memory :> bytes8(word_add conn
         (word s2n_connection__server_protocol_version))) s = sv1 /\
       read (memory :> bytes32(word_add conn
         (word s2n_connection__handshake__handshake_type))) s = htype2 /\
       read (memory :> bytes32(word_add conn
         (word s2n_connection__handshake__message_number))) s = mn /\
       read (memory :> bytelist(word_add stackpointer (word 40),2)) s = la /\
       read (memory :> bytelist(word_add a_cs (word 24),2)) s = lb /\
       read (memory :> bytes64(word_add conn (word s2n_connection__secure)))
            s = sec /\
       read (memory :> bytes64 sec) s = a_cs /\
       read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
       read (memory :> bytes8 (word(pc + data_s_s2n_stack_traces_enabled)))
            s = word 0 /\
       read (memory :> bytes(ea,el)) s = ev)`;;

let S2N_PRCH_SEG_C_POST =
 `(\s. (~((33 < val(s2n_connection_protocol_version_gcc13_O2 (a_v:byte)
                    (mode:int32) (cv1:byte) (sv1:byte)) /\ bit 4
                      (htype2:int32)) /\
         (0 < val(mn:int32) /\ val mn < 2 EXP 31) /\ ~((la:byte list) = lb)) /\
        read PC s = word(pc + 0x51794) /\
        read SP s = stackpointer /\
        read X19 s = conn) \/
       (((33 < val(s2n_connection_protocol_version_gcc13_O2 a_v mode cv1 sv1)
         /\
         bit 4 htype2) /\ (0 < val mn /\ val mn < 2 EXP 31) /\ ~(la = lb)) /\
        read PC s = returnaddress /\
        read SP s = word_add stackpointer (word 64) /\
        read X30 s = returnaddress /\
        read X19 s = x19_init /\ read X20 s = x20_init /\
        read X29 s = x29_init /\
        read X0 s = word 0xffffffff /\
        read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
        word S2N_ERR_BAD_MESSAGE))`;;

let S2N_PRCH_SEG_C_FRAME =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_SEG_C_STMT_FN =
 let t =
  let vars,pure,_,_,_ = s2n_prch_stmt_parts (S2N_PRCH_TAIL_C_STMT0_FN()) in
  let arm = `arm` in
  let ens = list_mk_comb(`ensures:(armstate->armstate->bool)->(armstate->
    bool)->(armstate->bool)->(armstate->armstate->bool)->bool`,
              [arm; S2N_PRCH_SEG_C_PRE; S2N_PRCH_SEG_C_POST;
                S2N_PRCH_SEG_C_FRAME]) in
  list_mk_forall(vars, mk_imp(pure, ens)) in
 fun () -> t;;

(* proof of the segment S_C: from 0x5177c to 0x51794 or the error return     *)
let S2N_PRCH_SC_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_SC_END = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PRCH_SC_CTE_THM = S2N_PRCH_C_CTE_THM;;

let S2N_PRCH_SC_SUBS =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_PRCH_SC_EX [`pc:num`; `read X30
     s`] k);
   layout "s2n_is_hello_retry_handshake",
   (fun k -> S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_SC_EX,
       S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
      [`conn:int64`; `a_v:byte`; `mode:int32`; `cv1:byte`; `sv1:byte`;
       `htype2:int32`; `pc:num`; `read X30 s`; `read SP s`] k);
   layout "s2n_constant_time_equals",
   (fun k ->
     let sv = mk_var("s" ^ string_of_int(k - 1),`:armstate`) in
     SUBGOAL_THEN (mk_eq(mk_comb(`read W2`,sv),`word 2:int32`)) ASSUME_TAC
       THENL
      [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                   READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[] THEN
       CONV_TAC WORD_REDUCE_CONV;
       ALL_TAC] THEN
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_SC_EX, S2N_PRCH_SC_CTE_THM)
      [`pc:num`; `read X30 s`] k);
   0x51794, (fun k -> S2N_PRCH_SC_END)];;

let S2N_PRCH_SC_RUN = S2N_RUN_TAC (S2N_PRCH_SC_EX, S2N_PRCH_SC_SUBS);;

let S2N_PRCH_SC_CALL_HRR =
  S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_SC_EX,
       S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
      [`conn:int64`; `a_v:byte`; `mode:int32`; `cv1:byte`; `sv1:byte`;
       `htype2:int32`; `pc:num`; `read X30 s`; `read SP s`] 3;;

let S2N_PRCH_BIT0_ZX1 =
  WORD_REDUCE_CONV `bit 0 (word_zx (word 1:int64):int32)`;;

let S2N_PRCH_SC_G = `0 < val(mn:int32) /\ val mn < 2 EXP 31`;;

let S2N_PRCH_SC_SECOND =
  S2N_PRCH_SC_RUN THEN
  ASM_CASES_TAC S2N_PRCH_SC_G THENL
   [S2N_PC_TAC [S2N_PRCH_BGT32] THEN S2N_PRCH_SC_RUN THEN
    ASM_CASES_TAC `(la:byte list) = lb` THENL
     [S2N_PC_TAC [S2N_PRCH_BIT0_ZX1] THEN S2N_PRCH_SC_RUN;
      S2N_PC_TAC [WORD_ZX_0; BIT_WORD_0] THEN S2N_PRCH_SC_RUN THEN
        S2N_PRCH_SC_END];
    S2N_PC_TAC [S2N_PRCH_BGT32] THEN S2N_PRCH_SC_RUN];;

let S2N_PRCH_SC_START =
  S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_VALS;;

let S2N_PRCH_SEG_C = prove(S2N_PRCH_SEG_C_STMT_FN(),
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_C_CONTRACTS THEN
  ASM_CASES_TAC S2N_PRCH_C_HRRC THENL
   [S2N_PRCH_SC_START THEN S2N_PRCH_C_NZ THEN ARM_STEPS_TAC S2N_PRCH_SC_EX [1;
     2] THEN S2N_PRCH_SC_CALL_HRR THEN
    S2N_PRCH_SC_SECOND;
    S2N_PRCH_SC_START THEN ARM_STEPS_TAC S2N_PRCH_SC_EX [1;2] THEN
      S2N_PRCH_SC_CALL_HRR THEN S2N_PRCH_SC_RUN]);;

(* S_C': the segment with the memory facts J_C of the tail B kept            *)
let S2N_PRCH_SEG_C_KEEPS = s2n_prch_mk_keep_lemmas S2N_PRCH_C_S;;

let S2N_PRCH_SEGC_ARM = `arm:armstate->armstate->bool`;;

let S2N_PRCH_SEGC_J = mk_abs(`s:armstate`, vsubst [`s:armstate`,s2n_prch_sB]
  S2N_PRCH_J_C_body);;

let S2N_PRCH_SEGC_PRE' =
  let s = `s:armstate` in
  let (sP,pbody) = dest_abs S2N_PRCH_SEG_C_PRE in
  mk_abs(s, mk_conj(vsubst [s,sP] pbody, vsubst [s,s2n_prch_sB]
    S2N_PRCH_J_C_body));;

let S2N_PRCH_SEGC_POST' =
  let s = `s:armstate` in
  let (sQ,qbody) = dest_abs S2N_PRCH_SEG_C_POST in
  mk_abs(s, mk_conj(vsubst [s,sQ] qbody, vsubst [s,s2n_prch_sB]
    S2N_PRCH_J_C_body));;

let S2N_PRCH_SEG_C'_STMT_FN =
  let t =
    let ens = list_mk_comb(`ensures:(armstate->armstate->bool)->(armstate->
      bool)->(armstate->bool)->(armstate->armstate->bool)->bool`,
               [S2N_PRCH_SEGC_ARM; S2N_PRCH_SEGC_PRE'; S2N_PRCH_SEGC_POST';
                 S2N_PRCH_C_S]) in
    list_mk_forall(s2n_prch_vc, mk_imp(s2n_prch_pure_c, ens)) in
  fun () -> t;;

let S2N_PRCH_SEGC_KEPT_TAC =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]) THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC THEN
  S2N_PRCH_ATOM_TAC S2N_PRCH_SEG_C_KEEPS s2n_prch_vc S2N_PRCH_C_S;;

let S2N_PRCH_SEG_C' = prove(S2N_PRCH_SEG_C'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [S2N_PRCH_SEGC_ARM; S2N_PRCH_SEG_C_PRE;
    S2N_PRCH_SEG_C_POST;
                                   S2N_PRCH_C_S; S2N_PRCH_SEGC_J]
                                     ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_SEGC_KEPT_TAC;
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (SPECL s2n_prch_vc S2N_PRCH_SEG_C)
      th))]);;

(* the tail C from its segment S_C' and the tail B                           *)
let S2N_PRCH_TAIL_C_STMT_FN =
  let t =
    let (_,qC,cC) = s2n_prch_ens_parts s2n_prch_ens_c in
    let s = `s:armstate` in
    let (sP,pbody) = dest_abs S2N_PRCH_SEG_C_PRE in
    let pre = mk_abs(s, mk_conj(vsubst [s,sP] pbody, vsubst [s,s2n_prch_sB]
      S2N_PRCH_J_C_body)) in
    let ens = list_mk_comb(`ensures:(armstate->armstate->bool)->(armstate->
      bool)->(armstate->bool)->(armstate->armstate->bool)->bool`,
               [S2N_PRCH_SEGC_ARM; pre; qC; cC]) in
    list_mk_forall(s2n_prch_vc, mk_imp(s2n_prch_pure_c, ens)) in
  fun () -> t;;

(* the tail C: the segment S_C' then the tail B                              *)
let S2N_PRCH_TC_B_BIGSTEP =
  S2N_CONTRACT_SIM_TAC S2N_PRCH_C_EX S2N_PRCH_TAIL_B (S2N_PRCH_ILIST
    S2N_PRCH_TAIL_B) 2;;

let S2N_PRCH_TC_END = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PRCH_TAIL_C = prove(S2N_PRCH_TAIL_C_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_C_EX S2N_PRCH_SEG_C' (S2N_PRCH_ILIST
    S2N_PRCH_SEG_C') 1 THENL
   [S2N_PRCH_UNGUARD THEN S2N_PRCH_TC_B_BIGSTEP THEN S2N_PRCH_TC_END;
    S2N_PRCH_TC_END]);;
(* ------------------------------------------------------------------------- *)
(* Tail D, from 0x5175c: the call of s2n_set_cipher_as_tls_server.           *)
(* ------------------------------------------------------------------------- *)

(* flatten a conjunction of pre facts: remove guards that are known, split   *)
(* conjunctions                                                              *)
let rec s2n_prch_flatten_pre known c =
  if is_conj c then
    let a,b = dest_conj c in s2n_prch_flatten_pre known a @
      s2n_prch_flatten_pre known b
  else if is_imp c then
    let p,q = dest_imp c in
    if forall (fun x -> mem x known) (conjuncts p) then s2n_prch_flatten_pre
      known q
    else [c]
  else [c];;

let s2n_prch_pr_atoms atoms =
  List.iteri (fun k c ->
    let s = String.concat " " (map String.trim (String.split_on_char '\n'
      (string_of_term c))) in
    Printf.printf "ATOM[%d] %s\n%!" k (if String.length s > 200 then String.sub
      s 0 200 else s)) atoms;;

(* generator of the statement of the segment S_D and the tail D              *)
let s2n_prch_td_dedup l =
  let rec go seen = function
      [] -> []
    | x::t -> if mem x seen then go seen t else x :: go (x::seen) t in
  go [] l;;

let s2n_prch_td_pr name atoms =
  List.iteri (fun k c ->
    let s = String.concat " " (map String.trim (String.split_on_char '\n'
      (string_of_term c))) in
    Printf.printf "%s[%d] %s\n%!" name k (if String.length s > 220 then
      String.sub s 0 220 else s)) atoms;;

(* variables of the tail C and of the callee                                 *)
let (s2n_prch_vC4,s2n_prch_pureC4,s2n_prch_ensC4) = s2n_prch_stmt3_parts
  (S2N_PRCH_TAIL_C_STMT_FN());;

let (s2n_prch_pC4,s2n_prch_qC4,s2n_prch_cC4) = s2n_prch_ens_parts
  s2n_prch_ensC4;;

let (s2n_prch_sC4,s2n_prch_pC4body) = dest_abs s2n_prch_pC4;;

let (s2n_prch_sQC,s2n_prch_qC4body) = dest_abs s2n_prch_qC4;;

let (s2n_prch_vS,s2n_prch_pureS,s2n_prch_preS,s2n_prch_postS,s2n_prch_frameS) =
  s2n_prch_stmt_parts
  S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* the renaming of the callee variables to those of the tail                 *)
let s2n_prch_td_ren_pairs =
  [`a_v:byte`,`av:byte`; `cv1:byte`,`cv:byte`; `sv1:byte`,`sv:byte`;
   `fex:byte`,`ex:byte`; `fwc:byte`,`wcf:byte`;
   `fem:num->int64`,`em:num->int64`; `fwm:num->int64`,`wm:num->int64`];;

let s2n_prch_td_ren t = vsubst s2n_prch_td_ren_pairs t;;

let s2n_prch_ghosts_C = [`a_cs:int64`; `a_kex:int64`; `a_auth:int32`;
  `a_eph:byte`;
                `a_cflags:byte`; `a_ok:num->bool`; `lb:byte list`];;

let s2n_prch_vD_from_C = filter (fun v -> not(mem v s2n_prch_ghosts_C))
  s2n_prch_vC4;;

let s2n_prch_td_callee_new =
  filter (fun v -> not(mem v s2n_prch_vD_from_C) &&
                   not(mem v (map snd s2n_prch_td_ren_pairs)) &&
                   not(mem (fst(dest_var v), type_of v)
                       (map (fun w -> (fst(dest_var w), type_of w))
                         s2n_prch_vD_from_C)))
         s2n_prch_vS;;

(* callee precondition atoms, renamed, flattened under the pure facts        *)
let (_,s2n_prch_pcsS) = s2n_prch_pre_conjuncts s2n_prch_preS;;

let s2n_prch_knownD = [`~(conn:int64 = word 0)`; `~(sec:int64 = word 0)`];;

let s2n_prch_atomsS = map s2n_prch_td_ren (s2n_prch_flatten_pre s2n_prch_knownD
  (list_mk_conj s2n_prch_pcsS));;

(* the statement of the segment S_D                                          *)
let s2n_prch_td_vars = s2n_prch_vD_from_C @ s2n_prch_td_callee_new @
  [`fl8:byte`; `csz:int32`; `eph:num->byte`];;

let s2n_prch_td_s = `s:armstate`;;

let s2n_prch_ens_const = `ensures:(armstate->armstate->bool)->(armstate->
  bool)->(armstate->bool)->(armstate->armstate->bool)->bool`;;

let s2n_prch_td_res =
  `s2n_prch_res_gcc13_O2 pc wire cnt ncs a_v psk hm fex fwc fem fwm dc cs csv
     svv r b cr fs fc ciph boost v rafn cifn e`;;

let s2n_prch_td_ok = subst [s2n_prch_td_res,`RES:num#int64`] `(~(val (cv1:byte)
  < val (sv1:byte) /\ s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word
  0x5600)) /\ ~(s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word 0xff) /\ bit
  s2n_connection__handshake__renegotiation_bit (rf:byte)) /\ FST(RES:num#int64)
  = 0)`;;

let s2n_prch_td_err_cases =
  subst [s2n_prch_td_res,`RES:num#int64`]
  `(if val (cv1:byte) < val (sv1:byte) /\ s2n_sca_listed_gcc13_O2 e (val
    (cnt:int16)) (word 0x5600)
    then read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_FALLBACK_DETECTED
    else if s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word 0xff) /\
            bit s2n_connection__handshake__renegotiation_bit (rf:byte)
    then read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_BAD_MESSAGE
    else if FST(RES:num#int64) = 1
    then read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_NULL
    else if FST(RES) = 2 then T
    else read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_CIPHER_NOT_SUPPORTED)`;;

let s2n_prch_td_sd_ok_post =
  subst [s2n_prch_td_ok,`OK:bool`; s2n_prch_td_res,`RES:num#int64`]
  `(OK /\ read PC s = word(pc + 0x5177c) /\ read SP s = stackpointer /\
    read X19 s = conn /\ read X20 s = word_add stackpointer (word 40) /\
    read (memory :> bytes64 sec) s = SND(RES:num#int64) /\
    read (memory :> bytes32 conn) s =
    (if s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word 0xff)
     then word_or (flg:int32) (word 8) else flg))`;;

let s2n_prch_td_sd_err_post =
  subst [s2n_prch_td_ok,`OK:bool`; s2n_prch_td_err_cases,`ERRS:bool`]
  `(~OK /\ read PC s = returnaddress /\
    read SP s = word_add stackpointer (word 64) /\
    read X30 s = returnaddress /\ read X19 s = x19_init /\
    read X20 s = x20_init /\ read X29 s = x29_init /\
    read X0 s = word 0xffffffff /\ ERRS)`;;

let s2n_prch_td_qsd = mk_abs(s2n_prch_td_s, mk_disj(s2n_prch_td_sd_ok_post,
  s2n_prch_td_sd_err_post));;

let s2n_prch_td_psd_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x5175c) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read (memory :> bytes64 stackpointer) s = x29_init /\
  read (memory :> bytes64(word_add stackpointer (word 8))) s = returnaddress /\
  read (memory :> bytes64(word_add stackpointer (word 16))) s = x19_init /\
  read (memory :> bytes64(word_add stackpointer (word 24))) s = x20_init /\
  read X20 s = word_add stackpointer (word 40) /\
  read (memory :> bytes8 (word_add conn (word 3586))) s = fl8 /\
  read (memory :> bytes64 (word_add conn (word 3512))) s = wire /\
  read (memory :> bytes32 (word_add conn (word 3520))) s = csz`;;

(* the callee's precondition facts that the segment uses                     *)
let s2n_prch_td_callee_atoms = snd (List.fold_left (fun (k,acc) a -> (k+1, if k
  >= 7 then acc @ [a] else acc)) (0,[]) s2n_prch_atomsS);;

let s2n_prch_td_psd = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_td_psd_text @ s2n_prch_td_callee_atoms));;

let s2n_prch_td_c_sd =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 704),704);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* the segment S_D: statement                                                *)
(* the count of suites and the policy are expressions of the other variables *)
let s2n_prch_td_cnt_e = `word_subword (csz:int32) (1,16):int16`;;

let s2n_prch_td_pol_e = `(if (override:int64) = word 0 then (cpolicy:int64)
  else override)`;;

let s2n_prch_td_sub t = vsubst [s2n_prch_td_cnt_e,`cnt:int16`;
  s2n_prch_td_pol_e,`pol:int64`] t;;

let s2n_prch_td_pure_sd_extra =
  conjuncts
 `~(conn:int64 = word 0) /\ ~(sec:int64 = word 0) /\
  ~(bit 5 (fl8:byte)) /\
  704 <= val(stackpointer:int64) /\ val stackpointer + 64 <= 2 EXP 64 /\
  val conn + s2n_connection_size <= 2 EXP 64 /\
  ALL (nonoverlapping (stackpointer,64))
      [word_sub stackpointer (word 704),704; conn,s2n_connection_size;
       sec,8; tlsb,libs2n_tls_size]`;;

let s2n_prch_td_pure_sd =
  map s2n_prch_td_sub (filter (fun c -> not(is_eq c && is_var(lhs c) &&
    fst(dest_var(lhs c)) = "pol"))
                     (map s2n_prch_td_ren (conjuncts s2n_prch_pureS))) @
                       s2n_prch_td_pure_sd_extra;;

let s2n_prch_td_vars = filter (fun v -> not(mem (fst(dest_var v)) ["cnt";
  "pol"])) s2n_prch_td_vars;;

let s2n_prch_td_psd = mk_abs(s2n_prch_td_s, s2n_prch_td_sub (snd(dest_abs
  s2n_prch_td_psd)));;

let s2n_prch_td_qsd = mk_abs(s2n_prch_td_s, s2n_prch_td_sub (snd(dest_abs
  s2n_prch_td_qsd)));;

let S2N_PRCH_SEG_D_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_td_psd; s2n_prch_td_qsd; s2n_prch_td_c_sd]) in
    list_mk_forall(s2n_prch_td_vars, mk_imp(list_mk_conj s2n_prch_td_pure_sd,
      ens)) in
  fun () -> t;;

(* the pure facts, the pre J_D and the statement of the tail D               *)
let S2N_PRCH_R4 = `[word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; sec,8]:(int64#num)list`;;

let S2N_PRCH_R208 = `[word_sub stackpointer (word 208),208;
  tlsb,libs2n_tls_size]:(int64#num)list`;;

let s2n_prch_pureC_l = conjuncts s2n_prch_pureC4;;

let s2n_prch_tdD_p9' =
 `~(conn:int64 = word 0)
  ==> ALL (nonoverlapping (conn,s2n_connection_size))
        [word pc,libs2n_size; word_sub stackpointer (word 208),208;
         tlsb,libs2n_tls_size] /\
      (~(sec:int64 = word 0)
       ==> ALL (nonoverlapping (sec,8))
             [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size]) /\
      (~(config:int64 = word 0)
       ==> ALL (nonoverlapping (config,s2n_config_size))
             [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
           (~(override:int64 = word 0 /\ cpolicy:int64 = word 0)
            ==> ALL (nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size))
                 [word_sub stackpointer (word 208),208;
                  tlsb,libs2n_tls_size] /\
                (~(a_prefs:int64 = word 0)
                 ==> ALL (nonoverlapping (a_prefs,16))
                       [word_sub stackpointer (word 208),208;
                        tlsb,libs2n_tls_size] /\
                     ALL (nonoverlapping (a_sarr:int64,8 * a_count))
                       [word_sub stackpointer (word 208),208;
                        tlsb,libs2n_tls_size] /\
                     (!i. i < a_count /\ ~((a_sch:num->int64) i = word 0)
                          ==> ALL (nonoverlapping (a_sch i,56))
                                [word_sub stackpointer (word 208),208;
                                 tlsb,libs2n_tls_size] /\
                              ALL (nonoverlapping
                                   (word_add ((a_curve:num->int64) i)
                                             (word 4),4))
                                [word_sub stackpointer (word 208),208;
                                 tlsb,libs2n_tls_size]))))`;;

let s2n_prch_tdD_to_r4 t = let t' = subst [S2N_PRCH_R4,S2N_PRCH_R208] t in
  if t' = t then failwith "tdD_to_r4: no change" else t';;

let s2n_prch_tdD_pure_C =
  map (fun i -> el i s2n_prch_pureC_l)
    [0;1;2;3;4;5;7;8;10;11;12;13;14;15;17;18;20;21;22;23;24;25;26;27;28;29;30;
      32]
  @ [s2n_prch_tdD_p9'; el 10 s2n_prch_pureC_l];;

(* the configuration and the policy chain, and the certificates, apart from  *)
(* the whole frame of the segment D (not the connection and secure params)   *)
let s2n_prch_tdD_p9cfg =
 `~(config:int64 = word 0)
  ==> ALL (nonoverlapping (config,s2n_config_size))
        [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
      (~(override:int64 = word 0 /\ cpolicy:int64 = word 0)
       ==> ALL (nonoverlapping
                ((if override = word 0 then cpolicy else override),
                 s2n_security_policy_size))
            [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
           (~(a_prefs:int64 = word 0)
            ==> ALL (nonoverlapping (a_prefs,16))
                  [word_sub stackpointer (word 208),208;
                   tlsb,libs2n_tls_size] /\
                ALL (nonoverlapping (a_sarr:int64,8 * a_count))
                  [word_sub stackpointer (word 208),208;
                   tlsb,libs2n_tls_size] /\
                (!i. i < a_count /\ ~((a_sch:num->int64) i = word 0)
                     ==> ALL (nonoverlapping (a_sch i,56))
                           [word_sub stackpointer (word 208),208;
                            tlsb,libs2n_tls_size] /\
                         ALL (nonoverlapping
                              (word_add ((a_curve:num->int64) i) (word 4),4))
                           [word_sub stackpointer (word 208),208;
                            tlsb,libs2n_tls_size])))`;;

let s2n_prch_tdD_pure_r4 = map s2n_prch_tdD_to_r4 [s2n_prch_tdD_p9cfg; el 10
  s2n_prch_pureC_l];;

let s2n_prch_tdD_pure_new = conjuncts
 `ALL (nonoverlapping (sec:int64,8)) [config,s2n_config_size] /\
  (!i. i < val (ncs:int16)
       ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 (a_v:byte) (csv:num->
         num) (svv:num->num) i) =
             word(pc + data_s2n_rsa))) /\
  (!i. i < val ncs /\
       ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv svv i) = word 0)
       ==> contained (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 a_v csv svv
         i),1)
                     (word(pc + libs2n_data),libs2n_data_size))`;;

let s2n_prch_tdD_pure_all = s2n_prch_td_dedup (s2n_prch_td_pure_sd @ map
  s2n_prch_td_sub (s2n_prch_tdD_pure_C @ s2n_prch_tdD_pure_r4 @
  s2n_prch_tdD_pure_new));;

(* pure facts that only the tail needs                                       *)
let s2n_prch_tdD_pure_T_extra = conjuncts
 `!i. i < val (ncs:int16)
      ==> val (s2n_sca_eff_gcc13_O2 (a_v:byte) (cs:num->int64) (csv:num->num)
        i) + s2n_cipher_suite_size <= 2 EXP 64`;;

let s2n_prch_tdD_pure_T = s2n_prch_td_dedup (s2n_prch_tdD_pure_all @
  s2n_prch_tdD_pure_T_extra);;

(* the pre J_D: the memory facts of the tail C that the segment does not     *)
(* produce, plus the registers of the merge                                  *)
let s2n_prch_knownC = [`~(conn:int64 = word 0)`; `~(sec:int64 = word 0)`;
              `~(a_cs:int64 = word 0)`; `~(config:int64 = word 0)`];;

let s2n_prch_atomsC = s2n_prch_flatten_pre s2n_prch_knownC s2n_prch_pC4body;;

let s2n_prch_tdD_jidx = [4;5;6;7;9;10;11;12;13;14;15;17;19;20;21;26;28;29;30;
  31;32;33;35;36;37;38;43;44;45;46;47;48;49;50;51;52];;

let s2n_prch_tdD_J_extra = conjuncts
 `!j. j < val (ncs:int16)
      ==> read (memory :> bytes(s2n_sca_eff_gcc13_O2 (a_v:byte) (cs:num->int64)
        (csv:num->num) j,s2n_cipher_suite_size)) (s:armstate) =
          s2n_sca_effv_gcc13_O2 a_v csv (svv:num->num) j`;;

let s2n_prch_tdD_J_eph = conjuncts
 `!j. j < val (ncs:int16) /\
      ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 (a_v:byte) (csv:num->num)
        (svv:num->num) j) = word 0)
      ==> read (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
        a_v csv svv j))) (s:armstate) = (eph:num->byte) j`;;

let s2n_prch_tdD_J = s2n_prch_td_dedup (map (fun i -> el i s2n_prch_atomsC)
  s2n_prch_tdD_jidx @ s2n_prch_tdD_J_extra @ s2n_prch_tdD_J_eph);;

(* the statements of the segment S_D', of the tail D                         *)
let s2n_prch_td_Jbody = list_mk_conj s2n_prch_tdD_J;;

let s2n_prch_td_Jabs = mk_abs(s2n_prch_td_s, s2n_prch_td_Jbody);;

let s2n_prch_td_psd_body = snd(dest_abs s2n_prch_td_psd);;

let s2n_prch_td_qsd_body = snd(dest_abs s2n_prch_td_qsd);;

let s2n_prch_td_pre' = mk_abs(s2n_prch_td_s, mk_conj(s2n_prch_td_psd_body,
  s2n_prch_td_Jbody));;

let s2n_prch_td_qsd' = mk_abs(s2n_prch_td_s, mk_conj(s2n_prch_td_qsd_body,
  s2n_prch_td_Jbody));;

let S2N_PRCH_SEG_D'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_td_pre'; s2n_prch_td_qsd'; s2n_prch_td_c_sd]) in
    list_mk_forall(s2n_prch_td_vars, mk_imp(list_mk_conj s2n_prch_tdD_pure_all,
      ens)) in
  fun () -> t;;

(* the suite that the loop of s2n_set_cipher_as_server selects is one that   *)
(* the candidate function g proposes                                         *)
let S2N_PRCH_LOOP_MEM_FIN jt =
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         REPEAT DISJ2_TAC THEN EXISTS_TAC jt THEN
         ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];;

let S2N_PRCH_LOOP_MEM = prove
 (`!n i (g:num->num#int64#bool) st (f:int64) (l:int64).
     FST(s2n_sca_loop_gcc13_O2 n i g st f l) = 0
     ==> (SND(s2n_sca_loop_gcc13_O2 n i g st f l) = f /\ ~(f = word 0)) \/
         (SND(s2n_sca_loop_gcc13_O2 n i g st f l) = l /\ ~(l = word 0)) \/
         (?j. i <= j /\ j < i + n /\ 3 <= FST(g j) /\
              SND(s2n_sca_loop_gcc13_O2 n i g st f l) = FST(SND(g j)))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[s2n_sca_loop_gcc13_O2] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ; ARITH_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun ih ->
    ASSUME_TAC(SPECL [`i + 1`; `g:num->num#int64#bool`; `st:bool`] ih)) THEN
  REWRITE_TAC[s2n_sca_loop_gcc13_O2] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 0` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:int64`; `l:int64`]) THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN S2N_PRCH_LOOP_MEM_FIN `j:num`;
    ALL_TAC] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 1` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 2` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 3` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:int64`; `(if l = word 0 then
      FST(SND((g:num->num#int64#bool) i)) else l):int64`]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `l:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST [S2N_PRCH_LOOP_MEM_FIN `j:num`; S2N_PRCH_LOOP_MEM_FIN `i:num`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `st \/ SND(SND((g:num->num#int64#bool) i))` THENL
   [ASM_REWRITE_TAC[] THEN TRY DISCH_TAC THEN S2N_PRCH_LOOP_MEM_FIN `i:num`;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(if f = word 0 then FST(SND((g:num->
    num#int64#bool) i)) else f):int64`; `l:int64`]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `f:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST [S2N_PRCH_LOOP_MEM_FIN `j:num`; S2N_PRCH_LOOP_MEM_FIN `i:num`]);;

let S2N_PRCH_CAND_ELT = prove
 (`!listed vcl avail authok ksnull ksr ksb cfgnull cr pskok lowv p h.
     3 <= FST(s2n_sca_cand_gcc13_O2 listed vcl avail authok ksnull ksr ksb
                cfgnull cr pskok lowv p h)
     ==> FST(SND(s2n_sca_cand_gcc13_O2 listed vcl avail authok ksnull ksr ksb
                   cfgnull cr pskok lowv p h)) = p`,
  REWRITE_TAC[s2n_sca_cand_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ARITH_TAC);;

let S2N_PRCH_G_ELT = prove
 (`!e count av psk hm pc ex wcf em wm dc cs csv svv r b cr fs fc ciph j.
     3 <= FST(s2n_sca_g_gcc13_O2 e count av psk hm pc ex wcf em wm dc cs csv
                svv r b cr fs fc ciph j)
     ==> FST(SND(s2n_sca_g_gcc13_O2 e count av psk hm pc ex wcf em wm dc cs
                   csv svv r b cr fs fc ciph j)) = s2n_sca_eff_gcc13_O2 av cs
                     csv j`,
  REWRITE_TAC[s2n_sca_g_gcc13_O2] THEN REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC S2N_PRCH_CAND_ELT);;

let S2N_PRCH_SCA_READ_FIELD = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_sca_field_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_PRCH_SCA_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s) /\
   (!(a:int64) s. val(read (memory :> bytes16 a) s) =
                  read (memory :> bytes(a,2)) s) /\
   (!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes64 a) s) =
                  read (memory :> bytes(a,8)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; BYTES16_WBYTES;
              BYTES32_WBYTES; BYTES64_WBYTES; VAL_READ_WBYTES; DIMINDEX_8;
              DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PRCH_SCA_READ_WORDS = prove
 (`(!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 1)) /\
   (!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 4)) /\
   (!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 8))`,
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[S2N_PRCH_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_PRCH_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the fields at offset 0                                                    *)
let S2N_PRCH_SCA_READ_WORDS0 =
  let mk th = GEN_ALL(REWRITE_RULE[WORD_ADD_0; ADD_CLAUSES]
                (INST [`0`,`k:num`] (SPEC_ALL th))) in
  end_itlist CONJ (map mk (CONJUNCTS S2N_PRCH_SCA_READ_WORDS));;

let S2N_PRCH_SCA_BYTE_MOD = prove
 (`!n. word(n MOD 256):byte = word n`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_PRCH_SCA_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word(val w DIV 256); word(val w)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[S2N_PRCH_SCA_BYTE_MOD]);;

let S2N_PRCH_SCA_MOD16 = GEN `x:num`
  (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
    (SPECL [`x:num`; `256`; `256`] MOD_MULT_MOD));;

let S2N_PRCH_SCA_B01 = prove
 (`!b0 b1. b0 < 256 /\ b1 < 256
    ==> (((256 * b0 + b1) MOD 65536) DIV 256) MOD 256 +
        256 * ((256 * b0 + b1) MOD 65536 MOD 256 + 0) = b0 + 256 * b1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(256 * b0 + b1) MOD 65536 = 256 * b0 + b1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(256 * b0 + b1) DIV 256 = b0 /\
                (256 * b0 + b1) MOD 256 = b1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `b1:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `b0:num` THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_PRCH_SCA_READ_IANA = prove
 (`!(a:int64) n N s.
     read (memory :> bytes(a,n)) s = N /\ 26 <= n
     ==> read (memory :> bytelist(word_add a (word 24),2)) s =
         tls_u16(s2n_sca_iana_gcc13_O2 N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `24`; `2`; `s:armstate`]
         S2N_PRCH_SCA_READ_FIELD) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[S2N_PRCH_SCA_TLS_U16; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH; ARITH] THEN ASM_REWRITE_TAC[num_of_bytelist] THEN
  REWRITE_TAC[s2n_sca_iana_gcc13_O2; s2n_sca_field_gcc13_O2] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_16] THEN
  ABBREV_TAC `x = N DIV 2 EXP (8 * 24)` THEN
  SUBGOAL_THEN `N DIV 2 EXP (8 * 25) = x DIV 256` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[DIV_DIV] THEN
    AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MP_TAC(SPEC `x:num` S2N_PRCH_SCA_MOD16) THEN
  MP_TAC(SPECL [`x MOD 256`; `(x DIV 256) MOD 256`] S2N_PRCH_SCA_B01) THEN
  ANTS_TAC THENL [CONJ_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ARITH_TAC);;

(* the low byte of a 32-bit read                                             *)
let S2N_PRCH_BYTE0_OF_32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s =
     word_subword (read (memory :> bytes32 a) s) (0,8)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_8] THEN
  REWRITE_TAC[S2N_PRCH_SCA_VAL_BYTES; DIV_1; EXP; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBST1_TAC(ARITH_RULE `256 = 2 EXP (8 * 1)`) THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

(* arithmetic facts about the 16-bit counts                                  *)
let S2N_PRCH_VAL_ZX16_32 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_PRCH_VAL_BOUND16 = prove
 (`!x:int16. val x < 65536`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PRCH_BYTES0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

(* the table of the cipher suites lies in the data of the library            *)
let S2N_PRCH_TABLE_BOUNDS = prove
 (`!i. i < 36
       ==> libs2n_data <= SND(EL i s2n_all_cipher_suites_gcc13_O2) /\
           SND(EL i s2n_all_cipher_suites_gcc13_O2) + 104 <=
           libs2n_data + libs2n_data_size`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV);;

(* proof of the segment S_D                                                  *)
let S2N_PRCH_SD_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_SD_CALLEE_THM =
  CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
   (REWRITE_RULE[s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2]
     S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_PRCH_SD_ILIST =
  map (fun v -> match fst(dest_var v) with
         "returnaddress" -> `read X30 s:int64`
       | "stackpointer" -> `read SP s:int64`
       | _ -> s2n_prch_td_sub (s2n_prch_td_ren v)) s2n_prch_vS;;

let S2N_PRCH_SD_RES = rhs(concl(REWRITE_CONV[s2n_prch_res_gcc13_O2]
  (s2n_prch_td_sub s2n_prch_td_res)));;

let s2n_prch_sd_c1 = s2n_prch_td_sub `val (cv1:byte) < val (sv1:byte) /\
  s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word 0x5600)`;;

let s2n_prch_sd_c2 = s2n_prch_td_sub `s2n_sca_listed_gcc13_O2 e (val
  (cnt:int16)) (word 0xff) /\ bit s2n_connection__handshake__renegotiation_bit
  (rf:byte)`;;

let s2n_prch_sd_f n = subst [S2N_PRCH_SD_RES,`RES:num#int64`] (subst
  [mk_small_numeral n,`N:num`] `FST(RES:num#int64) = N`);;

let S2N_PRCH_SD_RESOLVE_IF ts =
  let ths = map ASSUME ts in
  RULE_ASSUM_TAC(fun th -> if is_cond(concl th) then REWRITE_RULE ths th else
    th) THEN
  S2N_PRCH_SPLIT_CONJS;;

let S2N_PRCH_SD_FINAL = S2N_FINAL_TAC THEN REWRITE_TAC[s2n_prch_res_gcc13_O2]
  THEN ASM_REWRITE_TAC[];;

let S2N_PRCH_SD_ERR_EXIT = ARM_STEPS_TAC S2N_PRCH_SD_EX [9] THEN ARM_STEPS_TAC
  S2N_PRCH_SD_EX (10--14) THEN S2N_PRCH_SD_FINAL;;

let S2N_PRCH_SD_OK_EXIT = ARM_STEPS_TAC S2N_PRCH_SD_EX [9] THEN
  S2N_PRCH_SD_FINAL;;

let S2N_PRCH_SD_LEAF = W(fun (asl,_) ->
  if exists (fun (_,th) -> concl th = `read X0 s8 = word 0:int64`) asl
  then S2N_PRCH_SD_OK_EXIT else S2N_PRCH_SD_ERR_EXIT);;

let rec S2N_PRCH_SD_CASES : tactic = fun gl ->
  let (asl,w) = gl in
  match (try Some (find (fun (_,th) -> is_cond(concl th)) asl) with Failure _
    -> None) with
    None -> S2N_PRCH_SD_LEAF gl
  | Some (_,th) ->
      let (c,_) = dest_cond (concl th) in
      (ASM_CASES_TAC c THENL
        [S2N_PRCH_SD_RESOLVE_IF [c] THEN S2N_PRCH_SD_CASES;
         S2N_PRCH_SD_RESOLVE_IF [mk_neg c] THEN
         RULE_ASSUM_TAC(REWRITE_RULE[s2n_sca_final_gcc13_O2]) THEN
           S2N_PRCH_SD_CASES]) gl;;

let S2N_PRCH_SD_AFTER = S2N_PRCH_SD_CASES;;

(* if the count is known to be 0 (the list is NULL), rewrite the facts with  *)
(* it                                                                        *)
let S2N_PRCH_SD_CNT_NORM =
  W(fun (asl,_) ->
    let eqs = filter (fun th -> let c = concl th in is_eq c && lhs c =
      s2n_prch_td_cnt_e)
                     (map snd asl) in
    if eqs = [] then ALL_TAC
    else RULE_ASSUM_TAC(fun th -> if mem th eqs then th else REWRITE_RULE eqs
      th));;

let S2N_PRCH_SD_BODY ilist =
  S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_UNGUARD THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2])
    THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PRCH_UNGUARD THEN S2N_PRCH_SPLIT_CONJS THEN
  ARM_STEPS_TAC S2N_PRCH_SD_EX (1--4) THEN
  S2N_PC_TAC [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  ARM_STEPS_TAC S2N_PRCH_SD_EX (5--7) THEN
  (SUBGOAL_THEN `read (W2 :> bottom_16) s7 = word_subword (csz:int32)
    (1,16):int16` ASSUME_TAC THENL
    [FIRST_ASSUM(fun th ->
       if is_eq(concl th) && lhand(concl th) = `read X2 s7:int64`
       then REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                        READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                        DIMINDEX_16; th] THEN CONV_TAC WORD_BLAST
       else NO_TAC);
     ALL_TAC]) THEN
  S2N_PRCH_SD_CNT_NORM THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_SD_EX, S2N_PRCH_SD_CALLEE_THM)
     ilist 8 THEN
  S2N_PRCH_SD_AFTER;;

let s2n_prch_sd_null_wire = (fun l -> map (vsubst [`word
  0:int64`,`wire:int64`]) l);;

let s2n_prch_sd_null_psk = (fun l -> map (vsubst [`word 0:int64`,`psk:int64`])
  l);;

let S2N_PRCH_SD_SUBST_WIRE = (SUBST_ALL_TAC(ASSUME `wire:int64 = word 0`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_SPLIT_CONJS;;

let S2N_PRCH_SD_SUBST_PSK = (SUBST_ALL_TAC(ASSUME `psk:int64 = word 0`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_SPLIT_CONJS;;

let S2N_PRCH_SEG_D = prove(S2N_PRCH_SEG_D_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [S2N_PRCH_SD_SUBST_WIRE THEN
    (ASM_CASES_TAC `psk:int64 = word 0` THENL
      [S2N_PRCH_SD_SUBST_PSK THEN S2N_PRCH_SD_BODY (s2n_prch_sd_null_psk
        (s2n_prch_sd_null_wire S2N_PRCH_SD_ILIST));
       S2N_PRCH_SD_BODY (s2n_prch_sd_null_wire S2N_PRCH_SD_ILIST)]);
    (ASM_CASES_TAC `psk:int64 = word 0` THENL
      [S2N_PRCH_SD_SUBST_PSK THEN S2N_PRCH_SD_BODY (s2n_prch_sd_null_psk
        S2N_PRCH_SD_ILIST);
       S2N_PRCH_SD_BODY S2N_PRCH_SD_ILIST])]);;

(* S_D' = S_D with the facts J_D kept                                        *)
let S2N_PRCH_SEG_D_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_td_c_sd;;

let S2N_PRCH_SEGD_KEPT_TAC =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]) THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PRCH_SPLIT_CONJS THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC THEN
  S2N_PRCH_ATOM_TAC S2N_PRCH_SEG_D_KEEPS s2n_prch_td_vars s2n_prch_td_c_sd;;

let S2N_PRCH_SEG_D' = prove(S2N_PRCH_SEG_D'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    mk_abs(s2n_prch_td_s,s2n_prch_td_psd_body);
                                   mk_abs(s2n_prch_td_s,s2n_prch_td_qsd_body);
                                     s2n_prch_td_c_sd; s2n_prch_td_Jabs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_SEGD_KEPT_TAC;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_td_vars S2N_PRCH_SEG_D) THEN
        ASM_REWRITE_TAC[])]);;

(* the statement of the tail D: post and frame                               *)
(* the ghosts of the tail C for the suite j chosen by the loop               *)
let s2n_prch_td_effj = `s2n_sca_eff_gcc13_O2 (a_v:byte) (cs:num->int64)
  (csv:num->num) (j:num)`;;

let s2n_prch_td_effvj = `s2n_sca_effv_gcc13_O2 (a_v:byte) (csv:num->num)
  (svv:num->num) (j:num)`;;

let s2n_prch_td_kexj = subst [s2n_prch_td_effvj,`V:num`] `s2n_sca_kex_gcc13_O2
  (V:num)`;;

let s2n_prch_td_authj = subst [s2n_prch_td_effvj,`V:num`]
  `(word(s2n_sca_field_gcc13_O2 (V:num) 40 4)):int32`;;

let s2n_prch_td_ephj = `(eph:num->byte) (j:num)`;;

let s2n_prch_td_flags' = s2n_prch_td_sub `(if s2n_sca_listed_gcc13_O2 (e:num->
  int16) (val (cnt:int16)) (word 0xff) then word_or (flg:int32) (word 8) else
  flg):int32`;;

let s2n_prch_td_cflagsj = subst [s2n_prch_td_flags',`FL:int32`] `(word_subword
  (FL:int32) (0,8)):byte`;;

let s2n_prch_td_lbj = subst [s2n_prch_td_effvj,`V:num`] `tls_u16
  (s2n_sca_iana_gcc13_O2 (V:num))`;;

let s2n_prch_td_aokj =
  subst [s2n_prch_td_authj,`a_auth:int32`; s2n_prch_td_kexj,`a_kex:int64`;
    s2n_prch_td_ephj,`a_eph:byte`; s2n_prch_td_cflagsj,`a_cflags:byte`]
  `(\i. s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 (a_cflags:byte) \/
    ~((config:int64) = word 0) /\ bit 1 (fflags:byte)) mode a_auth a_kex a_eph
    (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)) a_pk a_ch
    a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i)
    (a_lnid i) (a_cnid i)):num->bool`;;

let s2n_prch_td_ghost_subst =
  [s2n_prch_td_effj,`a_cs:int64`; s2n_prch_td_kexj,`a_kex:int64`;
    s2n_prch_td_authj,`a_auth:int32`;
   s2n_prch_td_ephj,`a_eph:byte`; s2n_prch_td_cflagsj,`a_cflags:byte`;
     s2n_prch_td_lbj,`lb:byte list`;
   s2n_prch_td_aokj,`a_ok:num->bool`];;

let s2n_prch_td_qC_conjs = conjuncts s2n_prch_qC4body;;

let s2n_prch_td_qC_regs = list_mk_conj (butlast s2n_prch_td_qC_conjs);;

let s2n_prch_td_qC_rest = vsubst s2n_prch_td_ghost_subst (last
  s2n_prch_td_qC_conjs);;

let s2n_prch_td_exj_body res =
  subst [res,`RES:num#int64`; s2n_prch_td_qC_rest,`TDRESTPH:bool`]
  `((j:num) < val (ncs:int16) /\
    SND(RES:num#int64) = s2n_sca_eff_gcc13_O2 (a_v:byte) (cs:num->int64)
      (csv:num->num) j /\
    read (memory :> bytes64 sec) s = SND RES /\
    read (memory :> bytes32 conn) s =
    (if s2n_sca_listed_gcc13_O2 e (val (word_subword (csz:int32) (1,16):int16))
      (word 0xff)
     then word_or (flg:int32) (word 8) else flg) /\ TDRESTPH)`;;

let s2n_prch_td_qD_body =
  let res = s2n_prch_td_sub s2n_prch_td_res in
  let ex = mk_exists(`j:num`, s2n_prch_td_exj_body res) in
  subst [res,`RES:num#int64`; ex,`TDEXPH:bool`;
    s2n_prch_td_qC_regs,`TDREGSPH:bool`]
  `(TDREGSPH /\
    (if val (cv1:byte) < val (sv1:byte) /\ s2n_sca_listed_gcc13_O2 e (val
      (word_subword (csz:int32) (1,16):int16)) (word 0x5600)
     then read X0 s = word 0xffffffff /\
          read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
          word S2N_ERR_FALLBACK_DETECTED
     else if s2n_sca_listed_gcc13_O2 e (val (word_subword csz (1,16):int16))
       (word 0xff) /\
             bit s2n_connection__handshake__renegotiation_bit (rf:byte)
     then read X0 s = word 0xffffffff /\
          read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
          word S2N_ERR_BAD_MESSAGE
     else if FST(RES:num#int64) = 1
     then read X0 s = word 0xffffffff /\
          read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
          word S2N_ERR_NULL
     else if FST RES = 2 then read X0 s = word 0xffffffff
     else if FST RES = 0 then TDEXPH
     else read X0 s = word 0xffffffff /\
          read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
          word S2N_ERR_CIPHER_NOT_SUPPORTED))`;;

let s2n_prch_td_qD = mk_abs(s2n_prch_td_s, s2n_prch_td_qD_body);;

let s2n_prch_td_c_d =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 704),704);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(word_add conn (word 1416),24);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_TAIL_D_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_td_pre'; s2n_prch_td_qD; s2n_prch_td_c_d]) in
    list_mk_forall(s2n_prch_td_vars, mk_imp(list_mk_conj s2n_prch_tdD_pure_T,
      ens)) in
  fun () -> t;;

(* the tail D: the segment S_D' then the tail C                              *)
let S2N_PRCH_TD_EX = S2N_PRCH_EXEC_FN();;

let (_,[s2n_prch_td_nn;s2n_prch_td_ii;s2n_prch_td_gg;s2n_prch_td_stt;
  s2n_prch_td_ff;s2n_prch_td_ll]) = strip_comb S2N_PRCH_SD_RES;;

let s2n_prch_td_jlt = `j < val (ncs:int16)`;;

let s2n_prch_td_gj = mk_comb(s2n_prch_td_gg,`j:num`);;

let s2n_prch_td_gelt_tm =
  vsubst [s2n_prch_td_gj,`g:num#int64#bool`]
   (mk_eq(`FST(SND(g:num#int64#bool)):int64`, `s2n_sca_eff_gcc13_O2 a_v cs csv
     (j:num)`));;

let s2n_prch_td_sndeff = mk_eq(mk_comb(`SND:num#int64->int64`,S2N_PRCH_SD_RES),
  s2n_prch_td_effj);;

let s2n_prch_td_inst_j =
  W(fun (asl,_) ->
    let jlt_th = ASSUME s2n_prch_td_jlt in
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if is_forall c &&
         (let (x,b) = dest_forall c in
          type_of x = `:num` && is_imp b &&
          mem (mk_comb(mk_comb(`(<):num->num->bool`,x),`val (ncs:int16)`))
              (conjuncts(lhand b)))
      then STRIP_ASSUME_TAC (REWRITE_RULE[jlt_th] (SPEC `j:num` th))
      else ALL_TAC) asl);;

let s2n_prch_td_static = `read (memory :> bytes (s2n_sca_eff_gcc13_O2
  (a_v:byte) (cs:num->int64) (csv:num->num) (j:num),104)) s1 =
  s2n_sca_effv_gcc13_O2 a_v csv (svv:num->num) j`;;

let [td_w8;td_w32;td_w64] = CONJUNCTS S2N_PRCH_SCA_READ_WORDS;;

let s2n_prch_td_effvj_t = `s2n_sca_effv_gcc13_O2 (a_v:byte) (csv:num->num)
  (svv:num->num) (j:num)`;;

let s2n_prch_td_inst_word th k =
  let th1 = ISPECL [s2n_prch_td_effj; `104`; s2n_prch_td_effvj_t;
    mk_small_numeral k; `s1:armstate`] th in
  let ant = lhand(concl th1) in
  MP th1 (CONJ (ASSUME s2n_prch_td_static) (EQT_ELIM(NUM_REDUCE_CONV(rand
    ant))));;

let s2n_prch_td_a1 = s2n_prch_td_inst_word td_w64 32;;

let s2n_prch_td_a2 = s2n_prch_td_inst_word td_w32 40;;

let s2n_prch_td_a3 = MP (ISPECL [s2n_prch_td_effj; `104`; s2n_prch_td_effvj_t;
  `s1:armstate`] S2N_PRCH_SCA_READ_IANA)
                (CONJ (ASSUME s2n_prch_td_static) (EQT_ELIM(NUM_REDUCE_CONV `26
                  <= 104`)));;

let s2n_prch_td_data = `(word(pc + libs2n_data):int64),libs2n_data_size`;;

let s2n_prch_td_f3 = subst [s2n_prch_td_kexj,`K:int64`] `~(K:int64 = word 0)
  ==> ALL (nonoverlapping (K,1)) [word_sub stackpointer (word 208),208;
  tlsb,libs2n_tls_size]`;;

let S2N_PRCH_TD_USE_IMP = W(fun (asl,w) -> FIRST_ASSUM(fun th ->
  if is_imp(concl th) && rand(concl th) = w
  then MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC));;

let s2n_prch_td_tc_ghost = [`a_cs:int64`,`p:int64`;
  `a_kex:int64`,s2n_prch_td_kexj; `a_auth:int32`,s2n_prch_td_authj;
   `a_eph:byte`,s2n_prch_td_ephj; `a_cflags:byte`,s2n_prch_td_cflagsj; `lb:byte
     list`,s2n_prch_td_lbj;
   `a_ok:num->bool`,s2n_prch_td_aokj];;

let s2n_prch_td_tc_ilist = map (fun v -> try assoc v s2n_prch_td_tc_ghost with
  Failure _ -> v) (fst(strip_forall(concl S2N_PRCH_TAIL_C)));;

let S2N_PRCH_TD_CONTRA = FIRST_X_ASSUM(fun th -> if concl th = `~(word 0:int64
  = word 0)` then MP_TAC th THEN REWRITE_TAC[] else NO_TAC);;

let S2N_PRCH_TD_MERGE =
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_prch_res_gcc13_O2]) THEN S2N_PRCH_SPLIT_CONJS
    THEN
  MP_TAC(SPECL [s2n_prch_td_nn;s2n_prch_td_ii;s2n_prch_td_gg;s2n_prch_td_stt;
    s2n_prch_td_ff;s2n_prch_td_ll] S2N_PRCH_LOOP_MEM) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THENL [S2N_PRCH_TD_CONTRA; S2N_PRCH_TD_CONTRA; ALL_TAC] THEN
  SUBGOAL_THEN s2n_prch_td_gelt_tm ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PRCH_G_ELT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN s2n_prch_td_jlt ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `j < 0 + val
     (ncs:int16)`)) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN s2n_prch_td_sndeff ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]
    THEN
  s2n_prch_td_inst_j THEN
  STRIP_ASSUME_TAC (REWRITE_RULE[GSYM s2n_sca_kex_gcc13_O2] s2n_prch_td_a1)
    THEN
  STRIP_ASSUME_TAC s2n_prch_td_a2 THEN STRIP_ASSUME_TAC s2n_prch_td_a3 THEN
  ABBREV_TAC `p:int64 = s2n_sca_eff_gcc13_O2 (a_v:byte) (cs:num->int64)
    (csv:num->num) (j:num)` THEN
  SUBGOAL_THEN `ALL (nonoverlapping (p:int64,104)) [word_sub stackpointer (word
    208),208; tlsb,libs2n_tls_size]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN CONJ_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING
     THEN
    EXISTS_TAC s2n_prch_td_data THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN s2n_prch_td_f3 ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN (subst [s2n_prch_td_kexj,`K:int64`] `contained (K:int64,1)
      ((word(pc + libs2n_data):int64),libs2n_data_size)`) ASSUME_TAC THENL
      [S2N_PRCH_TD_USE_IMP; ALL_TAC] THEN
    REWRITE_TAC[ALL] THEN CONJ_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING
      THEN
    EXISTS_TAC s2n_prch_td_data THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_PRCH_EXPAND_COPIES THEN
  SUBGOAL_THEN `nonoverlapping (word_add (p:int64) (word 24),2) (word_sub
    stackpointer (word 208),208)` ASSUME_TAC THENL [NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME (mk_eq(`read (memory :> bytes32 conn)
    s1`, s2n_prch_td_flags'))] (SPECL [`conn:int64`; `s1:armstate`]
    S2N_PRCH_BYTE0_OF_32)) THEN
  SUBGOAL_THEN `read (memory :> bytes64 sec) s1 = (p:int64)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TD_EX S2N_PRCH_TAIL_C s2n_prch_td_tc_ilist 2
    THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[s2n_prch_res_gcc13_O2] THEN ASM_REWRITE_TAC[]
    THEN
  REWRITE_TAC[ARITH_EQ] THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];;

let S2N_PRCH_TD_FIN_ERR = S2N_FINAL_TAC THEN REWRITE_TAC[s2n_prch_res_gcc13_O2]
  THEN ASM_REWRITE_TAC[];;

let rec S2N_PRCH_TD_ERR_CASES_ ths : tactic = fun gl ->
  let (asl,w) = gl in
  match (try Some (find (fun (_,th) -> is_cond(concl th)) asl) with Failure _
    -> None) with
    None ->
      (RULE_ASSUM_TAC(fun th ->
         if is_neg(concl th) && not(mem th ths) &&
            can (find_term (fun u -> is_const u && fst(dest_const u) =
              "s2n_sca_loop_gcc13_O2")) (concl th)
         then REWRITE_RULE ths th else th) THEN
       S2N_PRCH_SPLIT_CONJS THEN S2N_PRCH_TD_FIN_ERR) gl
  | Some (_,th) ->
      let (c,_) = dest_cond (concl th) in
      let cp = ASSUME c and cn = ASSUME (mk_neg c) in
      (ASM_CASES_TAC c THENL
        [S2N_PRCH_SD_RESOLVE_IF [c] THEN S2N_PRCH_TD_ERR_CASES_ (cp::ths);
         S2N_PRCH_SD_RESOLVE_IF [mk_neg c] THEN S2N_PRCH_TD_ERR_CASES_
           (cn::ths)]) gl;;

let S2N_PRCH_TD_ERR_CASES = RULE_ASSUM_TAC(REWRITE_RULE[s2n_prch_res_gcc13_O2])
  THEN S2N_PRCH_TD_ERR_CASES_ [];;

let S2N_PRCH_TD_ERROR = S2N_PRCH_TD_ERR_CASES;;

let S2N_PRCH_TAIL_D = prove(S2N_PRCH_TAIL_D_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TD_EX S2N_PRCH_SEG_D' (S2N_PRCH_ILIST
    S2N_PRCH_SEG_D') 1 THENL
   [S2N_PRCH_TD_MERGE; S2N_PRCH_TD_ERROR]);;
(* ------------------------------------------------------------------------- *)
(* Tail E, from 0x51738: the copy of the 2 bytes of the old cipher suite.    *)
(* ------------------------------------------------------------------------- *)

(* the tail E: from 0x51738, the copy of the 2 bytes of the old suite        *)
let s2n_prch_te_vars = s2n_prch_td_vars @ [`mmf:int64`; `ocs:int64`];;

(* the atoms of the precondition of the tail D                               *)
let s2n_prch_tdD_pre_atoms = s2n_prch_td_dedup (conjuncts s2n_prch_td_psd_body
  @ s2n_prch_tdD_J);;

let s2n_prch_te_is_reg t = (match t with
    Comb(Comb(Const("aligned_bytes_loaded",_),_),_) -> true |
      Comb(Comb(Comb(Const("aligned_bytes_loaded",_),_),_),_) -> true
  | _ -> false) ||
  (is_eq t && (match lhs t with
      Comb(Comb(Const("read",_),Const(("PC"|"SP"|"X19"|"X20"),_)),_) -> true
    | _ -> false));;

let s2n_prch_te_la_atom = `read (memory :> bytelist (word_add stackpointer
  (word 40),2)) s = (la:byte list)`;;

let s2n_prch_te_J = filter (fun t -> not(s2n_prch_te_is_reg t) && t <>
  s2n_prch_te_la_atom) s2n_prch_tdD_pre_atoms;;

(* the atoms of the segment                                                  *)
let s2n_prch_te_psd_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x51738) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
  read (memory :> bytes64 sec) s = (ocs:int64) /\
  read (memory :> bytelist (word_add ocs (word 24),2)) s = (la:byte list) /\
  read (memory :> bytes64 (word(pc + got_tls_get_addr))) s = tga /\
  read (memory :> bytes64 (word(pc + got_memmove))) s = mmf /\
  read (memory :> bytes8 (word(pc + data_s_s2n_stack_traces_enabled))) s = word
    0 /\
  read (memory :> bytes(ea,el)) s = ev`;;

let s2n_prch_te_pse = mk_abs(s2n_prch_td_s, s2n_prch_te_psd_text);;

let s2n_prch_te_qse =
 `\s. read PC s = word(pc + 0x5175c) /\ read SP s = stackpointer /\
      read X19 s = conn /\ read X20 s = word_add stackpointer (word 40) /\
      read (memory :> bytelist (word_add stackpointer (word 40),2)) s =
        (la:byte list)`;;

let s2n_prch_te_c_se =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* the pure facts of the segment                                             *)
let (s2n_prch_vM,s2n_prch_pureM,s2n_prch_preM,s2n_prch_postM,s2n_prch_frameM) =
  s2n_prch_stmt_parts
  S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let s2n_prch_te_ren = [`word_add stackpointer (word 40):int64`,`dst:int64`;
              `word_add ocs (word 24):int64`,`src:int64`; `2`,`val
                (len:int64)`];;

let s2n_prch_te_pure_M = map (fun c -> vsubst [`word_add stackpointer (word
  40):int64`,`dst:int64`;
                                      `word_add ocs (word
                                        24):int64`,`src:int64`] c) (conjuncts
                                        s2n_prch_pureM);;

let s2n_prch_te_pure_M' = map (fun c -> rhs(concl(DEPTH_CONV
  S2N_VAL_WORD_NUMERAL_CONV (vsubst [`word 2:int64`,`len:int64`] c))))
  s2n_prch_te_pure_M;;

let s2n_prch_te_pure_extra = conjuncts
 `~(conn:int64 = word 0) /\ ~(sec:int64 = word 0) /\
  LENGTH (la:byte list) = 2 /\ ~(word_add (ocs:int64) (word 24) = word 0) /\
  ~(word_add (stackpointer:int64) (word 40) = word 0) /\
  4880 <= val(stackpointer:int64) /\ val stackpointer + 64 <= 2 EXP 64 /\
  val conn + s2n_connection_size <= 2 EXP 64 /\
  nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
    16),16) /\
  nonoverlapping (word_add stackpointer (word 40),2) (word_sub stackpointer
    (word 16),16) /\
  ALL (nonoverlapping (word_add stackpointer (word 40),2))
      [conn,s2n_connection_size; sec,8; word_add ocs (word 24),2; ea,el;
       tlsb,libs2n_tls_size; word(pc + libs2n_data),libs2n_data_size;
       word pc,libs2n_size]`;;

let s2n_prch_te_pure_se = s2n_prch_td_dedup (s2n_prch_te_pure_M' @
  s2n_prch_te_pure_extra);;

let S2N_PRCH_SEG_E_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_te_pse; s2n_prch_te_qse; s2n_prch_te_c_se]) in
    list_mk_forall(s2n_prch_te_vars, mk_imp(list_mk_conj s2n_prch_te_pure_se,
      ens)) in
  fun () -> t;;

(* the segment S_E, its framed version and the tail E                        *)
let S2N_PRCH_TE_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_TE_CALLEE_THM =
  let th = SPECL [`word_add stackpointer (word 40):int64`; `word_add
    (ocs:int64) (word 24)`;
                  `word 2:int64`; `num_of_bytelist (la:byte list)`;
                  `pc:num`; `returnaddress:int64`; `spc:int64`; `tga:int64`;
                  `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
             S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`pc:num`; `returnaddress:int64`; `spc:int64`; `tga:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th);;

let S2N_PRCH_SEG_E = prove(S2N_PRCH_SEG_E_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_UNGUARD THEN
  SUBGOAL_THEN `read (memory :> bytes (word_add (ocs:int64) (word 24),2)) s0 =
    num_of_bytelist (la:byte list)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `read (memory :>
     bytelist (word_add (ocs:int64) (word 24),2)) s0 = (la:byte list)`)) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARM_STEPS_TAC S2N_PRCH_TE_EX (1--8) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TE_EX, S2N_PRCH_TE_CALLEE_THM)
   [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
     `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 9 THEN
  S2N_PRCH_VALS THEN ARM_STEPS_TAC S2N_PRCH_TE_EX [10] THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    ASM_REWRITE_TAC[]);;

(* the framed segment E and the statement of the tail E                      *)
let S2N_PRCH_RE = `[word_sub stackpointer (word 16),16; word_add stackpointer
  (word 40),2;
            tlsb,libs2n_tls_size]:(int64#num)list`;;

let s2n_prch_te_to_RE t = let t' = subst [S2N_PRCH_RE,S2N_PRCH_R208] t in
  if t' = t then failwith "te_to_RE: no change" else t';;

let s2n_prch_te_pure_objs =
  map s2n_prch_te_to_RE [s2n_prch_tdD_p9cfg; el 10 s2n_prch_pureC_l] @
  conjuncts
 `ALL (nonoverlapping (conn:int64,s2n_connection_size))
      [word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size] /\
  ALL (nonoverlapping (sec:int64,8))
      [word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size] /\
  ALL (nonoverlapping (word(pc + libs2n_data),libs2n_data_size))
      [word_sub stackpointer (word 16),16; word_add stackpointer (word 40),2;
       tlsb,libs2n_tls_size] /\
  (~(psk:int64 = word 0)
   ==> ALL (nonoverlapping (word_add psk (word 56),4))
         [word_sub stackpointer (word 16),16; word_add stackpointer (word
           40),2;
          tlsb,libs2n_tls_size]) /\
  (~(wire:int64 = word 0)
   ==> ALL (nonoverlapping (wire,(val (word_subword (csz:int32) (1,16):int16) +
     1) * 2))
         [word_sub stackpointer (word 16),16; word_add stackpointer (word
           40),2;
          tlsb,libs2n_tls_size])`;;

let s2n_prch_te_pure_E_all = s2n_prch_td_dedup (s2n_prch_tdD_pure_T @
  s2n_prch_te_pure_se @ s2n_prch_te_pure_objs @ [`(xl:num) = 0`]);;

let s2n_prch_te_J_body = list_mk_conj s2n_prch_te_J;;

let s2n_prch_te_pre' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_te_pse), s2n_prch_te_J_body));;

let s2n_prch_te_qse' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_te_qse), s2n_prch_te_J_body));;

let S2N_PRCH_SEG_E'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_te_pre'; s2n_prch_te_qse'; s2n_prch_te_c_se]) in
    list_mk_forall(s2n_prch_te_vars, mk_imp(list_mk_conj
      s2n_prch_te_pure_E_all, ens)) in
  fun () -> t;;

let s2n_prch_te_c_e =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 704),704);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(word_add conn (word 1416),24);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_prch_te_sub t = vsubst [`0`,`xl:num`] t;;

let s2n_prch_te_vars_T = filter (fun v -> fst(dest_var v) <> "xl")
  s2n_prch_te_vars;;

let s2n_prch_te_pure_T = filter (fun c -> c <> `0 = 0`) (map s2n_prch_te_sub
  s2n_prch_te_pure_E_all);;

let s2n_prch_te_pure_T = filter (fun c -> not(is_eq c && lhs c = `0` && rhs c =
  `0`)) s2n_prch_te_pure_T;;

let S2N_PRCH_TAIL_E_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
                s2n_prch_te_sub s2n_prch_te_pre'; s2n_prch_te_sub
                  s2n_prch_td_qD; s2n_prch_te_sub s2n_prch_te_c_e]) in
    list_mk_forall(s2n_prch_te_vars_T, mk_imp(list_mk_conj s2n_prch_te_pure_T,
      ens)) in
  fun () -> t;;

(* generic keep lemmas for a frame: a read at a address that does not        *)
(* overlap the memory regions of the frame is kept                           *)
let s2n_prch_frame_regions (c:term) =
  let pat = `memory :> bytes(w:int64,n:num)` in
  let ts = find_terms (fun t -> can (term_match [] pat) t) c in
  map (fun t -> dest_pair(rand(rand t))) ts;;

let s2n_prch_mk_nonov a n (w,m) =
  mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,
            mk_pair(a,n)), mk_pair(w,m));;

let S2N_PRCH_KEEP_TEMPLATES =
 [ "bytes64", (`8`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`);
   "bytes32", (`4`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`);
   "bytes16", (`2`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`);
   "bytes8", (`1`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`);
   "bytes", (`n:num`, `!s s':armstate. FR s s'
      ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`);
   "bytelist", (`n:num`, `!s s':armstate. FR s s'
      ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n))
        s`) ];;

let s2n_prch_mk_keep_lemma frame kind =
  let (n,body) = assoc kind S2N_PRCH_KEEP_TEMPLATES in
  let regs = s2n_prch_frame_regions frame in
  let a = `a:int64` in
  let nov = list_mk_conj (map (s2n_prch_mk_nonov a n) regs) in
  let body' = subst [frame,`FR:armstate->armstate->bool`] body in
  let stmt = mk_forall(a,mk_imp(nov,body')) in
  let stmt = if kind = "bytes" || kind = "bytelist" then mk_forall(n,stmt) else
    stmt in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_PRCH_KEEP_FRAME_TAC);;

let s2n_prch_mk_keep_lemmas frame =
  map (fun (k,_) -> k, s2n_prch_mk_keep_lemma frame k)
    S2N_PRCH_KEEP_TEMPLATES;;

(* instantiate the quantified drivers (over numbers) at the fresh numeric    *)
(* variables of the goal, when their guards hold                             *)
let S2N_PRCH_INST_FRESH vars0 =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let fvs = itlist (fun (_,th) -> union (frees (concl th))) asl (frees w) in
    let fresh = filter (fun v -> type_of v = `:num` && not (mem v vars0)) fvs
      in
    let qs = filter (fun (_,th) ->
      let c = concl th in
      is_forall c && type_of(fst(dest_forall c)) = `:num` &&
      not(is_iff(snd(dest_forall c)))) asl in
    MAP_EVERY (fun (_,th) ->
      MAP_EVERY (fun v ->
        let th' = SPEC v th in
        let c = concl th' in
        if is_imp c &&
           forall (fun x -> mem x facts) (conjuncts (lhand c))
        then STRIP_ASSUME_TAC
               (MP th' (end_itlist CONJ (map (fun x -> snd(find (fun (_,t) ->
                 concl t = x) asl)) (conjuncts (lhand c)))))
        else if is_imp c then ALL_TAC
        else STRIP_ASSUME_TAC th') fresh) qs);;

(* from contained x z and nonoverlapping y z derive nonoverlapping x y       *)
let S2N_PRCH_CONTAINED_DRIVERS =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let is_c th = match concl th with
        Comb(Comb(Const("contained",_),_),_) -> true | _ -> false in
    let is_n th = match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ -> false in
    let conts = filter is_c ths and novs = filter is_n ths in
    let facts = map concl ths in
    let news = ref [] in
    List.iter (fun c ->
      let (_,z) = dest_comb (concl c) in
      List.iter (fun nv ->
        let (na,nb) = (rand(rator(concl nv)), rand(concl nv)) in
        let nv' = if nb = z then Some nv
                  else if na = z then
                    Some(CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) nv)
                  else None in
        match nv' with
          None -> ()
        | Some th ->
            (try
               let r = MATCH_MP CONTAINED_NONOVERLAPPING (CONJ c th) in
               if not(mem (concl r) facts) && not(mem (concl r) (map concl
                 !news))
               then news := r :: !news
             with Failure _ -> ())) novs) conts;
    MAP_EVERY ASSUME_TAC !news);;

(* abbreviate the applications of function variables (a_sch i) in the        *)
(* address of the read of the goal, so that NONOVERLAPPING_TAC sees variable *)
(* bases                                                                     *)
let S2N_PRCH_ABBREV_APPS =
  W(fun (asl,w) ->
    let l = lhand w in
    let c = rand(rator l) in
    let e = match rand c with
        Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
          -> a
      | Comb(Const("bytes",_), p) -> fst(dest_pair p)
      | Comb(Const("bytelist",_), p) -> fst(dest_pair p)
      | _ -> failwith "S2N_PCH_ABBREV_APPS" in
    let is_app u =
      type_of u = `:int64` && is_comb u &&
      (let h = fst(strip_comb u) in
       is_var h || (is_const h &&
         mem (fst(dest_const h)) ["s2n_compatible_cert_gcc13_O2";
                                  "s2n_sca_eff_gcc13_O2";
                                  "s2n_sca_kex_gcc13_O2";
                                  "s2n_sca_ra_gcc13_O2";
                                    "s2n_elp_pdata_gcc13_O2"])) in
    let apps = find_terms is_app e in
    let maximal = filter (fun u -> not(exists (fun v -> v <> u &&
      can (find_term (fun x -> x = u)) v) apps)) apps in
    MAP_EVERY (fun (k,u) ->
      ABBREV_TAC (mk_eq(mk_var("addr"^string_of_int k,`:int64`),u)))
      (zip (1--length maximal) maximal));;

(* an atom read c s' = v of a conjunct of J: the read at s' is the read at s *)
let S2N_PRCH_ATOM_TAC keeps vars0 frame =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_PRCH_UNGUARD THEN S2N_PRCH_INST_FRESH vars0 THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  S2N_PRCH_ABBREV_APPS THEN S2N_PRCH_CONTAINED_DRIVERS THEN
  W(fun (asl,w) ->
    let l = lhand w in
    let s' = rand l in
    let c = rand(rator l) in
    let bc = rand c in
    let (kind, e, nopt) =
      match bc with
        Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
          -> (k, a, None)
      | Comb(Const("bytes",_), p) -> let (a,n) = dest_pair p in ("bytes", a,
        Some n)
      | Comb(Const("bytelist",_), p) -> let (a,n) = dest_pair p in ("bytelist",
        a, Some n)
      | _ -> failwith "S2N_PCH_ATOM_TAC: kind" in
    let lem = assoc kind keeps in
    let th0 = match nopt with None -> SPEC e lem | Some n -> SPEC e (SPEC n
      lem) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(f,_),t) -> f = frame && t = s' | _ -> false) (map snd asl) in
    let s = rand(rator(concl fh)) in
    MP_TAC th0 THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MP (SPECL [s;s'] th) fh)) THEN
    S2N_PRCH_UNGUARD THEN S2N_PRCH_INST_FRESH vars0 THEN S2N_PRCH_UNGUARD THEN
    ASM_REWRITE_TAC[]))];;

let S2N_PRCH_SCA_READ_FIELD = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_sca_field_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_PRCH_SCA_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s) /\
   (!(a:int64) s. val(read (memory :> bytes16 a) s) =
                  read (memory :> bytes(a,2)) s) /\
   (!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes64 a) s) =
                  read (memory :> bytes(a,8)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; BYTES16_WBYTES;
              BYTES32_WBYTES; BYTES64_WBYTES; VAL_READ_WBYTES; DIMINDEX_8;
              DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PRCH_SCA_READ_WORDS = prove
 (`(!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 1)) /\
   (!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 4)) /\
   (!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s =
          word(s2n_sca_field_gcc13_O2 N k 8))`,
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[S2N_PRCH_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_PRCH_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the fields at offset 0                                                    *)
let S2N_PRCH_SCA_READ_WORDS0 =
  let mk th = GEN_ALL(REWRITE_RULE[WORD_ADD_0; ADD_CLAUSES]
                (INST [`0`,`k:num`] (SPEC_ALL th))) in
  end_itlist CONJ (map mk (CONJUNCTS S2N_PRCH_SCA_READ_WORDS));;

let S2N_PRCH_SCA_BYTE_MOD = prove
 (`!n. word(n MOD 256):byte = word n`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_PRCH_SCA_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word(val w DIV 256); word(val w)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[S2N_PRCH_SCA_BYTE_MOD]);;

let S2N_PRCH_SCA_MOD16 = GEN `x:num`
  (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
    (SPECL [`x:num`; `256`; `256`] MOD_MULT_MOD));;

let S2N_PRCH_SCA_B01 = prove
 (`!b0 b1. b0 < 256 /\ b1 < 256
    ==> (((256 * b0 + b1) MOD 65536) DIV 256) MOD 256 +
        256 * ((256 * b0 + b1) MOD 65536 MOD 256 + 0) = b0 + 256 * b1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(256 * b0 + b1) MOD 65536 = 256 * b0 + b1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(256 * b0 + b1) DIV 256 = b0 /\
                (256 * b0 + b1) MOD 256 = b1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `b1:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `b0:num` THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_PRCH_SCA_READ_IANA = prove
 (`!(a:int64) n N s.
     read (memory :> bytes(a,n)) s = N /\ 26 <= n
     ==> read (memory :> bytelist(word_add a (word 24),2)) s =
         tls_u16(s2n_sca_iana_gcc13_O2 N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `24`; `2`; `s:armstate`]
         S2N_PRCH_SCA_READ_FIELD) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[S2N_PRCH_SCA_TLS_U16; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH; ARITH] THEN ASM_REWRITE_TAC[num_of_bytelist] THEN
  REWRITE_TAC[s2n_sca_iana_gcc13_O2; s2n_sca_field_gcc13_O2] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_16] THEN
  ABBREV_TAC `x = N DIV 2 EXP (8 * 24)` THEN
  SUBGOAL_THEN `N DIV 2 EXP (8 * 25) = x DIV 256` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[DIV_DIV] THEN
    AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MP_TAC(SPEC `x:num` S2N_PRCH_SCA_MOD16) THEN
  MP_TAC(SPECL [`x MOD 256`; `(x DIV 256) MOD 256`] S2N_PRCH_SCA_B01) THEN
  ANTS_TAC THENL [CONJ_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ARITH_TAC);;

(* the low byte of a 32-bit read                                             *)
let S2N_PRCH_BYTE0_OF_32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s =
     word_subword (read (memory :> bytes32 a) s) (0,8)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_8] THEN
  REWRITE_TAC[S2N_PRCH_SCA_VAL_BYTES; DIV_1; EXP; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBST1_TAC(ARITH_RULE `256 = 2 EXP (8 * 1)`) THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

(* arithmetic facts about the 16-bit counts                                  *)
let S2N_PRCH_VAL_ZX16_32 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_PRCH_VAL_BOUND16 = prove
 (`!x:int16. val x < 65536`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PRCH_BYTES0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

(* the table of the cipher suites lies in the data of the library            *)
let S2N_PRCH_TABLE_BOUNDS = prove
 (`!i. i < 36
       ==> libs2n_data <= SND(EL i s2n_all_cipher_suites_gcc13_O2) /\
           SND(EL i s2n_all_cipher_suites_gcc13_O2) + 104 <=
           libs2n_data + libs2n_data_size`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV);;

(* S_E' and the tail E                                                       *)
let S2N_PRCH_SEG_E_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_te_c_se;;

let s2n_prch_te_J_abs = mk_abs(s2n_prch_td_s, s2n_prch_te_J_body);;

let S2N_PRCH_TE_WIRE_SPLIT =
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [SUBST_ALL_TAC(ASSUME `wire:int64 = word 0`) THEN
    SUBGOAL_THEN `word_subword (csz:int32) (1,16):int16 = word 0` ASSUME_TAC
      THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(word_subword
       (csz:int32) (1,16):int16 = word 0) ==> ~(word 0:int64 = word 0)`)) THEN
      REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; LT]) THEN S2N_PRCH_UNGUARD;
    S2N_PRCH_UNGUARD];;

let S2N_PRCH_SEGE_KEPT_TAC =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2; s2n_sca_wire_gcc13_O2;
    s2n_sca_data_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2;
    s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2]) THEN
  CONV_TAC(DEPTH_CONV (S2N_VAL_WORD_NUMERAL_CONV ORELSEC NUM_RED_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV (S2N_VAL_WORD_NUMERAL_CONV ORELSEC
    NUM_RED_CONV))) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PRCH_SPLIT_CONJS THEN
  REWRITE_TAC[S2N_PRCH_VAL_ZX16_32] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_PRCH_VAL_ZX16_32]) THEN
  ASSUME_TAC(ISPEC `word_subword (csz:int32) (1,16):int16`
    S2N_PRCH_VAL_BOUND16) THEN
  ASSUME_TAC(ISPEC `ncs:int16` S2N_PRCH_VAL_BOUND16) THEN
  S2N_PRCH_TE_WIRE_SPLIT THEN
  SUBST_ALL_TAC(ASSUME `xl:num = 0`) THEN REWRITE_TAC[S2N_PRCH_BYTES0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_PRCH_BYTES0]) THEN
  ASSUME_TAC S2N_PRCH_TABLE_BOUNDS THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC THEN
  S2N_PRCH_ATOM_TAC S2N_PRCH_SEG_E_KEEPS s2n_prch_te_vars s2n_prch_te_c_se;;

let S2N_PRCH_SEG_E' = prove(S2N_PRCH_SEG_E'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_te_pse;
                                   mk_abs(s2n_prch_td_s,snd(dest_abs
                                     s2n_prch_te_qse)); s2n_prch_te_c_se;
                                     s2n_prch_te_J_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_SEGE_KEPT_TAC;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_te_vars S2N_PRCH_SEG_E) THEN
        ASM_REWRITE_TAC[])]);;

let s2n_prch_te_ilist th = map s2n_prch_te_sub (S2N_PRCH_ILIST th);;

let S2N_PRCH_TAIL_E = prove(S2N_PRCH_TAIL_E_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TE_EX S2N_PRCH_SEG_E' (s2n_prch_te_ilist
    S2N_PRCH_SEG_E') 1 THEN
  S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TE_EX S2N_PRCH_TAIL_D (s2n_prch_te_ilist
    S2N_PRCH_TAIL_D) 2 THEN
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Tail F, from 0x5172c: the call of s2n_conn_find_name_matching_certs.      *)
(* ------------------------------------------------------------------------- *)

(* the tail F: from 0x5172c, the call of s2n_conn_find_name_matching_certs   *)
(* (for a connection without server name, where it does nothing)             *)
let (s2n_prch_vF,s2n_prch_pureF,s2n_prch_preF,s2n_prch_postF,s2n_prch_frameF) =
  s2n_prch_stmt_parts
  S2N_CONN_FIND_NAME_MATCHING_CERTS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* the ghosts of the flags and the exists/wildcard match bytes of the callee *)
(* are those of the preconditions of the chain (flg, fex, fwc)               *)
let s2n_prch_tf_vf n = find (fun v -> fst(dest_var v) = n) s2n_prch_vF;;

let s2n_prch_tf_vt n = find (fun v -> fst(dest_var v) = n) s2n_prch_te_vars_T;;

let s2n_prch_tf_ren t = vsubst [s2n_prch_tf_vt "flg", s2n_prch_tf_vf "w0";
  s2n_prch_tf_vt "fex", s2n_prch_tf_vf "e0";
                       s2n_prch_tf_vt "fwc", s2n_prch_tf_vf "wc0"] t;;

let s2n_prch_tf_new_vars =
  filter (fun v -> not(mem v s2n_prch_te_vars_T) &&
                   not(mem (fst(dest_var v))
                       ["returnaddress"; "w0"; "e0"; "wc0"])) s2n_prch_vF;;

let s2n_prch_tf_vars = s2n_prch_te_vars_T @ s2n_prch_tf_new_vars;;

let (_,s2n_prch_pcsF) = s2n_prch_pre_conjuncts s2n_prch_preF;;

(* the segment S_F                                                           *)
let s2n_prch_tf_psf_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x5172c) /\
  read SP s = stackpointer /\
  read X19 s = conn`;;

let s2n_prch_tf_callee_atoms = map s2n_prch_tf_ren (snd (List.fold_left (fun
  (k,acc) a -> (k+1, if k >= 5 then acc @ [a] else acc)) (0,[])
  s2n_prch_pcsF));;

let s2n_prch_tf_psf = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_tf_psf_text @ s2n_prch_tf_callee_atoms));;

let s2n_prch_tf_qsf =
 `\s. read PC s = word(pc + 0x51738) /\ read SP s = stackpointer /\
      read X19 s = conn`;;

let s2n_prch_tf_c_sf =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880)]`;;

let s2n_prch_tf_pure_extra = conjuncts
 `HD (sn:byte list) = word 0 /\ ~(conn:int64 = word 0) /\
  4880 <= val(stackpointer:int64) /\ val stackpointer + 64 <= 2 EXP 64`;;

let s2n_prch_tf_pure_sf = s2n_prch_td_dedup (map s2n_prch_tf_ren (conjuncts
  s2n_prch_pureF) @ s2n_prch_tf_pure_extra);;

let S2N_PRCH_SEG_F_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_tf_psf; s2n_prch_tf_qsf; s2n_prch_tf_c_sf]) in
    list_mk_forall(s2n_prch_tf_vars, mk_imp(list_mk_conj s2n_prch_tf_pure_sf,
      ens)) in
  fun () -> t;;

(* the segment F, its framed version and the tail F                          *)
let S2N_PRCH_TF_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_TF_CALLEE_THM =
  S2N_CONN_FIND_NAME_MATCHING_CERTS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PRCH_TF_ILIST = map (fun v -> match fst(dest_var v) with
    "returnaddress" -> `read X30 s:int64` | "stackpointer" -> `read SP s:int64`
  | "w0" -> s2n_prch_tf_vt "flg" | "e0" -> s2n_prch_tf_vt "fex" | "wc0" ->
    s2n_prch_tf_vt "fwc" | _ -> v) s2n_prch_vF;;

let S2N_PRCH_SEG_F = prove(S2N_PRCH_SEG_F_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_UNGUARD THEN
  ARM_STEPS_TAC S2N_PRCH_TF_EX (1--2) THEN
  SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TF_EX,
    S2N_PRCH_TF_CALLEE_THM) S2N_PRCH_TF_ILIST 3 THEN
  S2N_PRCH_VALS THEN ARM_STEPS_TAC S2N_PRCH_TF_EX [4] THEN
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC[]);;

(* the framed segment F and the statement of the tail F                      *)
let S2N_PRCH_RF = `[word_sub stackpointer (word 4880),4880]:(int64#num)list`;;

let s2n_prch_tf_to_RF t = let t' = subst [S2N_PRCH_RF,S2N_PRCH_R208] t in
  if t' = t then failwith "tf_to_RF: no change" else t';;

let s2n_prch_tf_pure_objs =
  map s2n_prch_tf_to_RF [s2n_prch_tdD_p9cfg; el 10 s2n_prch_pureC_l] @
  conjuncts
 `ALL (nonoverlapping (sec:int64,8)) [word_sub stackpointer (word 4880),4880]
   /\
  nonoverlapping (word_add (ocs:int64) (word 24),2) (word_sub stackpointer
    (word 4880),4880) /\
  (~(psk:int64 = word 0)
   ==> nonoverlapping (word_add psk (word 56),4) (word_sub stackpointer (word
     4880),4880)) /\
  (~(wire:int64 = word 0)
   ==> nonoverlapping (wire,(val (word_subword (csz:int32) (1,16):int16) + 1) *
     2)
                      (word_sub stackpointer (word 4880),4880))`;;

let s2n_prch_te_pre_atoms = s2n_prch_td_dedup (conjuncts s2n_prch_te_psd_text @
  s2n_prch_te_J);;

let s2n_prch_tf_J = map s2n_prch_te_sub (filter (fun t ->
  not(s2n_prch_te_is_reg t)) s2n_prch_te_pre_atoms);;

let s2n_prch_tf_pure_all = s2n_prch_td_dedup (s2n_prch_te_pure_T @
  s2n_prch_tf_pure_sf @ s2n_prch_tf_pure_objs);;

let s2n_prch_tf_J_body = list_mk_conj s2n_prch_tf_J;;

let s2n_prch_tf_pre' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tf_psf), s2n_prch_tf_J_body));;

let s2n_prch_tf_qsf' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tf_qsf), s2n_prch_tf_J_body));;

let S2N_PRCH_SEG_F'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_tf_pre'; s2n_prch_tf_qsf'; s2n_prch_tf_c_sf]) in
    list_mk_forall(s2n_prch_tf_vars, mk_imp(list_mk_conj s2n_prch_tf_pure_all,
      ens)) in
  fun () -> t;;

let s2n_prch_tf_c_f =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(word_add conn (word 1416),24);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_TAIL_F_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_tf_pre'; s2n_prch_te_sub s2n_prch_td_qD; s2n_prch_tf_c_f]) in
    list_mk_forall(s2n_prch_tf_vars, mk_imp(list_mk_conj s2n_prch_tf_pure_all,
      ens)) in
  fun () -> t;;

(* an atom of an empty region: read (bytes(a,0)) s' = v with the same atom   *)
(* at s among the assumptions (the value v is 0 there)                       *)
let S2N_PRCH_ZERO_ATOM =
  W(fun (asl,w) ->
    let l = lhand w and v = rand w in
    let c = rand(rator l) in
    let n = match rand c with
        Comb(Const("bytes",_), p) -> snd(dest_pair p)
      | _ -> failwith "S2N_PCH_ZERO_ATOM" in
    if n <> `0` then failwith "S2N_PCH_ZERO_ATOM" else
    let th = find (fun th -> match concl th with
        Comb(Comb(Const("=",_),l1),v1) ->
          v1 = v && is_comb l1 && rand(rator l1) = c
        | _ -> false) (map snd asl) in
    MP_TAC th THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
    DISCH_TAC THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
    FIRST_ASSUM ACCEPT_TAC);;

let S2N_PRCH_ATOM_TAC keeps vars0 frame =
  FIRST [S2N_PRCH_ZERO_ATOM; S2N_PRCH_ATOM_TAC keeps vars0 frame];;

(* the generic tactic for the preservation of the facts J by a frame: after  *)
(* the preparation of the context, each atom of J(s') is kept                *)
let S2N_PRCH_WIRE_SPLIT =
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [SUBST_ALL_TAC(ASSUME `wire:int64 = word 0`) THEN
    SUBGOAL_THEN `word_subword (csz:int32) (1,16):int16 = word 0` ASSUME_TAC
      THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(word_subword
       (csz:int32) (1,16):int16 = word 0) ==> ~(word 0:int64 = word 0)`)) THEN
      REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; LT]) THEN S2N_PRCH_UNGUARD;
    S2N_PRCH_UNGUARD];;

let S2N_PRCH_KEPT_PREP =
  REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2; s2n_sca_wire_gcc13_O2;
    s2n_sca_data_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2;
    s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2]) THEN
  CONV_TAC(DEPTH_CONV (S2N_VAL_WORD_NUMERAL_CONV ORELSEC NUM_RED_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV (S2N_VAL_WORD_NUMERAL_CONV ORELSEC
    NUM_RED_CONV))) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PRCH_SPLIT_CONJS THEN
  REWRITE_TAC[S2N_PRCH_VAL_ZX16_32] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_PRCH_VAL_ZX16_32]) THEN
  ASSUME_TAC(ISPEC `word_subword (csz:int32) (1,16):int16`
    S2N_PRCH_VAL_BOUND16) THEN
  ASSUME_TAC(ISPEC `ncs:int16` S2N_PRCH_VAL_BOUND16) THEN
  S2N_PRCH_WIRE_SPLIT THEN
  ASSUME_TAC S2N_PRCH_TABLE_BOUNDS THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC;;

(* the tactic that proves !s s'. J s /\ C s s' ==> J s' from the pure facts  *)
(* in one conjunction among the assumptions                                  *)
let S2N_PRCH_KEPT_TAC keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_PRCH_KEPT_PREP THEN
  S2N_PRCH_ATOM_TAC keeps vars frame;;

let S2N_PRCH_KEPT_TAC' pre keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN pre THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_PRCH_KEPT_PREP THEN
  S2N_PRCH_ATOM_TAC keeps vars frame;;

(* S_F' and the tail F                                                       *)
let S2N_PRCH_SEG_F_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_tf_c_sf;;

let s2n_prch_tf_J_abs = mk_abs(s2n_prch_td_s, s2n_prch_tf_J_body);;

let S2N_PRCH_SEG_F' = prove(S2N_PRCH_SEG_F'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_tf_psf;
                                   s2n_prch_tf_qsf; s2n_prch_tf_c_sf;
                                     s2n_prch_tf_J_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_KEPT_TAC S2N_PRCH_SEG_F_KEEPS s2n_prch_tf_vars s2n_prch_tf_c_sf;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_tf_vars S2N_PRCH_SEG_F) THEN
        ASM_REWRITE_TAC[])]);;

let S2N_PRCH_TAIL_F = prove(S2N_PRCH_TAIL_F_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TF_EX S2N_PRCH_SEG_F' (S2N_PRCH_ILIST
    S2N_PRCH_SEG_F') 1 THEN
  S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TF_EX S2N_PRCH_TAIL_E (s2n_prch_te_ilist
    S2N_PRCH_TAIL_E) 2 THEN
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Tail G, from 0x51704: the minimum version of the policy, the alert, and   *)
(* QUIC.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* the tail G: from 0x51704, the check of the minimum version of the policy  *)
(* against the version of the client (an alert and an error), and QUIC       *)
let s2n_prch_tf_pre_atoms = s2n_prch_td_dedup (s2n_prch_flatten_pre []
  (snd(dest_abs s2n_prch_tf_pre')));;

let s2n_prch_tg_J = filter (fun t -> not(s2n_prch_te_is_reg t))
  s2n_prch_tf_pre_atoms;;

let s2n_prch_tg_vars = s2n_prch_tf_vars @ [`minb:byte`];;

let s2n_prch_tg_polp = `(if (override:int64) = word 0 then (cpolicy:int64) else
  override)`;;

let s2n_prch_tg_new_text =
 `read X0 s = word_zx (cv1:byte):int64 /\
  read (memory :> bytes64 (word_add stackpointer (word 48))) s =
  (if (override:int64) = word 0 then (cpolicy:int64) else override) /\
  read (memory :> bytes8
         (if (override:int64) = word 0 then (cpolicy:int64) else override))
       s = (minb:byte)`;;

let s2n_prch_tg_regs_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x51704) /\
  read SP s = stackpointer /\
  read X19 s = conn`;;

(* the atoms that the segment uses (all in the precondition of the tail F)   *)
let s2n_prch_tg_used_idx = [1;4;7;25;26;31;32;33;34;39;41;65];;

let s2n_prch_tg_used = map (fun k -> el k s2n_prch_tg_J) s2n_prch_tg_used_idx;;

let s2n_prch_tg_psg = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_tg_regs_text @ conjuncts s2n_prch_tg_new_text @ s2n_prch_tg_used));;

let s2n_prch_tg_quic = `s2n_prch_quic_gcc13_O2 (flg:int32) (config:int64)
  (fflags:byte)`;;

let s2n_prch_tg_cond_q = subst [s2n_prch_tg_quic,`QUIC:bool`] `(QUIC /\ val
  (a_v:byte) <= 33)`;;

let s2n_prch_tg_err_post errs =
  subst [errs,`ERRS:bool`]
 `read PC s = returnaddress /\ read SP s = word_add stackpointer (word 64) /\
  read X30 s = returnaddress /\ read X19 s = x19_init /\
  read X20 s = x20_init /\ read X29 s = x29_init /\
  read X0 s = word 0xffffffff /\ ERRS`;;

let s2n_prch_tg_errno =
 `read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
  word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED`;;

let s2n_prch_tg_ok_post =
  subst [s2n_prch_tg_cond_q,`CQ:bool`]
 `(~CQ /\ read PC s = word(pc + 0x5172c) /\ read SP s = stackpointer /\
   read X19 s = conn)`;;

let s2n_prch_tg_qsg_err = subst [s2n_prch_tg_cond_q,`CQ:bool`]
  (mk_conj(`CQ:bool`, s2n_prch_tg_err_post s2n_prch_tg_errno));;

let s2n_prch_tg_qsg = mk_abs(s2n_prch_td_s, mk_disj(s2n_prch_tg_ok_post,
  s2n_prch_tg_qsg_err));;

let s2n_prch_tg_c_sg =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_prch_tg_pure_new = [`~(val (cv1:byte) < val (minb:byte))`];;

let s2n_prch_tg_pure_all = s2n_prch_tf_pure_all @
  [`nonoverlapping (word_add (ocs:int64) (word 24),2)
    (tlsb:int64,libs2n_tls_size)`];;

let S2N_PRCH_SEG_G_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_tg_psg; s2n_prch_tg_qsg; s2n_prch_tg_c_sg]) in
    list_mk_forall(s2n_prch_tg_vars, mk_imp(list_mk_conj (s2n_prch_tg_pure_all
      @ s2n_prch_tg_pure_new), ens)) in
  fun () -> t;;

let s2n_prch_tg_J_body = list_mk_conj s2n_prch_tg_J;;

let s2n_prch_tg_pre' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tg_psg), s2n_prch_tg_J_body));;

let s2n_prch_tg_qsg' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tg_qsg), s2n_prch_tg_J_body));;

let S2N_PRCH_SEG_G'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_tg_pre'; s2n_prch_tg_qsg'; s2n_prch_tg_c_sg]) in
    list_mk_forall(s2n_prch_tg_vars, mk_imp(list_mk_conj (s2n_prch_tg_pure_all
      @ s2n_prch_tg_pure_new), ens)) in
  fun () -> t;;

(* the tail G                                                                *)
let s2n_prch_tg_pre = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_tg_regs_text @ conjuncts s2n_prch_tg_new_text @ s2n_prch_tg_J));;

let s2n_prch_tg_errbody = s2n_prch_tg_err_post s2n_prch_tg_errno;;

let s2n_prch_tg_qg_body =
  let qf = snd(dest_abs (s2n_prch_te_sub s2n_prch_td_qD)) in
  subst [s2n_prch_tg_errbody,`ERR:bool`; s2n_prch_tg_cond_q,`CQ:bool`;
    qf,`QF:bool`]
 `if val (cv1:byte) < val (minb:byte) then (ERR:bool)
  else if (CQ:bool) then ERR else (QF:bool)`;;

let s2n_prch_tg_qg = mk_abs(s2n_prch_td_s, s2n_prch_tg_qg_body);;

let s2n_prch_tg_c_g =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(word_add conn (word 1416),24);
             memory :> bytes(word_add conn (word 1857),1);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_TAIL_G_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_tg_pre; s2n_prch_tg_qg; s2n_prch_tg_c_g]) in
    list_mk_forall(s2n_prch_tg_vars, mk_imp(list_mk_conj s2n_prch_tg_pure_all,
      ens)) in
  fun () -> t;;

let S2N_PRCH_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_PRCH_VAL_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_PRCH_BHI =
  [S2N_PRCH_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
    ARITH;
   S2N_WORD_HI_LEMMA; S2N_PRCH_VAL_ZX8];;

let S2N_PRCH_PC_SIMP ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_SIMP_TAC ths THEN DISCH_TAC);;

let S2N_PRCH_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

(* the segment G: the proof                                                  *)
let S2N_PRCH_TG_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_TG_QUIC_THM =
  S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PRCH_TG_SUBS =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_PRCH_TG_EX [`pc:num`; `read X30
     s`] k);
   layout "s2n_connection_is_quic_enabled",
   (fun k ->
     let sv = mk_var("s" ^ string_of_int(k - 1),`:armstate`) in
     (let th = SPECL [`conn:int64`; sv] S2N_PRCH_BYTE0_OF_32 in
      SUBGOAL_THEN (concl th) ASSUME_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TG_EX, S2N_PRCH_TG_QUIC_THM)
      [`conn:int64`; `word_subword (flg:int32) (0,8):byte`; `config:int64`;
       `fflags:byte`; `pc:num`; `read X30 s`] k);
   0x5172c, (fun k -> S2N_FINAL_TAC THEN
     ASM_REWRITE_TAC[s2n_prch_quic_gcc13_O2])];;

let S2N_PRCH_TG_RUN = S2N_RUN_TAC (S2N_PRCH_TG_EX, S2N_PRCH_TG_SUBS);;

let S2N_PRCH_TG_CONTRACTS =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun u -> u = `tls_get_addr_contract`)) (concl th) &&
       not(is_forall(concl th)) && not(is_imp(concl th))
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

let S2N_PRCH_TG_START =
  S2N_PRCH_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PRCH_VALS THEN S2N_PRCH_TG_CONTRACTS;;

let S2N_PRCH_TG_END = S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[s2n_prch_quic_gcc13_O2];;

let S2N_PRCH_TG_QUIC_CASE = `bit 2 (word_subword (flg:int32) (0,8):byte) \/ bit
  1 (fflags:byte)`;;

let S2N_PRCH_TG_HI = GSYM NOT_LE :: S2N_PRCH_HI33 :: S2N_PRCH_BHI;;

let S2N_PRCH_SEG_G = prove(S2N_PRCH_SEG_G_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_TG_START THEN
  ARM_STEPS_TAC S2N_PRCH_TG_EX (1--5) THEN S2N_PRCH_PC_SIMP S2N_PRCH_BHI THEN
  ASM_CASES_TAC S2N_PRCH_TG_QUIC_CASE THENL
   [S2N_PRCH_TG_RUN THEN
    ASM_CASES_TAC `val (a_v:byte) <= 33` THENL
     [S2N_PRCH_PC_SIMP S2N_PRCH_TG_HI THEN S2N_PRCH_TG_RUN THEN
       S2N_PRCH_TG_END;
      S2N_PRCH_PC_SIMP S2N_PRCH_TG_HI THEN S2N_PRCH_TG_RUN];
    S2N_PRCH_TG_RUN]);;

let S2N_PRCH_SEG_G_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_tg_c_sg;;

let s2n_prch_tg_J_abs = mk_abs(s2n_prch_td_s, s2n_prch_tg_J_body);;

let s2n_prch_tg_J_abs = mk_abs(s2n_prch_td_s, s2n_prch_tg_J_body);;

let S2N_PRCH_SEG_G' = prove(S2N_PRCH_SEG_G'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_tg_psg;
                                   s2n_prch_tg_qsg; s2n_prch_tg_c_sg;
                                     s2n_prch_tg_J_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_KEPT_TAC S2N_PRCH_SEG_G_KEEPS s2n_prch_tg_vars s2n_prch_tg_c_sg;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_tg_vars S2N_PRCH_SEG_G) THEN
        ASM_REWRITE_TAC[])]);;

(* tail G, the case of the alert: the minimum version of the policy is above *)
(* the version of the client                                                 *)
let S2N_PRCH_TG_ALERT_THM =
  S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_prch_tg_alert_term = `word(s2n_sca_field_gcc13_O2 (c2:num) 945
  1):byte`;;

let s2n_prch_tg_c2_atom = `read (memory :> bytes (word_add conn (word
  912),3368)) s = (c2:num)`;;

let s2n_prch_tg_byte_fact sv =
  subst [sv,`s:armstate`] `read (memory :> bytes8 (word_add conn (word 1857)))
    s = word(s2n_sca_field_gcc13_O2 (c2:num) 945 1):byte`;;

let s2n_prch_tg_byte_lemma =
  let th = CONJUNCT1 S2N_PRCH_SCA_READ_WORDS in
  fun sv ->
    let th1 = ISPECL [`word_add conn (word 912):int64`; `3368`; `c2:num`;
      `945`; sv] th in
    let th2 = MP th1 (CONJ (ASSUME (subst [sv,`s:armstate`] `read (memory :>
      bytes (word_add conn (word 912),3368)) s = (c2:num)`))
                           (EQT_ELIM(NUM_REDUCE_CONV `945 + 1 <= 3368`))) in
    CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th2);;

let S2N_PRCH_TGA_SUBS =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_PRCH_TG_EX [`pc:num`; `read X30
     s`] k);
   layout "s2n_queue_reader_unsupported_protocol_version_alert",
   (fun k ->
     let sv = mk_var("s" ^ string_of_int(k - 1),`:armstate`) in
     SUBGOAL_THEN (s2n_prch_tg_byte_fact sv) ASSUME_TAC THENL
      [MP_TAC (s2n_prch_tg_byte_lemma sv) THEN ASM_REWRITE_TAC[] THEN
       DISCH_THEN(fun th -> ACCEPT_TAC th) ORELSE ALL_TAC;
       ALL_TAC] THEN
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TG_EX,
        S2N_PRCH_TG_ALERT_THM)
      [`conn:int64`; s2n_prch_tg_alert_term; `pc:num`; `read X30 s`; `read SP
        s`;
       `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)];;

let S2N_PRCH_TGA_RUN = S2N_RUN_TAC (S2N_PRCH_TG_EX, S2N_PRCH_TGA_SUBS);;

(* drop the facts about the old state that the case does not need            *)
let s2n_prch_tg_drop_keep =
  map (fun a -> vsubst [`s0:armstate`,`s:armstate`] a)
    (conjuncts s2n_prch_tg_new_text @ s2n_prch_tg_used @
      [s2n_prch_tg_c2_atom]);;

let S2N_PRCH_TG_DROP =
  W(fun (asl,_) ->
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if can (find_term ((=) `s0:armstate`)) c && not(s2n_prch_te_is_reg c) &&
         not(can (find_term (fun u -> is_const u && fst(dest_const u) =
           "MAYCHANGE")) c) &&
         not(mem c s2n_prch_tg_drop_keep)
      then UNDISCH_THEN c (K ALL_TAC) else ALL_TAC) asl);;

let S2N_PRCH_TGA_START =
  S2N_PRCH_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN S2N_PRCH_TG_DROP THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_VALS THEN S2N_PRCH_TG_CONTRACTS;;

let S2N_PRCH_TG_FIN = S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[s2n_prch_quic_gcc13_O2];;

let S2N_PRCH_TAIL_G = prove(S2N_PRCH_TAIL_G_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ASM_CASES_TAC `val (cv1:byte) < val (minb:byte)` THENL
   [S2N_PRCH_TGA_START THEN ARM_STEPS_TAC S2N_PRCH_TG_EX (1--5) THEN
    S2N_PRCH_PC_SIMP S2N_PRCH_BHI THEN S2N_PRCH_TGA_RUN THEN S2N_PRCH_TG_FIN;
    ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
    SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    S2N_CONTRACT_SIM_TAC S2N_PRCH_TG_EX S2N_PRCH_SEG_G' (S2N_PRCH_ILIST
      S2N_PRCH_SEG_G') 1
    THENL
     [S2N_PRCH_UNGUARD THEN
      S2N_CONTRACT_SIM_TAC S2N_PRCH_TG_EX S2N_PRCH_TAIL_F (S2N_PRCH_ILIST
        S2N_PRCH_TAIL_F) 2
      THEN S2N_PRCH_TG_FIN;
      S2N_PRCH_TG_FIN]]);;
(* ------------------------------------------------------------------------- *)
(* The tail G' of G with the parts of the connection that the code from      *)
(* 0x51704 leaves as they are (s2n_prch_pieces_gcc13_O2). The frame of G     *)
(* writes in the connection only the first word, the 8 bytes at 904, the 24  *)
(* bytes at 1416 and the byte at 1857, so that the region of c1 (900 bytes   *)
(* at conn + 4) and the rest of the region of c2 (3368 bytes at conn + 912)  *)
(* keep the contents that the atoms of the precondition give, on every path  *)
(* to the return: the frame invariance of the pieces. The postcondition of   *)
(* G' has them after the registers, in the case that follows the checks of   *)
(* the version and of QUIC.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PRCH_PIECES_OF = prove
 (`!(conn:int64) (c1:num) (c2:num) (s:armstate).
     read (memory :> bytes (word_add conn (word 4),900)) s = c1 /\
     read (memory :> bytes (word_add conn (word 912),3368)) s = c2
     ==> s2n_prch_pieces_gcc13_O2 conn c1 c2 s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_prch_pieces_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`word_add conn (word 912):int64`; `3368`; `c2:num`;
                 `0`; `504`; `s:armstate`] S2N_PRCH_SCA_READ_FIELD) THEN
  MP_TAC(ISPECL [`word_add conn (word 912):int64`; `3368`; `c2:num`;
                 `528`; `417`; `s:armstate`] S2N_PRCH_SCA_READ_FIELD) THEN
  MP_TAC(ISPECL [`word_add conn (word 912):int64`; `3368`; `c2:num`;
                 `946`; `2422`; `s:armstate`] S2N_PRCH_SCA_READ_FIELD) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let s2n_prch_tg_pcs =
 `s2n_prch_pieces_gcc13_O2 (conn:int64) (c1:num) (c2:num) (s:armstate)`;;

let s2n_prch_tg_qg_body' =
  let qf = snd(dest_abs (s2n_prch_te_sub s2n_prch_td_qD)) in
  let (qa,qb) = dest_conj qf in
  let qf' = mk_conj(qa, mk_conj(s2n_prch_tg_pcs, qb)) in
  subst [s2n_prch_tg_errbody,`ERR:bool`; s2n_prch_tg_cond_q,`CQ:bool`;
    qf',`QF:bool`]
 `if val (cv1:byte) < val (minb:byte) then (ERR:bool)
  else if (CQ:bool) then ERR else (QF:bool)`;;

let s2n_prch_tg_qg' = mk_abs(s2n_prch_td_s, s2n_prch_tg_qg_body');;

let S2N_PRCH_TAIL_G'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_tg_pre; s2n_prch_tg_qg'; s2n_prch_tg_c_g]) in
    list_mk_forall(s2n_prch_tg_vars, mk_imp(list_mk_conj s2n_prch_tg_pure_all,
      ens)) in
  fun () -> t;;

let s2n_prch_tg_Jp = mk_abs(s2n_prch_td_s, s2n_prch_tg_pcs);;

let s2n_prch_tg_Pj =
  mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs s2n_prch_tg_pre),
                                s2n_prch_tg_pcs));;

let s2n_prch_tg_Qj =
  mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs s2n_prch_tg_qg),
                                s2n_prch_tg_pcs));;

let S2N_PRCH_TG_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_tg_c_g;;

let S2N_PRCH_TG_KEPT_TAC keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[s2n_prch_pieces_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN S2N_PRCH_ATOM_TAC keeps vars frame;;

let S2N_PRCH_TAIL_G' = prove(S2N_PRCH_TAIL_G'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  EXISTS_TAC s2n_prch_tg_Pj THEN EXISTS_TAC s2n_prch_tg_Qj THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_PRCH_PIECES_OF THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    ASM_CASES_TAC `val (cv1:byte) < val (minb:byte)` THEN ASM_REWRITE_TAC[]
    THEN ASM_CASES_TAC s2n_prch_tg_cond_q THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_tg_pre; s2n_prch_tg_qg; s2n_prch_tg_c_g; s2n_prch_tg_Jp]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_TG_KEPT_TAC S2N_PRCH_TG_KEEPS s2n_prch_tg_vars s2n_prch_tg_c_g;
    FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MP (SPECL s2n_prch_tg_vars S2N_PRCH_TAIL_G) th))]);;

(* ------------------------------------------------------------------------- *)
(* Contents of regions after writes (splices), and facts about their parts.  *)
(* ------------------------------------------------------------------------- *)

let s2n_prch_valid_gcc13_O2 = new_recursive_definition list_RECURSION
 `(!k0 n. s2n_prch_valid_gcc13_O2 k0 n ([]:(num#num#num)list) <=> k0 <= n) /\
  (!k0 n w rest. s2n_prch_valid_gcc13_O2 k0 n (CONS (w:num#num#num) rest) <=>
     k0 <= FST w /\ s2n_prch_valid_gcc13_O2 (FST w + FST(SND w)) n rest)`;;

let s2n_prch_ok_gcc13_O2 = new_recursive_definition list_RECURSION
 `(!a c m k0 n. s2n_prch_ok_gcc13_O2 (a:int64) (c:num) (m:int64->byte) k0 n
       ([]:(num#num#num)list) <=>
     read (bytes(word_add a (word k0),n - k0)) m =
     (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (n - k0))) /\
  (!a c m k0 n w rest. s2n_prch_ok_gcc13_O2 (a:int64) (c:num) (m:int64->byte)
       k0 n (CONS (w:num#num#num) rest) <=>
     read (bytes(word_add a (word k0),FST w - k0)) m =
       (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (FST w - k0)) /\
     read (bytes(word_add a (word (FST w)),FST(SND w))) m =
       (SND(SND w)) MOD 2 EXP (8 * FST(SND w)) /\
     s2n_prch_ok_gcc13_O2 a c m (FST w + FST(SND w)) n rest)`;;

let S2N_PRCH_VALID_LE = prove
 (`!ws k0 n. s2n_prch_valid_gcc13_O2 k0 n ws ==> k0 <= n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_prch_valid_gcc13_O2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`FST(h:num#num#num) + FST(SND h)`; `n:num`])
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_ARITH_TAC);;

let S2N_PRCH_SPLICE_THM = prove
 (`!(ws:(num#num#num)list) (a:int64) (c:num) (m:int64->byte) k0 n.
     s2n_prch_valid_gcc13_O2 k0 n ws /\ s2n_prch_ok_gcc13_O2 a c m k0 n ws
     ==> read (bytes(word_add a (word k0),n - k0)) m =
         s2n_prch_splice_gcc13_O2 c k0 n ws`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_prch_valid_gcc13_O2; s2n_prch_ok_gcc13_O2;
              s2n_prch_splice_gcc13_O2] THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `c:num`; `m:int64->byte`; `k0:num`; `n:num`]
    THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `c:num`; `m:int64->byte`;
    `FST(h:num#num#num) + FST(SND h)`; `n:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_PRCH_VALID_LE) THEN DISCH_TAC THEN
  MAP_EVERY ABBREV_TAC [`k = FST(h:num#num#num)`; `l =
    FST(SND(h:num#num#num))`;
                        `v = SND(SND(h:num#num#num))`] THEN
  SUBGOAL_THEN `n - k0 = (k - k0) + (l + (n - (k + l)))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  SUBGOAL_THEN `word_add (word_add (a:int64) (word k0)) (word (k - k0)) =
                word_add a (word k)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_add (a:int64) (word k)) (word l) =
                word_add a (word (k + l))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_PRCH_SPLICE_STATE = prove
 (`!(ws:(num#num#num)list) (a:int64) (c:num) n (s:armstate).
     s2n_prch_valid_gcc13_O2 0 n ws /\
     s2n_prch_ok_gcc13_O2 a c (read memory s) 0 n ws
     ==> read (memory :> bytes(a,n)) s = s2n_prch_splice_gcc13_O2 c 0 n ws`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ws:(num#num#num)list`; `a:int64`; `c:num`;
                `read memory (s:armstate):int64->byte`; `0`; `n:num`]
         S2N_PRCH_SPLICE_THM) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; SUB_0; READ_COMPONENT_COMPOSE]);;

(* normalization of the forms that the unfolding of valid and ok leaves      *)
let S2N_PRCH_OK_NORM =
  REWRITE_TAC[s2n_prch_valid_gcc13_O2; s2n_prch_ok_gcc13_O2; FST; SND;
              GSYM READ_COMPONENT_COMPOSE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              WORD_ADD_0; SUB_0; DIV_1; EXP; MULT_CLAUSES; ADD_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV ORELSEC
    NUM_MULT_CONV));;

(* facts about the parts of a region from its contents                       *)
let S2N_PRCH_NORM_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0;
               s2n_sca_field_gcc13_O2; DIV_1; EXP; MULT_CLAUSES; ADD_CLAUSES]
                 THENC
  DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV ORELSEC NUM_MULT_CONV);;

(* the fact read (bytes(a+k,m)) sv = (c DIV 2^(8k)) MOD 2^(8m), from the     *)
(* atom read (bytes(a,n)) sv = c among the assumptions                       *)
let S2N_PRCH_REGION_FACT sv a n c k m =
  let atom = list_mk_comb(`read:(armstate,num)component->armstate->num`,
      [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                              (int64->byte,num)component->
                              (armstate,num)component`,`memory`),
               mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                       mk_pair(a, mk_small_numeral n))); sv]) in
  let atom = mk_eq(atom, c) in
  let th = ISPECL [a; mk_small_numeral n; c; mk_small_numeral k;
                   mk_small_numeral m; sv] S2N_PRCH_SCA_READ_FIELD in
  let kmn = EQT_ELIM(NUM_REDUCE_CONV (rand(lhand(concl th)))) in
  let th' = MP th (CONJ (ASSUME atom) kmn) in
  let th'' = CONV_RULE S2N_PRCH_NORM_CONV th' in
  SUBGOAL_THEN (concl th'') ASSUME_TAC THENL [ACCEPT_TAC th''; ALL_TAC];;

let S2N_PRCH_VAL_MOD8 = prove
 (`!b:byte. val b MOD 2 EXP 8 = val b`,
  GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8]);;

(* ------------------------------------------------------------------------- *)
(* Tail H, from 0x516e4: the case of an actual protocol version of at most   *)
(* TLS 1.2 (H_A).                                                            *)
(* ------------------------------------------------------------------------- *)

(* the tail H, the case of an actual version of at most TLS 1.2 (33): from   *)
(* 0x516e4, the version becomes the least of the server's and the client's   *)
let s2n_prch_th_v' = `(if val (sv1:byte) <= val (cv1:byte) then sv1 else
  cv1):byte`;;

let s2n_prch_th_c1' = `s2n_prch_splice_gcc13_O2 (c1:num) 0 900
   [(159,1,val (if val (sv1:byte) <= val (cv1:byte) then sv1 else cv1))]`;;

let s2n_prch_th_sub_a t = vsubst [s2n_prch_th_v',`a_v:byte`;
  s2n_prch_th_c1',`c1:num`] t;;

let s2n_prch_th_c1_atom = `read (memory :> bytes (word_add conn (word 4),900))
  s = (c1:num)`;;

let s2n_prch_th_c2_atom = `read (memory :> bytes (word_add conn (word
  912),3368)) s = (c2:num)`;;

let s2n_prch_th_av_atom = `read (memory :> bytes8 (word_add conn (word 163))) s
  = (a_v:byte)`;;

let s2n_prch_th_J_core = filter (fun t -> t <> s2n_prch_th_c1_atom && t <>
  s2n_prch_th_av_atom) s2n_prch_tg_J;;

let s2n_prch_th_av0_atom = `read (memory :> bytes8 (word_add conn (word 163)))
  s = (av0:byte)`;;

let s2n_prch_th_vars_a = filter (fun v -> v <> `a_v:byte`) s2n_prch_tg_vars @
  [`av0:byte`];;

let s2n_prch_th_regs_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x516e4) /\
  read SP s = stackpointer /\
  read X19 s = conn`;;

let s2n_prch_th_new_atoms = tl (conjuncts s2n_prch_tg_new_text);;

(* N2, N3                                                                    *)
let s2n_prch_th_J_a = map s2n_prch_th_sub_a s2n_prch_th_J_core @
  [s2n_prch_th_av0_atom; s2n_prch_th_c1_atom];;

let s2n_prch_th_psh_a_atoms = [s2n_prch_th_av0_atom; el 39 s2n_prch_tg_J; el 40
  s2n_prch_tg_J; s2n_prch_th_c1_atom];;

let s2n_prch_th_psh_a = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_th_regs_text @ s2n_prch_th_psh_a_atoms));;

let s2n_prch_th_qsh_a =
 `\s. read PC s = word(pc + 0x51704) /\ read SP s = stackpointer /\
      read X19 s = conn /\ read X0 s = word_zx (cv1:byte):int64 /\
      read (memory :> bytes8 (word_add conn (word 163))) s =
      (if val (sv1:byte) <= val (cv1:byte) then sv1 else cv1) /\
      read (memory :> bytes (word_add conn (word 4),900)) s =
      s2n_prch_splice_gcc13_O2 (c1:num) 0 900
        [(159,1,val (if val (sv1:byte) <= val (cv1:byte) then sv1 else
          cv1))]`;;

let s2n_prch_th_c_sh_a =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(word_add conn (word 163),1)]`;;

let s2n_prch_th_pure_a = (map s2n_prch_th_sub_a s2n_prch_tg_pure_all) @
  [`nonoverlapping (word_add (ocs:int64) (word 24),2)
    (conn:int64,s2n_connection_size)`;
   `val (av0:byte) <= 33`];;

let S2N_PRCH_SEG_H_A_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_th_psh_a; s2n_prch_th_qsh_a; s2n_prch_th_c_sh_a]) in
    list_mk_forall(s2n_prch_th_vars_a, mk_imp(list_mk_conj s2n_prch_th_pure_a,
      ens)) in
  fun () -> t;;

let s2n_prch_th_J_a_body = list_mk_conj s2n_prch_th_J_a;;

let s2n_prch_th_pre_a = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_th_regs_text @ s2n_prch_th_new_atoms @ s2n_prch_th_J_a));;

let s2n_prch_th_pre_a' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_th_psh_a), list_mk_conj (s2n_prch_th_new_atoms @ s2n_prch_th_J_core
  |> map s2n_prch_th_sub_a)));;

let S2N_PRCH_TH_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_TH_START = S2N_PRCH_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_PRCH_VALS;;

let s2n_prch_th_a4 = `word_add conn (word 4):int64`;;

let S2N_PRCH_TH_C1_FACTS =
  S2N_PRCH_REGION_FACT `s0:armstate` s2n_prch_th_a4 900 `c1:num` 0 159 THEN
  S2N_PRCH_REGION_FACT `s0:armstate` s2n_prch_th_a4 900 `c1:num` 160 740;;

let S2N_PRCH_TH_FIN_A =
  SUBGOAL_THEN `read (memory :> bytes8 (word_add conn (word 163))) s8 =
                (if val (sv1:byte) <= val (cv1:byte) then sv1 else cv1)`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC (COND_ID :: NOT_LT :: S2N_PRCH_BHI);
    ALL_TAC] THEN
  (* remove the fact in the form that the simulation computed *)
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c &&
       lhand c = `read (memory :> bytes8 (word_add conn (word 163))) s8` &&
       rand c <> `(if val (sv1:byte) <= val (cv1:byte) then sv1 else cv1):byte`
    then ALL_TAC else NO_TAC) THEN
  SUBGOAL_THEN `read (memory :> bytes (word_add conn (word 163),1)) s8 =
                val (if val (sv1:byte) <= val (cv1:byte) then sv1 else cv1)`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM (CONJUNCT1 S2N_PRCH_SCA_VAL_BYTES)] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_FINAL_TAC THEN
  CONJ_TAC THENL
   [SIMP_TAC (COND_ID :: NOT_LT :: S2N_PRCH_BHI);
    MATCH_MP_TAC S2N_PRCH_SPLICE_STATE THEN S2N_PRCH_OK_NORM THEN
    REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           ASM_REWRITE_TAC[S2N_PRCH_VAL_MOD8]]];;

let S2N_PRCH_SEG_H_A = prove(S2N_PRCH_SEG_H_A_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_TH_START THEN
  S2N_PRCH_TH_C1_FACTS THEN
  ARM_STEPS_TAC S2N_PRCH_TH_EX (1--3) THEN
  S2N_PRCH_PC_SIMP (GSYM NOT_LE :: S2N_PRCH_HI33 :: S2N_PRCH_BHI) THEN
  ARM_STEPS_TAC S2N_PRCH_TH_EX (4--8) THEN S2N_PRCH_TH_FIN_A);;

(* S_H_A' and the tail H_A                                                   *)
let s2n_prch_th_Jk_atoms = map s2n_prch_th_sub_a (s2n_prch_th_new_atoms @
  s2n_prch_th_J_core);;

let s2n_prch_th_Jk_body = list_mk_conj s2n_prch_th_Jk_atoms;;

let s2n_prch_th_pre_a' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_th_psh_a), s2n_prch_th_Jk_body));;

let s2n_prch_th_qsh_a' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_th_qsh_a), s2n_prch_th_Jk_body));;

let S2N_PRCH_SEG_H_A'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_th_pre_a'; s2n_prch_th_qsh_a'; s2n_prch_th_c_sh_a]) in
    list_mk_forall(s2n_prch_th_vars_a, mk_imp(list_mk_conj s2n_prch_th_pure_a,
      ens)) in
  fun () -> t;;

let s2n_prch_th_pre_Ta = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_th_regs_text @ s2n_prch_th_new_atoms @ s2n_prch_th_J_a));;

let s2n_prch_th_qg_a = mk_abs(s2n_prch_td_s, s2n_prch_th_sub_a (snd(dest_abs
  s2n_prch_tg_qg')));;

let s2n_prch_th_c_h_a =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 163),1);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(word_add conn (word 1416),24);
             memory :> bytes(word_add conn (word 1857),1);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_TAIL_H_A_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_th_pre_Ta; s2n_prch_th_qg_a; s2n_prch_th_c_h_a]) in
    list_mk_forall(s2n_prch_th_vars_a, mk_imp(list_mk_conj s2n_prch_th_pure_a,
      ens)) in
  fun () -> t;;

let S2N_PRCH_SEG_H_A_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_th_c_sh_a;;

let s2n_prch_th_Jk_abs = mk_abs(s2n_prch_td_s, s2n_prch_th_Jk_body);;

let S2N_PRCH_SEG_H_A' = prove(S2N_PRCH_SEG_H_A'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_th_psh_a;
                                   s2n_prch_th_qsh_a; s2n_prch_th_c_sh_a;
                                     s2n_prch_th_Jk_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_KEPT_TAC S2N_PRCH_SEG_H_A_KEEPS s2n_prch_th_vars_a
     s2n_prch_th_c_sh_a;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_th_vars_a S2N_PRCH_SEG_H_A) THEN
        ASM_REWRITE_TAC[])]);;

let s2n_prch_th_ilist_G =
  map (fun v -> match fst(dest_var v) with
        "a_v" -> s2n_prch_th_v'
      | "c1" -> s2n_prch_th_c1'
      | _ -> v) (S2N_PRCH_ILIST S2N_PRCH_TAIL_G');;

let S2N_PRCH_TAIL_H_A = prove(S2N_PRCH_TAIL_H_A_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TH_EX S2N_PRCH_SEG_H_A' (S2N_PRCH_ILIST
    S2N_PRCH_SEG_H_A') 1 THEN
  S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TH_EX S2N_PRCH_TAIL_G' s2n_prch_th_ilist_G 2
    THEN
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC[s2n_prch_quic_gcc13_O2]);;
(* ------------------------------------------------------------------------- *)
(* Tail H, the case of an actual protocol version above TLS 1.2 (H_B): the   *)
(* call of s2n_extensions_server_key_share_select.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_PRCH_VAL_MOD64 = prove
 (`!x:int64. val x MOD 2 EXP 64 = val x`,
  GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64]);;

let S2N_PRCH_VAL_MOD32 = prove
 (`!x:int32. val x MOD 2 EXP 32 = val x`,
  GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32]);;

let S2N_PRCH_GK_MOD = prove
 (`!(g:int64) (k:int64). (val g + 2 EXP 64 * val k) MOD 2 EXP 128 = val g + 2
   EXP 64 * val k`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `g:int64` VAL_BOUND) THEN MP_TAC(ISPEC `k:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

let S2N_PRCH_BYTES16_EQ = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes(a,16)) s =
     val(read (memory :> bytes64 a) s) +
     2 EXP 64 * val(read (memory :> bytes64 (word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `16 = 8 + 8` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; S2N_PRCH_SCA_VAL_BYTES] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PRCH_VB_GSYM = map GSYM (CONJUNCTS S2N_PRCH_SCA_VAL_BYTES);;

let S2N_PRCH_BYTES16_EQ_N = CONV_RULE(DEPTH_CONV NUM_RED_CONV)
  S2N_PRCH_BYTES16_EQ;;

let S2N_PRCH_GK_MOD_N = CONV_RULE(DEPTH_CONV NUM_RED_CONV) S2N_PRCH_GK_MOD;;

let S2N_PRCH_GK_MOD3 = prove
 (`!(g:int64) (k:int64).
     (val g + 18446744073709551616 * val k) MOD 2 EXP 128 =
     val g + 18446744073709551616 * val k`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `g:int64` VAL_BOUND) THEN MP_TAC(ISPEC `k:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* the tail H, the case of an actual version above TLS 1.2: the call of      *)
(* s2n_extensions_server_key_share_select                                    *)
let (s2n_prch_vK,s2n_prch_pureK,s2n_prch_preK,s2n_prch_postK,s2n_prch_frameK) =
  s2n_prch_stmt_parts
S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let (_,s2n_prch_pcsK) = s2n_prch_pre_conjuncts s2n_prch_preK;;

let s2n_prch_thb_known = [`~(conn:int64 = word 0)`; `~(config:int64 = word 0)`;
                 `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)`];;

let s2n_prch_thb_katoms_raw = s2n_prch_flatten_pre s2n_prch_thb_known (el 5
  s2n_prch_pcsK);;

(* select's names -> the chain's names                                       *)
let s2n_prch_thb_polp = `(if (override:int64) = word 0 then (cpolicy:int64)
  else override)`;;

let s2n_prch_thb_ren_pairs =
  [`av0:byte`,`actual:byte`; `cv1:byte`,`cv:byte`; `sv1:byte`,`sv:byte`;
   `htype2:int32`,`htype:int32`; s2n_prch_thb_polp,`pol:int64`;
   `d0:int16`,`c0:int16`; `d1:int16`,`c1:int16`; `d2:int16`,`c2:int16`;
   `d3:int16`,`c3:int16`];;

let s2n_prch_thb_ren t = vsubst s2n_prch_thb_ren_pairs t;;

let s2n_prch_thb_katoms = map s2n_prch_thb_ren s2n_prch_thb_katoms_raw;;

(* the new variables: those of the callee not in the chain, renamed          *)
let s2n_prch_thb_new_vars =
  let chain_names = map (fun v -> fst(dest_var v)) s2n_prch_tg_vars in
  let skip = ["conn";"config";"override";"cpolicy";"pol";"actual";"mode";"cv";
    "sv";
              "htype";"pc";"returnaddress";"stackpointer";"tga";"tlsb";"ea";
                "el";"ev"] in
  filter (fun v -> not(mem (fst(dest_var v)) skip)) (map (fun v ->
      match fst(dest_var v) with
        "c0" -> `d0:int16` | "c1" -> `d1:int16` | "c2" -> `d2:int16` | "c3" ->
          `d3:int16`
      | _ -> v) s2n_prch_vK);;

let s2n_prch_thb_vars = s2n_prch_th_vars_a @ s2n_prch_thb_new_vars;;

let s2n_prch_thb_curve' = `(if (kd:num) = 1 \/ kd = 2 then word 0 else if kd =
  3 then (cc:int64)
                   else if kd = 4 then (x2:int64) else (sc:int64)):int64`;;

let s2n_prch_thb_group' = `(if (kd:num) = 1 then (ckg:int64) else if kd = 3 \/
  kd = 4 then word 0 else (skg:int64)):int64`;;

let s2n_prch_thb_kem' = `(if (kd:num) = 1 then (ckm:int64) else if kd = 3 then
  word 0 else (skm:int64)):int64`;;

let s2n_prch_thb_kemc' = `(if (kd:num) = 1 then (ckc:int64) else if kd = 3 then
  word 0 else (scv:int64)):int64`;;

let s2n_prch_thb_hrr = `~((kd:num) = 0 \/ kd = 1 \/ kd = 3)`;;

let s2n_prch_thb_htype' = subst [s2n_prch_thb_hrr,`HRR:bool`] `(if (HRR:bool)
  then word_or (htype2:int32) (word 16) else htype2):int32`;;

let s2n_prch_thb_sm' = subst [s2n_prch_thb_hrr,`HRR:bool`] `(if (HRR:bool) then
  word 2 else (sm:int32)):int32`;;

let s2n_prch_thb_eds' = subst [s2n_prch_thb_hrr,`HRR:bool`] `(if (HRR:bool)
  then (if (eds:int32) = word 1 then word 4 else eds) else eds):int32`;;

let s2n_prch_thb_c1' =
  subst [s2n_prch_thb_curve',`CURVE:int64`; s2n_prch_thb_group',`GROUP:int64`;
    s2n_prch_thb_kem',`KEM:int64`; s2n_prch_thb_kemc',`KEMC:int64`]
 `s2n_prch_splice_gcc13_O2 (c1:num) 0 900
   [(596,8,val (CURVE:int64));
    (660,16,val (GROUP:int64) + 2 EXP 64 * val (KEM:int64));
    (748,8,val (KEMC:int64))]`;;

let s2n_prch_thb_c2' =
  subst [s2n_prch_thb_htype',`HTYPE:int32`; s2n_prch_thb_sm',`SM:int32`;
    s2n_prch_thb_eds',`EDS:int32`]
 `s2n_prch_splice_gcc13_O2 (c2:num) 0 3368
   [(1116,4,val (HTYPE:int32)); (1148,4,val (SM:int32)); (3208,4,val
     (EDS:int32))]`;;

let s2n_prch_thb_sub t = vsubst [`av0:byte`,`a_v:byte`;
  s2n_prch_thb_htype',`htype2:int32`;
                        s2n_prch_thb_c1',`c1:num`; s2n_prch_thb_c2',`c2:num`]
                          t;;

let s2n_prch_thb_ren_av t = vsubst [`av0:byte`,`a_v:byte`] t;;

(* the pure facts                                                            *)
let s2n_prch_thb_objs_list = `[word_sub (stackpointer:int64) (word 4880),4880;
  (tlsb:int64),libs2n_tls_size;
  (conn:int64),s2n_connection_size]:(int64#num)list`;;

let s2n_prch_thb_pure_new = conjuncts
 (subst [s2n_prch_thb_objs_list,`OBJS:(int64#num)list`]
 `~(gp:int64 = word 0)
   ==> ALL (nonoverlapping (gp,s2n_supported_group_preferences_size))
     (OBJS:(int64#num)list) /\
       ALL (nonoverlapping (ids:int64,2 * val (cnt:byte))) OBJS /\
       ALL (nonoverlapping (p0:int64,2)) OBJS /\ ALL (nonoverlapping
         (p1:int64,2)) OBJS /\
       ALL (nonoverlapping (p2:int64,2)) OBJS /\ ALL (nonoverlapping
         (p3:int64,2)) OBJS /\
       ALL (nonoverlapping (cc:int64,2)) OBJS`);;

let s2n_prch_thb_eq i v = s2n_prch_thb_ren (mk_eq(rand(el i (conjuncts
  s2n_prch_pureK)), v));;

let s2n_prch_thb_kd_eq = s2n_prch_thb_eq 8 `kd:num`;;

let s2n_prch_thb_x2_eq = s2n_prch_thb_eq 9 `x2:int64`;;

let s2n_prch_thb_pure_b =
  (map s2n_prch_thb_sub s2n_prch_tg_pure_all) @
  [`nonoverlapping (word_add (ocs:int64) (word 24),2)
    (conn:int64,s2n_connection_size)`;
   `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0)`;
   `33 < val (av0:byte)`; s2n_prch_thb_kd_eq; s2n_prch_thb_x2_eq] @
     s2n_prch_thb_pure_new;;

let s2n_prch_thb_regs_text = s2n_prch_th_regs_text;;

let s2n_prch_thb_all_atoms =
  s2n_prch_td_dedup (conjuncts s2n_prch_thb_regs_text @ map s2n_prch_thb_ren_av
    (s2n_prch_th_new_atoms @ s2n_prch_th_J_core) @
            [s2n_prch_th_av0_atom; s2n_prch_th_c1_atom] @
              s2n_prch_thb_katoms);;

let s2n_prch_thb_nonreg = filter (fun t -> not(s2n_prch_te_is_reg t))
  s2n_prch_thb_all_atoms;;

let s2n_prch_thb_written =
  [el 6 s2n_prch_thb_katoms; el 7 s2n_prch_thb_katoms; el 8
    s2n_prch_thb_katoms; el 9 s2n_prch_thb_katoms;
   el 10 s2n_prch_thb_katoms; el 11 s2n_prch_thb_katoms; el 12
     s2n_prch_thb_katoms; s2n_prch_th_c1_atom;
   subst [`s:armstate`,`s:armstate`] `read (memory :> bytes (word_add conn
     (word 912),3368)) s = (c2:num)`];;

let s2n_prch_thb_J = filter (fun t -> not(mem t s2n_prch_thb_written))
  s2n_prch_thb_nonreg;;

(* the segment S_H_B                                                         *)
let s2n_prch_thb_psh_atoms =
  s2n_prch_td_dedup ([el 7 s2n_prch_tg_J; el 25 s2n_prch_tg_J; el 26
    s2n_prch_tg_J; el 31 s2n_prch_tg_J; el 32 s2n_prch_tg_J; el 33
    s2n_prch_tg_J;
             el 34 s2n_prch_tg_J] @ s2n_prch_thb_katoms @ [s2n_prch_th_c1_atom;
               s2n_prch_th_c2_atom]);;

let s2n_prch_thb_psh = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_thb_regs_text @ s2n_prch_thb_psh_atoms));;

let s2n_prch_thb_ok_cond = `s2n_prch_sel_ok_gcc13_O2 (sc:int64) (skg:int64)
  (kd:num) (sm:int32)`;;

let s2n_prch_thb_ok_post = subst
  [s2n_prch_thb_ok_cond,`OK:bool`; s2n_prch_thb_curve',`CURVE:int64`;
    s2n_prch_thb_group',`GROUP:int64`;
   s2n_prch_thb_kem',`KEM:int64`; s2n_prch_thb_kemc',`KEMC:int64`;
     s2n_prch_thb_htype',`HTYPE:int32`;
   s2n_prch_thb_sm',`SM:int32`; s2n_prch_thb_eds',`EDS:int32`;
     s2n_prch_thb_c1',`C1:num`; s2n_prch_thb_c2',`C2:num`]
 `(OK:bool) /\ read PC s = word(pc + 0x51704) /\ read SP s = stackpointer /\
  read X19 s = conn /\ read X0 s = word_zx (cv1:byte):int64 /\
  read (memory :> bytes64 (word_add conn (word 600))) s = (CURVE:int64) /\
  read (memory :> bytes64 (word_add conn (word 664))) s = (GROUP:int64) /\
  read (memory :> bytes64 (word_add conn (word 672))) s = (KEM:int64) /\
  read (memory :> bytes64 (word_add conn (word 752))) s = (KEMC:int64) /\
  read (memory :> bytes32 (word_add conn (word 2028))) s = (HTYPE:int32) /\
  read (memory :> bytes32 (word_add conn (word 2060))) s = (SM:int32) /\
  read (memory :> bytes32 (word_add conn (word 4120))) s = (EDS:int32) /\
  read (memory :> bytes (word_add conn (word 4),900)) s = (C1:num) /\
  read (memory :> bytes (word_add conn (word 912),3368)) s = (C2:num)`;;

let s2n_prch_thb_errs =
 `(if ((sc:int64) = word 0) <=> ((skg:int64) = word 0)
   then read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
        word S2N_ERR_INVALID_SUPPORTED_GROUP_STATE
   else if (kd:num) = 0
   then read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
        word S2N_ERR_NULL
   else read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
        word S2N_ERR_SAFETY)`;;

let s2n_prch_thb_err_post = subst [s2n_prch_thb_ok_cond,`OK:bool`;
  s2n_prch_thb_errs,`ERRS:bool`]
 `~(OK:bool) /\ read PC s = returnaddress /\
  read SP s = word_add stackpointer (word 64) /\
  read X30 s = returnaddress /\ read X19 s = x19_init /\
  read X20 s = x20_init /\ read X29 s = x29_init /\
  read X0 s = word 0xffffffff /\ (ERRS:bool)`;;

let s2n_prch_thb_qsh = mk_abs(s2n_prch_td_s, mk_disj(s2n_prch_thb_ok_post,
  s2n_prch_thb_err_post));;

let s2n_prch_thb_c_sh =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144);
             memory :> bytes(word_add conn (word 600),8);
             memory :> bytes(word_add conn (word 664),16);
             memory :> bytes(word_add conn (word 752),8);
             memory :> bytes(word_add conn (word 2028),4);
             memory :> bytes(word_add conn (word 2060),4);
             memory :> bytes(word_add conn (word 4120),4);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_SEG_H_B_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_thb_psh; s2n_prch_thb_qsh; s2n_prch_thb_c_sh]) in
    list_mk_forall(s2n_prch_thb_vars, mk_imp(list_mk_conj s2n_prch_thb_pure_b,
      ens)) in
  fun () -> t;;

let s2n_prch_thb_J_body = list_mk_conj s2n_prch_thb_J;;

let s2n_prch_thb_pre' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_thb_psh), s2n_prch_thb_J_body));;

let s2n_prch_thb_qsh' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_thb_qsh), s2n_prch_thb_J_body));;

let S2N_PRCH_SEG_H_B'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_thb_pre'; s2n_prch_thb_qsh'; s2n_prch_thb_c_sh]) in
    list_mk_forall(s2n_prch_thb_vars, mk_imp(list_mk_conj s2n_prch_thb_pure_b,
      ens)) in
  fun () -> t;;

(* the tail H_B                                                              *)
let s2n_prch_thb_pre_T = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_thb_regs_text @ s2n_prch_thb_nonreg));;

let s2n_prch_thb_post_T =
  let qg = s2n_prch_thb_sub (snd(dest_abs s2n_prch_tg_qg')) in
  mk_abs(s2n_prch_td_s, subst [s2n_prch_thb_ok_cond,`OK:bool`; qg,`QG:bool`;
    s2n_prch_thb_errs,`ERRS:bool`]
   `if (OK:bool) then (QG:bool)
    else read PC s = returnaddress /\
         read SP s = word_add stackpointer (word 64) /\
         read X30 s = returnaddress /\ read X19 s = x19_init /\
         read X20 s = x20_init /\ read X29 s = x29_init /\
         read X0 s = word 0xffffffff /\ (ERRS:bool)`);;

let s2n_prch_thb_c_h =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 600),8);
             memory :> bytes(word_add conn (word 664),16);
             memory :> bytes(word_add conn (word 752),8);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(word_add conn (word 1416),24);
             memory :> bytes(word_add conn (word 1857),1);
             memory :> bytes(word_add conn (word 2028),4);
             memory :> bytes(word_add conn (word 2060),4);
             memory :> bytes(word_add conn (word 4120),4);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_TAIL_H_B_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_thb_pre_T; s2n_prch_thb_post_T; s2n_prch_thb_c_h]) in
    list_mk_forall(s2n_prch_thb_vars, mk_imp(list_mk_conj s2n_prch_thb_pure_b,
      ens)) in
  fun () -> t;;

let S2N_PRCH_THB_SEL_THM =
  S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_prch_thb_sel_ilist =
  map (fun v -> match fst(dest_var v) with
        "pol" -> `pol:int64` | "actual" -> `av0:byte` | "cv" -> `cv1:byte`
      | "sv" -> `sv1:byte` | "htype" -> `htype2:int32`
      | "c0" -> `d0:int16` | "c1" -> `d1:int16` | "c2" -> `d2:int16` | "c3" ->
        `d3:int16`
      | "returnaddress" -> `read X30 s:int64` | "stackpointer" -> `read SP
        s:int64`
      | _ -> v) s2n_prch_vK;;

let S2N_PRCH_THB_C1_FACTS =
  MAP_EVERY (fun (k,m) -> S2N_PRCH_REGION_FACT `s0:armstate` s2n_prch_th_a4 900
    `c1:num` k m)
    [0,596; 604,56; 676,72; 756,144];;

let s2n_prch_th_a912 = `word_add conn (word 912):int64`;;

let S2N_PRCH_THB_C2_FACTS =
  MAP_EVERY (fun (k,m) -> S2N_PRCH_REGION_FACT `s0:armstate` s2n_prch_th_a912
    3368 `c2:num` k m)
    [0,1116; 1120,28; 1152,2056; 3212,156];;

let S2N_PRCH_THB_START = S2N_PRCH_TH_START THEN S2N_PRCH_UNGUARD THEN
  S2N_PRCH_THB_C1_FACTS THEN S2N_PRCH_THB_C2_FACTS;;

let S2N_PRCH_THB_ABBREV =
  ABBREV_TAC `pol:int64 = (if (override:int64) = word 0 then (cpolicy:int64)
    else override)`;;

let S2N_PRCH_THB_RESOLVE ts =
  let ths = map (fun t -> if is_eq t then EQT_INTRO(ASSUME t) else ASSUME t) ts
    in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_cond c ||
       (is_imp c && can (find_term ((=) `kd:num`)) (lhand c) &&
        can (find_term (fun u -> is_var u && fst(dest_var u) = "s6")) c)
    then REWRITE_RULE ths th else th) THEN
  S2N_PRCH_SPLIT_CONJS;;

let S2N_PRCH_THB_FIN_ERR = S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_prch_sel_ok_gcc13_O2] THEN ASM_REWRITE_TAC[ARITH_EQ];;

let S2N_PRCH_THB_SPLICE =
  MATCH_MP_TAC S2N_PRCH_SPLICE_STATE THEN S2N_PRCH_OK_NORM THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC(S2N_PRCH_BYTES16_EQ_N :: S2N_PRCH_VB_GSYM) THEN
         CONV_TAC(TRY_CONV S2N_PRCH_NORM_CONV) THEN
         ASM_REWRITE_TAC[ARITH_EQ; S2N_PRCH_VAL_MOD64; S2N_PRCH_VAL_MOD32;
           S2N_PRCH_GK_MOD_N; S2N_PRCH_GK_MOD3] THEN NO_TAC;
         W(fun (asl,w) ->
           let s = String.concat " " (map String.trim (String.split_on_char
             '\n' (string_of_term w))) in
           Printf.printf "SPLICE UNSOLVED: %s\n%!" (if String.length s > 800
             then String.sub s 0 800 else s);
           NO_TAC)];;

let S2N_PRCH_THB_FIN_OK =
  S2N_FINAL_TAC THEN DISJ1_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [REWRITE_TAC[s2n_prch_sel_ok_gcc13_O2] THEN ASM_REWRITE_TAC[ARITH_EQ]
    THEN NO_TAC;
         SIMP_TAC[S2N_PRCH_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_16;
           DIMINDEX_32; DIMINDEX_64; ARITH] THEN NO_TAC;
         ASM_REWRITE_TAC[ARITH_EQ] THEN NO_TAC;
         S2N_PRCH_THB_SPLICE;
         W(fun (asl,w) ->
           let s = String.concat " " (map String.trim (String.split_on_char
             '\n' (string_of_term w))) in
           Printf.printf "UNSOLVED: %s\n%!" (if String.length s > 1500 then
             String.sub s 0 1500 else s);
           List.iter (fun (_,th) ->
             let t = concl th in
             if can (find_term (fun u -> is_var u && fst(dest_var u) = "skg"))
               t && length(frees t) < 8 then
               Printf.printf "  ASM: %s\n%!" (String.concat " " (map
                 String.trim (String.split_on_char '\n' (string_of_term t)))))
                 asl;
           NO_TAC)];;

let S2N_PRCH_THB_SC = `((sc:int64) = word 0) <=> ((skg:int64) = word 0)`;;

let s2n_prch_thb_av_big = `~(val (av0:byte) <= 33)`;;

let S2N_PRCH_THB_ERR = ARM_STEPS_TAC S2N_PRCH_TH_EX (7--12) THEN
  S2N_PRCH_THB_FIN_ERR;;

let S2N_PRCH_THB_OKX = ARM_STEPS_TAC S2N_PRCH_TH_EX (7--11) THEN
  S2N_PRCH_PC_SIMP (S2N_PRCH_HI33 :: S2N_PRCH_BHI) THEN S2N_PRCH_THB_FIN_OK;;

let S2N_PRCH_THB_AFTER =
  SUBGOAL_THEN s2n_prch_thb_av_big ASSUME_TAC THENL
   [UNDISCH_TAC `33 < val (av0:byte)` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC S2N_PRCH_THB_SC THENL
   [S2N_PRCH_THB_RESOLVE [S2N_PRCH_THB_SC;
     s2n_prch_thb_av_big] THEN S2N_PRCH_THB_ERR;
    ASM_CASES_TAC `kd = 0` THENL
     [S2N_PRCH_THB_RESOLVE [mk_neg S2N_PRCH_THB_SC; `kd = 0`;
       s2n_prch_thb_av_big] THEN S2N_PRCH_THB_ERR;
      ASM_CASES_TAC `kd = 1` THENL
       [S2N_PRCH_THB_RESOLVE [mk_neg S2N_PRCH_THB_SC; `~(kd =
         0)`; `kd = 1`; s2n_prch_thb_av_big] THEN
        S2N_PRCH_THB_OKX;
        ASM_CASES_TAC `kd = 3` THENL
         [S2N_PRCH_THB_RESOLVE [mk_neg S2N_PRCH_THB_SC; `~(kd
           = 0)`; `~(kd = 1)`; `kd = 3`;
                       s2n_prch_thb_av_big] THEN S2N_PRCH_THB_OKX;
          ASM_CASES_TAC `(sm:int32) = word 1` THENL
           [S2N_PRCH_THB_RESOLVE [mk_neg S2N_PRCH_THB_SC;
             `~(kd = 0)`; `~(kd = 1)`; `~(kd = 3)`;
                         `(sm:int32) = word 1`; s2n_prch_thb_av_big] THEN
                           S2N_PRCH_THB_ERR;
            S2N_PRCH_THB_RESOLVE [mk_neg S2N_PRCH_THB_SC;
              `~(kd = 0)`; `~(kd = 1)`; `~(kd = 3)`;
                         `~((sm:int32) = word 1)`; s2n_prch_thb_av_big] THEN
                           S2N_PRCH_THB_OKX]]]]];;

let S2N_PRCH_SEG_H_B = prove(S2N_PRCH_SEG_H_B_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ASM_CASES_TAC `gp:int64 = word 0` THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_THB_ABBREV THEN
  S2N_PRCH_THB_START THEN
  ARM_STEPS_TAC S2N_PRCH_TH_EX (1--3) THEN
  S2N_PRCH_PC_SIMP (S2N_PRCH_HI33 :: S2N_PRCH_BHI) THEN
  ARM_STEPS_TAC S2N_PRCH_TH_EX (4--5) THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TH_EX,
    S2N_PRCH_THB_SEL_THM)
    s2n_prch_thb_sel_ilist 6 THEN
  S2N_PRCH_THB_AFTER);;

(* S_H_B' and the tail H_B                                                   *)
let S2N_PRCH_SEG_H_B_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_thb_c_sh;;

let s2n_prch_thb_J_abs = mk_abs(s2n_prch_td_s, s2n_prch_thb_J_body);;

let S2N_PRCH_SEG_H_B' = prove(S2N_PRCH_SEG_H_B'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_thb_psh;
                                   s2n_prch_thb_qsh; s2n_prch_thb_c_sh;
                                     s2n_prch_thb_J_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_KEPT_TAC S2N_PRCH_SEG_H_B_KEEPS s2n_prch_thb_vars
     s2n_prch_thb_c_sh;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_thb_vars S2N_PRCH_SEG_H_B) THEN
        ASM_REWRITE_TAC[])]);;

let s2n_prch_thb_ilist_G =
  map (fun v -> match fst(dest_var v) with
        "a_v" -> `av0:byte` | "htype2" -> s2n_prch_thb_htype' | "c1" ->
          s2n_prch_thb_c1'
      | "c2" -> s2n_prch_thb_c2' | _ -> v) (S2N_PRCH_ILIST S2N_PRCH_TAIL_G');;

let S2N_PRCH_THB_FIN_T = S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[s2n_prch_quic_gcc13_O2; s2n_prch_sel_ok_gcc13_O2; ARITH_EQ];;

let S2N_PRCH_TAIL_H_B = prove(S2N_PRCH_TAIL_H_B_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ASM_CASES_TAC `gp:int64 = word 0` THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  (SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (S2N_CONTRACT_SIM_TAC S2N_PRCH_TH_EX S2N_PRCH_SEG_H_B' (S2N_PRCH_ILIST
    S2N_PRCH_SEG_H_B') 1
  THENL
   [S2N_PRCH_UNGUARD THEN
    S2N_CONTRACT_SIM_TAC S2N_PRCH_TH_EX S2N_PRCH_TAIL_G' s2n_prch_thb_ilist_G 2
      THEN S2N_PRCH_THB_FIN_T;
    S2N_PRCH_THB_FIN_T]));;

let s2n_prch_thb_ilist_G =
  map (fun v -> match fst(dest_var v) with
        "a_v" -> `av0:byte` | "htype2" -> s2n_prch_thb_htype' | "c1" ->
          s2n_prch_thb_c1'
      | "c2" -> s2n_prch_thb_c2' | _ -> v) (S2N_PRCH_ILIST S2N_PRCH_TAIL_G');;

let S2N_PRCH_THB_FIN_T = S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[s2n_prch_quic_gcc13_O2; s2n_prch_sel_ok_gcc13_O2; ARITH_EQ];;

let S2N_PRCH_TAIL_H_B = prove(S2N_PRCH_TAIL_H_B_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ASM_CASES_TAC `gp:int64 = word 0` THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  (SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (S2N_CONTRACT_SIM_TAC S2N_PRCH_TH_EX S2N_PRCH_SEG_H_B' (S2N_PRCH_ILIST
    S2N_PRCH_SEG_H_B') 1
  THENL
   [S2N_PRCH_UNGUARD THEN
    S2N_CONTRACT_SIM_TAC S2N_PRCH_TH_EX S2N_PRCH_TAIL_G' s2n_prch_thb_ilist_G 2
      THEN S2N_PRCH_THB_FIN_T;
    S2N_PRCH_THB_FIN_T]));;
(* ------------------------------------------------------------------------- *)
(* Tail H from the tails H_A and H_B.                                        *)
(* ------------------------------------------------------------------------- *)

(* the tail H: from 0x516e4, the actual protocol version (a store, or the    *)
(* selection of the key exchange group for TLS 1.3)                          *)
let s2n_prch_thc_ver = `(if val (av0:byte) <= 33 then (if val (sv1:byte) <= val
  (cv1:byte) then sv1 else cv1) else av0):byte`;;

let s2n_prch_thc_htype = subst [s2n_prch_thb_htype',`HB:int32`]
  `(if val (av0:byte) <= 33 then (htype2:int32) else (HB:int32))`;;

let s2n_prch_thc_c1 = subst [s2n_prch_th_c1',`CA:num`;
  s2n_prch_thb_c1',`CB:num`]
  `(if val (av0:byte) <= 33 then (CA:num) else (CB:num))`;;

let s2n_prch_thc_c2 = subst [s2n_prch_thb_c2',`CB:num`]
  `(if val (av0:byte) <= 33 then (c2:num) else (CB:num))`;;

let s2n_prch_thc_sub t = vsubst [s2n_prch_thc_ver,`a_v:byte`;
  s2n_prch_thc_htype,`htype2:int32`;
                        s2n_prch_thc_c1,`c1:num`; s2n_prch_thc_c2,`c2:num`] t;;

let s2n_prch_thc_sub_a t = vsubst [s2n_prch_thc_ver,`a_v:byte`] t;;

let s2n_prch_thc_gt = `33 < val (av0:byte)`;;

let s2n_prch_thc_select_idx = [7;8;9;10;11;12;13;14;15;16;18;19];;

let s2n_prch_thc_guarded = map (fun k -> mk_imp(s2n_prch_thc_gt, el k
  s2n_prch_thb_katoms)) s2n_prch_thc_select_idx;;

let s2n_prch_thc_common = filter (fun t -> not(mem t (map (fun k -> el k
  s2n_prch_thb_katoms) s2n_prch_thc_select_idx)))
                       s2n_prch_thb_katoms;;

let s2n_prch_thc_atoms =
  s2n_prch_td_dedup (conjuncts s2n_prch_thb_regs_text @ map s2n_prch_thc_sub_a
    (s2n_prch_th_new_atoms @ s2n_prch_th_J_core) @
            [s2n_prch_th_av0_atom; s2n_prch_th_c1_atom] @ s2n_prch_thc_common @
              s2n_prch_thc_guarded);;

let s2n_prch_thc_pure =
  (map s2n_prch_thc_sub s2n_prch_tg_pure_all) @
  [`nonoverlapping (word_add (ocs:int64) (word 24),2)
    (conn:int64,s2n_connection_size)`;
   `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0)`] @
  map (fun t -> mk_imp(s2n_prch_thc_gt,t)) (s2n_prch_thb_kd_eq ::
    s2n_prch_thb_x2_eq :: s2n_prch_thb_pure_new);;

let s2n_prch_thc_post =
  let qa = snd(dest_abs s2n_prch_th_qg_a) and qb = snd(dest_abs
    s2n_prch_thb_post_T) in
  mk_abs(s2n_prch_td_s, subst [qa,`QA:bool`; qb,`QB:bool`]
    `if val (av0:byte) <= 33 then (QA:bool) else (QB:bool)`);;

let s2n_prch_thc_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 163),1);
             memory :> bytes(word_add conn (word 600),8);
             memory :> bytes(word_add conn (word 664),16);
             memory :> bytes(word_add conn (word 752),8);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(word_add conn (word 1416),24);
             memory :> bytes(word_add conn (word 1857),1);
             memory :> bytes(word_add conn (word 2028),4);
             memory :> bytes(word_add conn (word 2060),4);
             memory :> bytes(word_add conn (word 4120),4);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_prch_thc_pre = mk_abs(s2n_prch_td_s, list_mk_conj s2n_prch_thc_atoms);;

let S2N_PRCH_TAIL_H_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
      s2n_prch_thc_pre; s2n_prch_thc_post; s2n_prch_thc_c]) in
    list_mk_forall(s2n_prch_thb_vars, mk_imp(list_mk_conj s2n_prch_thc_pure,
      ens)) in
  fun () -> t;;

(* the proof of the tail H from the tails H_A and H_B                        *)
let s2n_prch_thc_prepost =
  INST [`arm:armstate->armstate->bool`,`step:armstate->armstate->bool`]
   (INST_TYPE [`:armstate`,`:A`] ENSURES_PREPOSTCONDITION_THM);;

let S2N_PRCH_THC_CASE th vars rules =
  let sp = SPECL vars th in
  let (pure_a, ens) = dest_imp (concl sp) in
  let (_,[arm;pre_a;post_a;frame_a]) = strip_comb ens in
  let rwr = rules in
  RULE_ASSUM_TAC(fun a ->
    if exists (fun r -> concl a = concl r) rwr then a else REWRITE_RULE rwr a)
      THEN
  (SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
    [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  MP_TAC sp THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC
    THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame_a THEN CONJ_TAC
    THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC;
    MP_TAC(SPECL [pre_a; s2n_prch_thc_pre; frame_a; post_a; s2n_prch_thc_post]
      s2n_prch_thc_prepost) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC(fun a ->
          if exists (fun r -> concl a = concl r) rwr then a
          else REWRITE_RULE rwr a) THEN
        REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               W(fun (asl,w) ->
                 let s = String.concat " " (map String.trim
                   (String.split_on_char '\n' (string_of_term w))) in
                 Printf.printf "PRE UNMATCHED: %s\n%!" (if String.length s >
                   600 then String.sub s 0 600 else s);
                 NO_TAC)];
        GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_REWRITE_TAC rwr;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC]];;

let s2n_prch_thc_case_a = `val (av0:byte) <= 33`;;

let s2n_prch_thc_case_b = `~(val (av0:byte) <= 33)`;;

let S2N_PRCH_TAIL_H = prove(S2N_PRCH_TAIL_H_STMT_FN(),
  REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_PRCH_UNGUARD THEN
  ASM_CASES_TAC s2n_prch_thc_case_a THENL
   [S2N_PRCH_THC_CASE S2N_PRCH_TAIL_H_A s2n_prch_th_vars_a [ASSUME
     s2n_prch_thc_case_a];
    SUBGOAL_THEN s2n_prch_thc_gt ASSUME_TAC THENL
     [UNDISCH_TAC s2n_prch_thc_case_b THEN ARITH_TAC; ALL_TAC] THEN
    S2N_PRCH_THC_CASE S2N_PRCH_TAIL_H_B s2n_prch_thb_vars [ASSUME
      s2n_prch_thc_case_b; ASSUME s2n_prch_thc_gt]]);;
(* ------------------------------------------------------------------------- *)
(* Tail I, from 0x516cc: the store of the curve and the processing of the    *)
(* extensions of the ClientHello.                                            *)
(* ------------------------------------------------------------------------- *)

(* fields of a region, in terms of s2n_elp_bytes                             *)
let S2N_PRCH_SCA_ELP = prove
 (`!n k m. s2n_sca_field_gcc13_O2 n k m = s2n_elp_bytes_gcc13_O2 n k m`,
  REWRITE_TAC[s2n_sca_field_gcc13_O2; s2n_elp_bytes_gcc13_O2]);;

let S2N_PRCH_FIELDS =
  let th = S2N_PRCH_SCA_READ_WORDS in
  let [t8;t32;t64] = CONJUNCTS th in
  let f t = REWRITE_RULE[S2N_PRCH_SCA_ELP] t in
  let t16 = prove
   (`!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 2 <= n
      ==> read (memory :> bytes16(word_add a (word k))) s =
          word(s2n_elp_bytes_gcc13_O2 N k 2)`,
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
    REWRITE_TAC[S2N_PRCH_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM S2N_PRCH_SCA_ELP] THEN
    MATCH_MP_TAC S2N_PRCH_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  (f t8, t16, f t32, f t64);;

let (S2N_PRCH_F8, S2N_PRCH_F16, S2N_PRCH_F32, S2N_PRCH_F64) = S2N_PRCH_FIELDS;;

let S2N_PRCH_FR = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM S2N_PRCH_SCA_ELP] THEN
  MATCH_MP_TAC S2N_PRCH_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

(* the byte list of a region                                                 *)
let S2N_PRCH_FL = prove
 (`!(a:int64) n N k m s (l:byte list).
     read (memory :> bytes(a,n)) s = N /\ k + m <= n /\
     LENGTH l = m /\ num_of_bytelist l = s2n_elp_bytes_gcc13_O2 N k m
     ==> read (memory :> bytelist(word_add a (word k),m)) s = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `k:num`; `m:num`; `s:armstate`]
         S2N_PRCH_FR) THEN ASM_REWRITE_TAC[]);;

let S2N_PRCH_VAL_ADD_SMALL = prove
 (`!(a:int64) k. val a + k < 2 EXP 64 ==> val (word_add a (word k)) = val a +
   k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* split an atom: A /\ B, G ==> A (guards kept), !t. P ==> A /\ B            *)
let rec s2n_prch_ti_split t =
  if is_conj t then s2n_prch_ti_split (lhand t) @ s2n_prch_ti_split (rand t)
  else if is_imp t then
    let (g,b) = dest_imp t in
    map (fun x -> mk_imp(g,x)) (s2n_prch_ti_split b)
  else if is_forall t then
    let (v,b) = dest_forall t in
    map (fun x -> mk_forall(v,x)) (s2n_prch_ti_split b)
  else [t];;

let s2n_prch_ti_mentions_conn t =
  can (find_term (fun u -> u = `conn:int64`)) t;;

let s2n_prch_thc_flat = s2n_prch_td_dedup (List.concat (map s2n_prch_ti_split
  s2n_prch_thc_atoms));;

let s2n_prch_ti_conn_atoms = filter (fun t -> not(s2n_prch_te_is_reg t) &&
  s2n_prch_ti_mentions_conn t) s2n_prch_thc_flat;;

let s2n_prch_ti_other_atoms = filter (fun t -> not(s2n_prch_te_is_reg t) &&
  not(s2n_prch_ti_mentions_conn t)) s2n_prch_thc_flat;;

let (s2n_prch_vE,s2n_prch_pureE,s2n_prch_preE,s2n_prch_postE,s2n_prch_frameE) =
  s2n_prch_stmt_parts
  S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let s2n_prch_ti_chain_names = map (fun v -> fst(dest_var v))
  s2n_prch_thb_vars;;

let s2n_prch_ti_elp_names = map (fun v -> fst(dest_var v)) s2n_prch_vE;;

(* the tail I: from 0x516cc, the store of the curve and the processing of    *)
(* the extensions of the ClientHello (s2n_extension_list_process)            *)
let s2n_prch_ti_evar v = find (fun x -> fst(dest_var x) = v) s2n_prch_vE;;

let s2n_prch_ti_rn =
  map (fun (a,nn) -> let x = s2n_prch_ti_evar a in (mk_var(nn,type_of x), x))
    ["b","eb"; "d","ed"; "err","eerr"];;

let s2n_prch_ti_ren t = vsubst s2n_prch_ti_rn t;;

let s2n_prch_ti_cc_call = `s2n_prch_splice_gcc13_O2 (cci:num) 0 4280
  [(600,8,val (curve0:int64))]`;;

let s2n_prch_ti_parsed = `word_add (conn:int64) (word 2808)`;;

let s2n_prch_ti_pt = subst [s2n_prch_ti_cc_call,`CCC:num`]
  `s2n_elp_bytes_gcc13_O2 (CCC:num) 2808 704`;;

let s2n_prch_ti_inst t =
  vsubst [`word 0:int32`, s2n_prch_ti_evar "list_type"; s2n_prch_ti_parsed,
    s2n_prch_ti_evar "parsed";
          `true`, s2n_prch_ti_evar "ins"; s2n_prch_ti_cc_call, s2n_prch_ti_evar
            "cc"; s2n_prch_ti_pt, s2n_prch_ti_evar "pt"]
    (s2n_prch_ti_ren t);;

let s2n_prch_ti_elp_new_vars =
  let skip = ["list_type";"conn";"parsed";"ins";"cc";"pt";"pc";"returnaddress";
              "stackpointer";"tga";"mmf";"tlsb";"ea";"el";"ev"] in
  map (fun v -> try fst(find (fun (nn,oo) -> oo = v) s2n_prch_ti_rn) with
    Failure _ -> v)
    (filter (fun v -> not(mem (fst(dest_var v)) skip)) s2n_prch_vE);;

let s2n_prch_ti_vars = s2n_prch_thb_vars @ [`curve0:int64`; `cci:num`;
  `ccp:num`] @ s2n_prch_ti_elp_new_vars;;

let s2n_prch_ti_cdef = s2n_prch_ti_inst `s2n_elp_conn_gcc13_O2 ins iana resp
  minv wo wl cw' mw' cc pt n`;;

let s2n_prch_ti_cprime = `ccp:num`;;

let s2n_prch_ti_err_term = s2n_prch_ti_inst `s2n_elp_error_gcc13_O2 ins iana
  resp minv recvf mfn wo wl b cw' err mb mw' merr cc pt n`;;

let (_,s2n_prch_pcsE) = s2n_prch_pre_conjuncts s2n_prch_preE;;

let s2n_prch_ti_elp_atoms_raw = map s2n_prch_ti_inst (map (fun k -> el k
  s2n_prch_pcsE) [7;8;11;12;13;14;15;16]);;

let s2n_prch_ti_pureE_raw = map s2n_prch_ti_inst (conjuncts s2n_prch_pureE);;

(* a variant of S2N_SUBROUTINE_SIM_TAC that normalizes the callee theorem    *)
(* (the arithmetic on the numerals that the arguments leave)                 *)
let s2n_prch_ti_conv =
  TRY_CONV(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THENC
  TRY_CONV(REWRITE_CONV[MULT_CLAUSES; ADD_CLAUSES; IMP_CLAUSES;
                        ARITH_RULE `0 < 10 <=> T`; ARITH_RULE `10 <= 0 <=> F`;
                          COND_CLAUSES]) THENC
  TRY_CONV(DEPTH_CONV NUM_ADD_CONV);;

let s2n_prch_ti_elp_atoms = map (fun t -> rhs(concl(s2n_prch_ti_conv t)))
  s2n_prch_ti_elp_atoms_raw;;

let s2n_prch_ti_pureE = map (fun t -> rhs(concl(s2n_prch_ti_conv t)))
  s2n_prch_ti_pureE_raw;;

(* equations tying the connection ghosts of the tail H to the connection     *)
(* bytes cp after the processing of the extensions                           *)
let s2n_prch_ti_word g n = mk_comb(mk_const("word",[hd(snd(dest_type(type_of
  g))),`:N`]), n);;

let s2n_prch_ti_comp_len t =
  (* the component of read (memory :> C) s : (kind, address, length) *)
  let c = rand(rator t) in
  let x = rand c in
  match x with
    Comb(Const(k,_), a) when mem k ["bytes8";"bytes16";"bytes32";"bytes64"] ->
      (k, a, (match k with "bytes8" -> 1 | "bytes16" -> 2 | "bytes32" -> 4 | _
        -> 8))
  | Comb(Const("bytes",_), p) -> let (a,n) = dest_pair p in ("bytes", a,
    dest_small_numeral n)
  | Comb(Const("bytelist",_), p) -> let (a,n) = dest_pair p in ("bytelist", a,
    dest_small_numeral n)
  | _ -> failwith "ti_comp_len";;

let s2n_prch_ti_off a =
  if a = `conn:int64` then `0` else
  match a with
    Comb(Comb(Const("word_add",_), c), Comb(Const("word",_), e)) when c =
      `conn:int64` -> e
  | _ -> failwith "ti_off";;

let s2n_prch_ti_ebytes cp e l =
  mk_comb(mk_comb(mk_comb(`s2n_elp_bytes_gcc13_O2`,cp),e),mk_small_numeral l);;

let s2n_prch_ti_leaf cp t =
  if is_comb t && (try fst(dest_const(rator(rator t))) =
    "s2n_sig_scheme_list_gcc13_O2" with _ -> false)
  then failwith "sig" else
  let (l,r) = dest_eq t in
  let (k,a,len) = s2n_prch_ti_comp_len l in
  let e = s2n_prch_ti_off a in
  match k with
    "bytes" -> mk_eq(s2n_prch_ti_ebytes cp e len, r)
  | "bytelist" -> mk_conj(mk_eq(mk_comb(`LENGTH:byte list->num`,r),
    mk_small_numeral len),
                          mk_eq(mk_comb(`num_of_bytelist`,r),
                            s2n_prch_ti_ebytes cp e len))
  | _ -> mk_eq(s2n_prch_ti_word r (s2n_prch_ti_ebytes cp e len), r);;

let rec s2n_prch_ti_eq cp bvs t =
  if is_forall t then let (v,b) = dest_forall t in mk_forall(v, s2n_prch_ti_eq
    cp (v::bvs) b)
  else if is_imp t then
    let (g,b) = dest_imp t in
    let e = s2n_prch_ti_eq cp bvs b in
    if exists (fun v -> free_in v g) bvs then mk_imp(g,e) else e
  else s2n_prch_ti_leaf cp t;;

let s2n_prch_ti_sig_atom = find (fun t -> can (find_term (fun u -> is_const u
  && fst(dest_const u) = "s2n_sig_scheme_list_gcc13_O2")) t)
  s2n_prch_ti_conn_atoms;;

let s2n_prch_ti_eqs =
  s2n_prch_td_dedup (map (s2n_prch_ti_eq s2n_prch_ti_cprime []) (filter (fun t
    -> t <> s2n_prch_ti_sig_atom) s2n_prch_ti_conn_atoms)) @
  map (subst [s2n_prch_ti_cprime,`CPRIME:num`])
  [`s2n_elp_bytes_gcc13_O2 (CPRIME:num) 1412 1 = LENGTH (a_ss:int16 list)`;
   `!i. i < LENGTH (a_ss:int16 list) ==>
        word(s2n_elp_bytes_gcc13_O2 (CPRIME:num) (1156 + 2 * i) 2) = EL i
          a_ss`];;

let s2n_prch_ti_eqs = s2n_prch_ti_eqs @ [mk_eq(s2n_prch_ti_cdef,
  s2n_prch_ti_cprime)];;

(* the segments S_I0 (the store of the curve and the arguments of the call)  *)
(* and S_I1 (the call) of the tail I, and the tail                           *)
let s2n_prch_ti_regs0_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x516cc) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read X1 s = (curve0:int64) /\
  read (memory :> bytes(conn,4280)) s = (cci:num)`;;

let s2n_prch_ti_regs1_text = subst [s2n_prch_ti_cc_call,`CCC:num`]
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x516dc) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read X0 s = word 0 /\
  read X1 s = conn /\
  read X2 s = word_add conn (word 2808) /\
  read (memory :> bytes(conn,4280)) s = (CCC:num)`;;

let s2n_prch_ti_errs_post =
  subst [s2n_prch_ti_err_term,`EE:num option`]
 `read PC s = returnaddress /\ read SP s = word_add stackpointer (word 64) /\
  read X30 s = returnaddress /\ read X19 s = x19_init /\
  read X20 s = x20_init /\ read X29 s = x29_init /\
  read X0 s = word 0xffffffff /\
  read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
  word(s2n_elp_code_gcc13_O2 (EE:num option))`;;

let s2n_prch_ti_noerr = mk_eq(s2n_prch_ti_err_term, `NONE:num option`);;

let s2n_prch_ti_saved = [el 31 s2n_prch_tg_J; el 32 s2n_prch_tg_J; el 33
  s2n_prch_tg_J; el 34 s2n_prch_tg_J];;

(* S_I0                                                                      *)
let s2n_prch_ti_psi0 = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_ti_regs0_text));;

let s2n_prch_ti_qsi0 = subst [s2n_prch_ti_cc_call,`CCC:num`]
 `\s. read PC s = word(pc + 0x516dc) /\ read SP s = stackpointer /\
      read X19 s = conn /\ read X0 s = word 0 /\ read X1 s = conn /\
      read X2 s = word_add conn (word 2808) /\
      read (memory :> bytes(conn,4280)) s = (CCC:num)`;;

let s2n_prch_ti_c_si0 =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(word_add conn (word 600),8)]`;;

(* S_I1                                                                      *)
let s2n_prch_ti_psi1_atoms = s2n_prch_ti_elp_atoms @ s2n_prch_ti_saved;;

let s2n_prch_ti_psi1 = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_ti_regs1_text @ s2n_prch_ti_psi1_atoms));;

let s2n_prch_ti_qsi1 = mk_abs(s2n_prch_td_s, mk_disj(
  list_mk_conj [s2n_prch_ti_noerr; `read PC s = word(pc + 0x516e4)`; `read SP s
    = stackpointer`;
                `read X19 s = conn`; `read (memory :> bytes(conn,4280)) s =
                  (ccp:num)`],
  mk_conj(mk_neg s2n_prch_ti_noerr, s2n_prch_ti_errs_post)));;

let s2n_prch_ti_c_si1 =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 736),736);
             memory :> bytes(conn,4280);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_prch_ti_cdef_eq = last s2n_prch_ti_eqs;;

let s2n_prch_ti_field_eqs = butlast s2n_prch_ti_eqs;;

let s2n_prch_ti_pure_seg = s2n_prch_td_dedup (s2n_prch_ti_pureE @
  s2n_prch_thc_pure @ [s2n_prch_ti_cdef_eq]);;

let s2n_prch_ti_pure = s2n_prch_td_dedup (s2n_prch_ti_pure_seg @
  s2n_prch_ti_field_eqs);;

let s2n_prch_ti_mk_stmt_p pure pre post frame =
  let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
    pre; post; frame]) in
  list_mk_forall(s2n_prch_ti_vars, mk_imp(list_mk_conj pure, ens));;

let s2n_prch_ti_mk_stmt = s2n_prch_ti_mk_stmt_p s2n_prch_ti_pure;;

let s2n_prch_ti_mk_stmt_seg = s2n_prch_ti_mk_stmt_p s2n_prch_ti_pure_seg;;

let S2N_PRCH_SEG_I0_STMT_FN = let t = s2n_prch_ti_mk_stmt_seg s2n_prch_ti_psi0
  s2n_prch_ti_qsi0 s2n_prch_ti_c_si0 in fun () -> t;;

let S2N_PRCH_SEG_I1_STMT_FN = let t = s2n_prch_ti_mk_stmt_seg s2n_prch_ti_psi1
  s2n_prch_ti_qsi1 s2n_prch_ti_c_si1 in fun () -> t;;

(* the kept atoms                                                            *)
let s2n_prch_ti_J0 = s2n_prch_ti_elp_atoms @ s2n_prch_ti_saved @
  s2n_prch_ti_other_atoms |> s2n_prch_td_dedup;;

let s2n_prch_ti_J0 = filter (fun t -> not(mem t s2n_prch_ti_J0 && false))
  s2n_prch_ti_J0;;

let s2n_prch_ti_J1 = filter (fun t -> not(mem t s2n_prch_ti_psi1_atoms))
  (s2n_prch_td_dedup (s2n_prch_ti_elp_atoms @ s2n_prch_ti_other_atoms));;

let s2n_prch_ti_pre0' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_ti_psi0), list_mk_conj s2n_prch_ti_J0));;

let s2n_prch_ti_post0' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_ti_qsi0), list_mk_conj s2n_prch_ti_J0));;

let s2n_prch_ti_pre1' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_ti_psi1), list_mk_conj s2n_prch_ti_J1));;

let s2n_prch_ti_post1' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_ti_qsi1), list_mk_conj s2n_prch_ti_J1));;

let S2N_PRCH_SEG_I0'_STMT_FN = let t = s2n_prch_ti_mk_stmt_seg
  s2n_prch_ti_pre0' s2n_prch_ti_post0' s2n_prch_ti_c_si0 in fun () -> t;;

let S2N_PRCH_SEG_I1'_STMT_FN = let t = s2n_prch_ti_mk_stmt_seg
  s2n_prch_ti_pre1' s2n_prch_ti_post1' s2n_prch_ti_c_si1 in fun () -> t;;

(* the tail I                                                                *)
let s2n_prch_ti_pre_T = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_ti_regs0_text @ s2n_prch_ti_J0));;

let s2n_prch_ti_post_T =
  mk_abs(s2n_prch_td_s, subst [snd(dest_abs s2n_prch_thc_post),`QH:bool`;
    s2n_prch_ti_noerr,`NE:bool`;
                      s2n_prch_ti_errs_post,`EP:bool`]
   `if (NE:bool) then (QH:bool) else (EP:bool)`);;

let s2n_prch_ti_c_T =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(conn,4280);
             memory :> bytes(sec,8);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_TAIL_I_STMT_FN = let t = s2n_prch_ti_mk_stmt s2n_prch_ti_pre_T
  s2n_prch_ti_post_T s2n_prch_ti_c_T in fun () -> t;;

let S2N_PRCH_TI_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_TI_ELP_THM =
  S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_prch_ti_elp_ilist =
  map (fun v ->
    match fst(dest_var v) with
      "list_type" -> `word 0:int32` | "parsed" -> s2n_prch_ti_parsed | "ins" ->
        `true`
    | "cc" -> s2n_prch_ti_cc_call | "pt" -> s2n_prch_ti_pt
    | "returnaddress" -> `read X30 s:int64` | "stackpointer" -> `read SP
      s:int64`
    | _ -> (try fst(find (fun (nn,oo) -> oo = v) s2n_prch_ti_rn) with Failure _
      -> v)) s2n_prch_vE;;

let S2N_PRCH_TI_GAPS =
  S2N_PRCH_REGION_FACT `s0:armstate` `conn:int64` 4280 `cci:num` 0 600 THEN
  S2N_PRCH_REGION_FACT `s0:armstate` `conn:int64` 4280 `cci:num` 608 3672;;

let S2N_PRCH_TI_START = S2N_PRCH_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_PRCH_VALS THEN S2N_PRCH_UNGUARD THEN S2N_PRCH_TI_GAPS;;

(* variant that normalizes the callee theorem                                *)
let S2N_PRCH_TI_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = CONV_RULE s2n_prch_ti_conv (SPECL ilist subth) in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC);
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "TI_SIM_TAC: could not discharge the precondition"));;

let S2N_PRCH_TI_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_TI_GAPS =
  S2N_PRCH_REGION_FACT `s0:armstate` `conn:int64` 4280 `cci:num` 0 600 THEN
  S2N_PRCH_REGION_FACT `s0:armstate` `conn:int64` 4280 `cci:num` 608 3672;;

let S2N_PRCH_TI_START0 = S2N_PRCH_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_PRCH_VALS THEN S2N_PRCH_TI_GAPS;;

let S2N_PRCH_TI_SPLICE =
  MATCH_MP_TAC S2N_PRCH_SPLICE_STATE THEN S2N_PRCH_OK_NORM THEN REPEAT CONJ_TAC
    THEN
  FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC S2N_PRCH_VB_GSYM THEN
         ASM_REWRITE_TAC[S2N_PRCH_VAL_MOD64] THEN NO_TAC;
         W(fun (asl,w) ->
           Printf.printf "SPLICE UNSOLVED: %s\n%!" (string_of_term w);
             NO_TAC)];;

let S2N_PRCH_SEG_I0 = prove(S2N_PRCH_SEG_I0_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_TI_START0 THEN
  ARM_STEPS_TAC S2N_PRCH_TI_EX (1--4) THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
    S2N_PRCH_TI_SPLICE]);;

let S2N_PRCH_TI_NZ_TAC =
  SUBGOAL_THEN `~(word_add (conn:int64) (word 2808) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PRCH_NZ_ADD THEN
    MP_TAC(ASSUME `val (conn:int64) + 4280 <= 2 EXP 64`) THEN ARITH_TAC;
      ALL_TAC] THEN
  SUBGOAL_THEN `val (word_add (conn:int64) (word 2808)) = val conn + 2808`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PRCH_VAL_ADD_SMALL THEN
    MP_TAC(ASSUME `val (conn:int64) + 4280 <= 2 EXP 64`) THEN ARITH_TAC;
      ALL_TAC];;

(* the segment I1: the call of the processing of the extensions              *)
let S2N_PRCH_TI_ELP_THM =
  S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_prch_ti_elp_ilist =
  map (fun v ->
    match fst(dest_var v) with
      "list_type" -> `word 0:int32` | "parsed" -> s2n_prch_ti_parsed | "ins" ->
        `true`
    | "cc" -> s2n_prch_ti_cc_call | "pt" -> s2n_prch_ti_pt
    | "returnaddress" -> `read X30 s:int64` | "stackpointer" -> `read SP
      s:int64`
    | _ -> (try fst(find (fun (nn,oo) -> oo = v) s2n_prch_ti_rn) with Failure _
      -> v)) s2n_prch_vE;;

let S2N_PRCH_TI_START1 = S2N_PRCH_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_PRCH_VALS THEN S2N_PRCH_UNGUARD;;

let S2N_PRCH_TI_PREP =
  SUBGOAL_THEN `~(word_add (conn:int64) (word 2808) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PRCH_NZ_ADD THEN
    MP_TAC(ASSUME `val (conn:int64) + 4280 <= 2 EXP 64`) THEN ARITH_TAC;
      ALL_TAC] THEN
  SUBGOAL_THEN `val (word_add (conn:int64) (word 2808)) = val conn + 2808`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PRCH_VAL_ADD_SMALL THEN
    MP_TAC(ASSUME `val (conn:int64) + 4280 <= 2 EXP 64`) THEN ARITH_TAC;
      ALL_TAC] THEN
  SUBGOAL_THEN (subst [s2n_prch_ti_cc_call,`CCC:num`] `read (memory :>
    bytes(word_add conn (word 2808),704)) s0 = s2n_elp_bytes_gcc13_O2 (CCC:num)
    2808 704`) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PRCH_FR THEN EXISTS_TAC `4280` THEN ASM_REWRITE_TAC[] THEN
     ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read W0 s0 = word 0:int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  S2N_PRCH_UNGUARD;;

let S2N_PRCH_TI_RESOLVE ts =
  let ths = map (fun t -> if is_eq t then EQT_INTRO(ASSUME t) else ASSUME t) ts
    in
  RULE_ASSUM_TAC(fun th -> if is_cond(concl th) then REWRITE_RULE ths th else
    th) THEN
  S2N_PRCH_SPLIT_CONJS;;

let S2N_PRCH_TI_FIN = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PRCH_SEG_I1 = prove(S2N_PRCH_SEG_I1_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_TI_START1 THEN
  S2N_PRCH_TI_PREP THEN ARM_STEPS_TAC S2N_PRCH_TI_EX [1] THEN
  S2N_PRCH_TI_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TI_EX,
    S2N_PRCH_TI_ELP_THM) s2n_prch_ti_elp_ilist 2 THEN
  (ASM_CASES_TAC s2n_prch_ti_noerr THENL
    [S2N_PRCH_TI_RESOLVE [s2n_prch_ti_noerr] THEN ARM_STEPS_TAC S2N_PRCH_TI_EX
      [3] THEN S2N_PRCH_TI_FIN;
     S2N_PRCH_TI_RESOLVE [mk_neg s2n_prch_ti_noerr] THEN ARM_STEPS_TAC
       S2N_PRCH_TI_EX (3--8) THEN S2N_PRCH_TI_FIN]));;

(* S_I0', S_I1' and the tail I                                               *)
let S2N_PRCH_SEG_I0_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_ti_c_si0;;

let S2N_PRCH_SEG_I1_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_ti_c_si1;;

let s2n_prch_ti_J0_abs = mk_abs(s2n_prch_td_s, list_mk_conj s2n_prch_ti_J0);;

let s2n_prch_ti_J1_abs = mk_abs(s2n_prch_td_s, list_mk_conj s2n_prch_ti_J1);;

let S2N_PRCH_SEG_I0' = prove(S2N_PRCH_SEG_I0'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_ti_psi0;
                                   s2n_prch_ti_qsi0; s2n_prch_ti_c_si0;
                                     s2n_prch_ti_J0_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_KEPT_TAC' S2N_PRCH_TI_NZ_TAC S2N_PRCH_SEG_I0_KEEPS
     s2n_prch_ti_vars s2n_prch_ti_c_si0;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_ti_vars S2N_PRCH_SEG_I0) THEN
        ASM_REWRITE_TAC[])]);;

let S2N_PRCH_SEG_I1' = prove(S2N_PRCH_SEG_I1'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_ti_psi1;
                                   s2n_prch_ti_qsi1; s2n_prch_ti_c_si1;
                                     s2n_prch_ti_J1_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_KEPT_TAC' S2N_PRCH_TI_NZ_TAC S2N_PRCH_SEG_I1_KEEPS
     s2n_prch_ti_vars s2n_prch_ti_c_si1;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_ti_vars S2N_PRCH_SEG_I1) THEN
        ASM_REWRITE_TAC[])]);;

(* the atoms of the tail H about the connection, from the bytes of the       *)
(* connection after the processing of the extensions                         *)
let S2N_PRCH_F32_0 = prove
 (`!(a:int64) n N s.
     read (memory :> bytes(a,n)) s = N /\ 4 <= n
     ==> read (memory :> bytes32 a) s = word(s2n_elp_bytes_gcc13_O2 N 0 4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `0`; `s:armstate`] S2N_PRCH_F32)
    THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

let S2N_PRCH_TI_ATOM_TAC : tactic = fun (asl,w) ->
  let rec core t = if is_forall t then core(snd(dest_forall t)) else if is_imp
    t then core(snd(dest_imp t)) else t in
  let w' = core w in
  let (l,r) = dest_eq w' in
  let c = rand(rator l) in
  let x = rand c in
  let a = (match x with Comb(_,a) -> a | _ -> failwith "TI_ATOM_TAC") in
  let sub tm = SUBGOAL_THEN tm ASSUME_TAC in
  let reg = (`4280`,`ccp:num`) in
  let ft = (match x with
      Comb(Const("bytes8",_),_) -> S2N_PRCH_F8
    | Comb(Const("bytes16",_),_) -> S2N_PRCH_F16
    | Comb(Const("bytes32",_),_) -> if a = `conn:int64` then S2N_PRCH_F32_0
      else S2N_PRCH_F32
    | Comb(Const("bytes64",_),_) -> S2N_PRCH_F64
    | Comb(Const("bytes",_),_) -> S2N_PRCH_FR
    | Comb(Const("bytelist",_),_) -> S2N_PRCH_FL
    | _ -> failwith "TI_ATOM_TAC: kind") in
  let ft' = if a = `conn:int64` then SPECL [a; `4280`; `ccp:num`] ft
            else (match x with
                    Comb(Const(k,_),p) when k = "bytes" || k = "bytelist" ->
                      let (a0,m) = dest_pair p in
                      (match a0 with
                         Comb(Comb(Const("word_add",_),b),_) -> SPECL [b;
                           `4280`; `ccp:num`] ft
                       | _ -> failwith "TI_ATOM_TAC: addr")
                  | Comb(Const(k,_),a0) ->
                      (match a0 with
                         Comb(Comb(Const("word_add",_),b),_) -> SPECL [b;
                           `4280`; `ccp:num`] ft
                       | _ -> failwith "TI_ATOM_TAC: addr")
                  | _ -> failwith "TI_ATOM_TAC") in
  (REPEAT STRIP_TAC THEN S2N_PRCH_INST_FRESH s2n_prch_ti_vars THEN
   (* the ghost on the right by its equation(s) *)
   TRY(FIRST_ASSUM(fun th ->
     if is_eq(concl th) && rhs(concl th) = r then SUBST1_TAC (SYM th) else
       NO_TAC)) THEN
   MATCH_MP_TAC ft' THEN
   REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC; S2N_VAL_ARITH_TAC;
     ASM_REWRITE_TAC[]])
  (asl,w);;

let S2N_PRCH_ELP_LT = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0]
    THEN
  ARITH_TAC);;

let S2N_PRCH_TI_SIG_TAC =
  REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `LENGTH (a_ss:int16 list)` &&
         (match lhand(concl th) with
            Comb(Comb(Comb(Const("s2n_elp_bytes_gcc13_O2",_),_),k),_) -> k =
              `1412`
          | _ -> false)
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    MATCH_MP_TAC(SPECL [`conn:int64`; `4280`; `ccp:num`] S2N_PRCH_F8) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
    X_GEN_TAC `ii:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun u -> u = `LENGTH (a_ss:int16 list)`)) (concl th)
           &&
         can (find_term (fun u -> is_const u && fst(dest_const u) = "EL"))
           (concl th)
      then SUBST1_TAC(SYM(MP (SPEC `ii:num` th)
             (ASSUME `ii < LENGTH (a_ss:int16 list)`))) else NO_TAC) THEN
    MATCH_MP_TAC(SPECL [`conn:int64`; `4280`; `ccp:num`] S2N_PRCH_F16) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (a_ss:int16 list) <= 128` then MP_TAC th
      else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `ii < LENGTH (a_ss:int16 list)` then MP_TAC th
      else NO_TAC) THEN
    ARITH_TAC];;

(* the tail I                                                                *)
let s2n_prch_ti_conn_atoms_s2 =
  map (vsubst [`s2:armstate`,`s:armstate`]) (filter (fun t -> t <>
    s2n_prch_ti_sig_atom) s2n_prch_ti_conn_atoms);;

let s2n_prch_ti_sig_s2 = vsubst [`s2:armstate`,`s:armstate`]
  s2n_prch_ti_sig_atom;;

let S2N_PRCH_TI_CONN_FACTS =
  MAP_EVERY (fun a -> SUBGOAL_THEN a ASSUME_TAC THENL [S2N_PRCH_TI_ATOM_TAC;
    ALL_TAC])
    s2n_prch_ti_conn_atoms_s2;;

(* discharge the precondition of a callee whose atoms are the merged forms   *)
(* of the split atoms among the assumptions                                  *)
let s2n_prch_ti_norm_rule = REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP];;

let s2n_prch_ti_final_concl =
  let rec go t = if is_forall t then go (snd(dest_forall t))
                 else if is_imp t then go (snd(dest_imp t)) else t in go;;

let s2n_prch_ti_lt_tac : tactic =
  fun (asl,w) ->
    let (x,n) = dest_binary "<" w in
    tryfind (fun (_,th) ->
      let (x',m) = dest_binary "<" (concl th) in
      if x' = x && is_numeral m then (MP_TAC th THEN ARITH_TAC) (asl,w)
      else failwith "lt") asl;;

let s2n_prch_ti_leaf_fail = ref true;;

let S2N_PRCH_TI_LEAF_TAC : tactic =
  fun (asl,w) ->
    let cands = filter (fun (_,th) ->
        let c = concl th in
        (is_forall c || is_imp c) &&
        can (term_match [] (s2n_prch_ti_final_concl c)) w) asl in
    try (FIRST_ASSUM ACCEPT_TAC ORELSE
     (fun g -> tryfind (fun (_,th) ->
         (MATCH_MP_TAC (s2n_prch_ti_norm_rule th) THEN REPEAT CONJ_TAC THEN
          FIRST [FIRST_ASSUM ACCEPT_TAC; s2n_prch_ti_lt_tac]) g) cands))
            (asl,w)
    with Failure m ->
      (if !s2n_prch_ti_leaf_fail then
        (let s = String.concat " " (map String.trim (String.split_on_char '\n'
          (string_of_term w))) in
         Printf.printf "LEAF UNMATCHED (%d cands): %s\n%!" (length cands) (if
           String.length s > 400 then String.sub s 0 400 else s)));
      failwith "TI_LEAF_TAC";;

let rec S2N_PRCH_TI_MERGE_TAC : tactic = fun (asl,w as g) ->
  if is_conj w then (CONJ_TAC THEN S2N_PRCH_TI_MERGE_TAC) g
  else if is_forall w then (GEN_TAC THEN S2N_PRCH_TI_MERGE_TAC) g
  else if is_imp w then (DISCH_THEN STRIP_ASSUME_TAC THEN
    S2N_PRCH_TI_MERGE_TAC) g
  else S2N_PRCH_TI_LEAF_TAC g;;

let s2n_prch_ti_fin = S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[s2n_prch_quic_gcc13_O2; s2n_prch_sel_ok_gcc13_O2; ARITH_EQ];;

let S2N_PRCH_TAIL_I = prove(S2N_PRCH_TAIL_I_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TI_EX S2N_PRCH_SEG_I0' (S2N_PRCH_ILIST
    S2N_PRCH_SEG_I0') 1 THEN
  S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TI_EX S2N_PRCH_SEG_I1' (S2N_PRCH_ILIST
    S2N_PRCH_SEG_I1') 2 THENL
   [S2N_PRCH_UNGUARD THEN S2N_PRCH_TI_CONN_FACTS THEN
    SUBGOAL_THEN s2n_prch_ti_sig_s2 ASSUME_TAC THENL [S2N_PRCH_TI_SIG_TAC;
      ALL_TAC] THEN
    S2N_CONTRACT_SIM_TAC S2N_PRCH_TI_EX S2N_PRCH_TAIL_H (S2N_PRCH_ILIST
      S2N_PRCH_TAIL_H) 3 THENL
     [S2N_PRCH_TI_MERGE_TAC; s2n_prch_ti_fin];
    s2n_prch_ti_fin]);;
(* ------------------------------------------------------------------------- *)
(* Tail P3, from 0x516a4: the ECC preferences of the policy and the choice   *)
(* of the first curve.                                                       *)
(* ------------------------------------------------------------------------- *)

(* the tail P3: from 0x516a4, the elliptic curve preferences of the policy   *)
(* (s2n_connection_get_ecc_preferences) and the choice of the first curve    *)
(* (s2n_ecc_preferences_includes_curve), then the tail I                     *)
let s2n_prch_tp_polp = `(if (override:int64) = word 0 then (cpolicy:int64) else
  override)`;;

let s2n_prch_tp_curve0 =
 `(if (ecnt:byte) = word 0 then word 0
   else if (?i. i < val ecnt /\ (eids:num->int16) i = word 23)
        then word(pc + data_s2n_ecc_curve_secp256r1)
        else (ecv:num->int64) 0):int64`;;

let s2n_prch_tp3_sub t = vsubst [s2n_prch_tp_curve0,`curve0:int64`] t;;

let s2n_prch_tp_new3 = [`eccp:int64`; `ecnt:byte`; `ecurves:int64`; `ecv:num->
  int64`;
               `eids:num->int16`];;

let s2n_prch_tp3_vars = filter (fun v -> v <> `curve0:int64`) s2n_prch_ti_vars
  @ s2n_prch_tp_new3;;

let s2n_prch_tp_mk_stmt_p vars pure pre post frame =
  let ens = list_mk_comb(s2n_prch_ens_const, [`arm:armstate->armstate->bool`;
    pre; post; frame]) in
  list_mk_forall(vars, mk_imp(list_mk_conj pure, ens));;

(* the facts about the preferences                                           *)
let s2n_prch_tp_ecc_a1 =
 `read (memory :> bytes64 (word_add (if (override:int64) = word 0 then
   (cpolicy:int64) else override) (word 40))) s = (eccp:int64)`;;

let s2n_prch_tp_ecc_a2 =
 `~((eccp:int64) = word 0)
  ==> read (memory :> bytes8 eccp) s = (ecnt:byte) /\
      read (memory :> bytes64 (word_add eccp (word 8))) s = (ecurves:int64) /\
      (!i. i < val ecnt
           ==> read (memory :> bytes64 (word_add ecurves (word(8 * i)))) s =
               (ecv:num->int64) i /\
               read (memory :> bytes16 (ecv i)) s = (eids:num->int16) i)`;;

let s2n_prch_tp_got_atom =
 `read (memory :> bytes64 (word(pc + got_s2n_ecc_curve_secp256r1))) s =
  word(pc + data_s2n_ecc_curve_secp256r1)`;;

let s2n_prch_tp_slot56 =
 `read (memory :> bytes64 (word_add stackpointer (word 56))) s =
   (eccp:int64)`;;

let s2n_prch_tp_errs_post =
 `read PC s = returnaddress /\ read SP s = word_add stackpointer (word 64) /\
  read X30 s = returnaddress /\ read X19 s = x19_init /\
  read X20 s = x20_init /\ read X29 s = x29_init /\
  read X0 s = word 0xffffffff /\
  read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
  word S2N_ERR_NULL`;;

(* the registers                                                             *)
let s2n_prch_tp3_regs_a_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x516a4) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read (memory :> bytes(conn,4280)) s = (cci:num)`;;

let s2n_prch_tp3_regs_b_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x516b8) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read (memory :> bytes(conn,4280)) s = (cci:num)`;;

(* the atoms of the tail I (with curve0 replaced)                            *)
let s2n_prch_tp3_J0 = map s2n_prch_tp3_sub s2n_prch_ti_J0;;

let s2n_prch_tp3_pure_I = map s2n_prch_tp3_sub s2n_prch_ti_pure;;

(* S_P3a: the call of s2n_connection_get_ecc_preferences                     *)
let s2n_prch_tp3a_atoms =
  [el 4 s2n_prch_ti_conn_atoms; el 12 s2n_prch_ti_conn_atoms; el 32
    s2n_prch_ti_other_atoms; s2n_prch_tp_ecc_a1;
   el 4 s2n_prch_ti_other_atoms; el 22 s2n_prch_ti_other_atoms; el 23
     s2n_prch_ti_other_atoms] @
  s2n_prch_ti_saved;;

let s2n_prch_tp3a_psi = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_tp3_regs_a_text @ s2n_prch_tp3a_atoms));;

let s2n_prch_tp3a_qsi = mk_abs(s2n_prch_td_s, mk_disj(
  list_mk_conj [`~((eccp:int64) = word 0)`; `read PC s = word(pc + 0x516b8)`;
                `read SP s = stackpointer`; `read X19 s = conn`;
                `read (memory :> bytes(conn,4280)) s = (cci:num)`;
                  s2n_prch_tp_slot56],
  mk_conj(`(eccp:int64) = word 0`, s2n_prch_tp_errs_post)));;

let s2n_prch_tp3a_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16);
             memory :> bytes(word_add stackpointer (word 56),8);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* S_P3b: the choice of the curve                                            *)
let s2n_prch_tp3b_atoms = [s2n_prch_tp_slot56; s2n_prch_tp_ecc_a2;
  s2n_prch_tp_got_atom];;

let s2n_prch_tp3b_psi = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_tp3_regs_b_text @ s2n_prch_tp3b_atoms));;

let s2n_prch_tp3b_qsi = mk_abs(s2n_prch_td_s, list_mk_conj [
  `read PC s = word(pc + 0x516cc)`; `read SP s = stackpointer`;
  `read X19 s = conn`; mk_eq(`read X1 s`, s2n_prch_tp_curve0);
  `read (memory :> bytes(conn,4280)) s = (cci:num)`]);;

let s2n_prch_tp3b_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
  MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* the stack windows of the facts replaced by the whole stack region of the  *)
(* function and its callees                                                  *)
let s2n_prch_tp_sp = `stackpointer:int64`;;

let s2n_prch_tp_wall_new = `(word_sub (stackpointer:int64) (word 4880),
  4944)`;;

let s2n_prch_tp_is_win t =
  is_pair t &&
  (let a = fst(dest_pair t) in
   a = s2n_prch_tp_sp ||
   (match a with
      Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),_)) -> x =
        s2n_prch_tp_sp
    | Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),_)) -> x =
      s2n_prch_tp_sp
    | _ -> false));;

let rec s2n_prch_tp_wall t =
  match t with
    Comb(Comb(Const("ALL",_), (Comb(Const("nonoverlapping",_), a) as f)), l)
      when (try ignore(dest_list l); true with Failure _ -> false) ->
      let ls = dest_list l in
      let ty = type_of(hd ls) in
      let allc = rator(rator t) in
      if s2n_prch_tp_is_win a then
        let ls' = filter (fun x -> not(s2n_prch_tp_is_win x)) ls in
        if ls' = [] then `T`
        else mk_comb(mk_comb(allc, mk_comb(rator f, s2n_prch_tp_wall_new)),
          mk_list(ls',ty))
      else if exists s2n_prch_tp_is_win ls then
        let ls' = filter (fun x -> not(s2n_prch_tp_is_win x)) ls @
          [s2n_prch_tp_wall_new] in
        mk_comb(mk_comb(allc, f), mk_list(ls',ty))
      else t
  | Comb(Comb(Const("nonoverlapping",_), a), b) ->
      let c = rator(rator t) in
      if s2n_prch_tp_is_win a && s2n_prch_tp_is_win b then `T`
      else if s2n_prch_tp_is_win a then mk_comb(mk_comb(c,
        s2n_prch_tp_wall_new), b)
      else if s2n_prch_tp_is_win b then mk_comb(mk_comb(c, a),
        s2n_prch_tp_wall_new)
      else t
  | Comb(f,x) -> mk_comb(s2n_prch_tp_wall f, s2n_prch_tp_wall x)
  | Abs(v,b) -> mk_abs(v, s2n_prch_tp_wall b)
  | _ -> t;;

(* keep only the parts that mention the window (no arithmetic, no            *)
(* disjunctions, which the case splits of the proofs of the atoms would      *)
(* multiply)                                                                 *)
let s2n_prch_tp_mentions_wall t = can (find_term (fun u -> u =
  s2n_prch_tp_wall_new)) t;;

let rec s2n_prch_tp_wall_keep t =
  if is_conj t then
    let l = s2n_prch_tp_wall_keep (lhand t) and r = s2n_prch_tp_wall_keep (rand
      t) in
    if l = `T` then r else if r = `T` then l else mk_conj(l,r)
  else if is_imp t then
    let (g,b) = dest_imp t in
    let b' = s2n_prch_tp_wall_keep b in
    if b' = `T` then `T` else mk_imp(g,b')
  else if is_forall t then
    let (v,b) = dest_forall t in
    let b' = s2n_prch_tp_wall_keep b in
    if b' = `T` then `T` else mk_forall(v,b')
  else if s2n_prch_tp_mentions_wall t then t else `T`;;

let s2n_prch_tp3_walls =
  s2n_prch_td_dedup (filter (fun t -> t <> `T`)
    (mapfilter (fun t -> let t' = s2n_prch_tp_wall t in
                         if t' = t then failwith "same" else
                           s2n_prch_tp_wall_keep t')
       s2n_prch_tp3_pure_I));;

(* the pure facts                                                            *)
let s2n_prch_tp3_pure_new =
 [`~(word_add (stackpointer:int64) (word 56) = word 0)`;
  `ALL (nonoverlapping (word_add (stackpointer:int64) (word 56),8))
       [word pc,846976; word (pc + 1047856),8; word (pc + 1147304),1;
        word_sub stackpointer (word 16),16; (tlsb:int64),36; (ea:int64),el;
        (conn:int64),4280; (config:int64),552]`;
  `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0)
   ==> nonoverlapping (word_add (stackpointer:int64) (word 56),8)
         ((if override = word 0 then cpolicy else override),72)`;
  `~((eccp:int64) = word 0)
   ==> contained (eccp,16) (word (pc + 1016080),205832) /\
       contained ((ecurves:int64),8 * val (ecnt:byte)) (word (pc +
         1016080),205832) /\
       (!i. i < val ecnt
            ==> contained ((ecv:num->int64) i,2) (word (pc +
              1016080),205832))`];;

let s2n_prch_tp3_pure_a = s2n_prch_td_dedup (s2n_prch_tp3_pure_I @
  s2n_prch_tp3_pure_new @ s2n_prch_tp3_walls);;

(* the statements of the segments                                            *)
let S2N_PRCH_SEG_P3A_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp3_vars s2n_prch_tp3_pure_a
    s2n_prch_tp3a_psi s2n_prch_tp3a_qsi s2n_prch_tp3a_c in fun () -> t;;

let S2N_PRCH_SEG_P3B_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp3_vars (s2n_prch_tp3_pure_a @
    [`~((eccp:int64) = word 0)`])
            s2n_prch_tp3b_psi s2n_prch_tp3b_qsi s2n_prch_tp3b_c in fun () ->
              t;;

(* the kept atoms and the framed segments                                    *)
let s2n_prch_tp3_J = s2n_prch_td_dedup (s2n_prch_tp3_J0 @ [s2n_prch_tp_ecc_a2;
  s2n_prch_tp_got_atom]);;

let s2n_prch_tp3a_J = filter (fun t -> not(mem t s2n_prch_tp3a_atoms))
  s2n_prch_tp3_J;;

let s2n_prch_tp3b_J = filter (fun t -> not(mem t s2n_prch_tp3b_atoms))
  s2n_prch_tp3_J0;;

let s2n_prch_tp3a_pre' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tp3a_psi), list_mk_conj s2n_prch_tp3a_J));;

let s2n_prch_tp3a_post' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tp3a_qsi), list_mk_conj s2n_prch_tp3a_J));;

let s2n_prch_tp3b_pre' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tp3b_psi), list_mk_conj s2n_prch_tp3b_J));;

let s2n_prch_tp3b_post' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tp3b_qsi), list_mk_conj s2n_prch_tp3b_J));;

let S2N_PRCH_SEG_P3A'_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp3_vars s2n_prch_tp3_pure_a
    s2n_prch_tp3a_pre' s2n_prch_tp3a_post' s2n_prch_tp3a_c in fun () -> t;;

let S2N_PRCH_SEG_P3B'_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp3_vars (s2n_prch_tp3_pure_a @
    [`~((eccp:int64) = word 0)`])
            s2n_prch_tp3b_pre' s2n_prch_tp3b_post' s2n_prch_tp3b_c in fun () ->
              t;;

(* S_P3a: the call of s2n_connection_get_ecc_preferences                     *)
let S2N_PRCH_TP_EX = S2N_PRCH_EXEC_FN();;

let S2N_PRCH_TP_ECC_THM =
  S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PRCH_TP_START = S2N_PRCH_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_PRCH_VALS THEN S2N_PRCH_UNGUARD;;

let S2N_PRCH_TP_START_POL = S2N_PRCH_TP_START THEN
  ABBREV_TAC `pol:int64 = (if (override:int64) = word 0 then (cpolicy:int64)
    else override)`;;

let s2n_prch_tp3a_ilist =
 [`conn:int64`; `word_add stackpointer (word 56):int64`; `config:int64`;
  `override:int64`; `cpolicy:int64`; `eccp:int64`; `pc:num`;
  `read X30 s:int64`; `read SP s:int64`; `tga:int64`; `tlsb:int64`;
  `ea:int64`; `el:num`; `ev:num`];;

let S2N_PRCH_TP_FIN = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PRCH_SEG_P3A = prove(S2N_PRCH_SEG_P3A_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_TP_START_POL THEN
  ARM_STEPS_TAC S2N_PRCH_TP_EX (1--4) THEN
  (ASM_CASES_TAC `(eccp:int64) = word 0` THENL
    [S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TP_EX, S2N_PRCH_TP_ECC_THM)
        s2n_prch_tp3a_ilist 5 THEN
     ARM_STEPS_TAC S2N_PRCH_TP_EX (6--11) THEN S2N_PRCH_TP_FIN;
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TP_EX, S2N_PRCH_TP_ECC_THM)
        s2n_prch_tp3a_ilist 5 THEN
     ARM_STEPS_TAC S2N_PRCH_TP_EX [6] THEN S2N_PRCH_TP_FIN]));;

(* S_P3b: the choice of the first curve                                      *)
let S2N_PRCH_TP_INC_THM =
  S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PRCH_ZX8_EQ0 = prove
 (`!b:byte. (word_zx b:int32 = word 0) <=> (b = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; S2N_PRCH_VAL_ZX8]);;

let s2n_prch_tp3b_ilist =
 [`eccp:int64`; `word 23:int16`; `ecnt:byte`; `ecurves:int64`;
  `ecv:num->int64`; `eids:num->int16`; `pc:num`; `read X30 s:int64`];;

let S2N_PRCH_TP3B_PCS = S2N_PRCH_ZX8_EQ0 :: S2N_PRCH_ZX_ZX :: S2N_PRCH_VAL_ZX8
  :: [VAL_WORD_0; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
  ARITH];;

let S2N_PRCH_TP_FIN = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PRCH_TP_INC_CALL = S2N_SUBROUTINE_SIM_TAC
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TP_EX, S2N_PRCH_TP_INC_THM)
    s2n_prch_tp3b_ilist 8;;

let S2N_PRCH_SEG_P3B = prove(S2N_PRCH_SEG_P3B_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_TP_START THEN
  ARM_STEPS_TAC S2N_PRCH_TP_EX (1--5) THEN
  (ASM_CASES_TAC `(ecnt:byte) = word 0` THEN S2N_PRCH_VALS) THENL
    [S2N_PRCH_PC_SIMP S2N_PRCH_TP3B_PCS THEN S2N_PRCH_TP_FIN;
     S2N_PRCH_PC_SIMP S2N_PRCH_TP3B_PCS THEN ARM_STEPS_TAC S2N_PRCH_TP_EX
       (6--7) THEN
     (SUBGOAL_THEN `read (W1 :> bottom_16) s7 = word 23:int16` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                        READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                        DIMINDEX_16] THEN
        CONV_TAC WORD_BLAST; ALL_TAC]) THEN
     (SUBGOAL_THEN `read (memory :> bytes64 (ecurves:int64)) s7 =
                    (ecv:num->int64) 0` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th -> is_forall(concl th)
         &&
          can (find_term (fun u -> u = `ecv:num->int64`)) (concl th))) THEN
        REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0] THEN
        ANTS_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (fun th ->
            concl th = `~(val (ecnt:byte) = 0)`)) THEN ARITH_TAC;
          SIMP_TAC[]];
        ALL_TAC]) THEN
     (ASM_CASES_TAC `?i. i < val (ecnt:byte) /\ (eids:num->int16) i = word 23`
       THENL
       [S2N_PRCH_TP_INC_CALL THEN ARM_STEPS_TAC S2N_PRCH_TP_EX [9] THEN
        ARM_STEPS_TAC S2N_PRCH_TP_EX [10] THEN S2N_ADRP_TAC THEN
        ARM_STEPS_TAC S2N_PRCH_TP_EX (11--12) THEN S2N_PRCH_TP_FIN;
        S2N_PRCH_TP_INC_CALL THEN ARM_STEPS_TAC S2N_PRCH_TP_EX (9--13) THEN
          S2N_PRCH_TP_FIN])]);;

(* a thinned version of the kept-atom tactic: the side goals of              *)
(* nonoverlapping are proved in a context with the facts of their regions    *)
let s2n_prch_tp_global_names = ["pc"; "stackpointer"; "tlsb"; "ea"; "el"; "ev";
  "tga"; "returnaddress"];;

let s2n_prch_tp_num_rel c =
  let c' = if is_neg c then rand c else c in
  is_comb c' && is_comb (rator c') &&
  (match rator(rator c') with
     Const(("<"|"<="|"="),_) -> type_of (rand (rator c')) = `:num`
   | _ -> false);;

(* the variables connected to vs by numeric facts (two rounds)               *)
let s2n_prch_tp_close vs asl =
  let nums = filter (fun (_,th) -> s2n_prch_tp_num_rel (concl th)) asl in
  let step vs =
    itlist (fun (_,th) acc ->
      let fvs = frees (concl th) in
      if exists (fun v -> mem v fvs) vs then union fvs acc else acc) nums vs in
  step (step vs);;

let S2N_PRCH_TP_THIN : tactic = fun (asl,w) ->
  let vs = frees w in
  let spec = filter (fun v -> not(mem (fst(dest_var v))
    s2n_prch_tp_global_names)) vs in
  let clo = s2n_prch_tp_close vs asl in
  let relevant (_,th) =
    let c = concl th in
    let fvs = frees c in
    let is_nov = (match c with
                    Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ ->
                      false) in
    let is_cont = (match c with Comb(Comb(Const("contained",_),_),_) -> true |
      _ -> false) in
    if is_nov || is_cont then
      forall (fun v -> mem (fst(dest_var v)) s2n_prch_tp_global_names) fvs ||
      exists (fun v -> mem v fvs) spec
    else if s2n_prch_tp_num_rel c then exists (fun v -> mem v fvs) clo
    else false in
  (null_meta, [(filter relevant asl,w)], fun _ [th] -> th);;

let S2N_PRCH_TP_ATOM_TAC keeps vars0 frame =
  FIRST [S2N_PRCH_ZERO_ATOM;
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_PRCH_UNGUARD THEN S2N_PRCH_INST_FRESH vars0 THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  S2N_PRCH_ABBREV_APPS THEN S2N_PRCH_CONTAINED_DRIVERS THEN
  W(fun (asl,w) ->
    let l = lhand w in
    let s' = rand l in
    let c = rand(rator l) in
    let bc = rand c in
    let (kind, e, nopt) =
      match bc with
        Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
          -> (k, a, None)
      | Comb(Const("bytes",_), p) -> let (a,n) = dest_pair p in ("bytes", a,
        Some n)
      | Comb(Const("bytelist",_), p) -> let (a,n) = dest_pair p in ("bytelist",
        a, Some n)
      | _ -> failwith "TP_ATOM_TAC: kind" in
    let lem = assoc kind keeps in
    let th0 = match nopt with None -> SPEC e lem | Some n -> SPEC e (SPEC n
      lem) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(f,_),t) -> f = frame && t = s' | _ -> false) (map snd asl) in
    let s = rand(rator(concl fh)) in
    MP_TAC th0 THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN S2N_PRCH_TP_THIN THEN
      NONOVERLAPPING_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MP (SPECL [s;s'] th) fh)) THEN
    S2N_PRCH_UNGUARD THEN S2N_PRCH_INST_FRESH vars0 THEN S2N_PRCH_UNGUARD THEN
    ASM_REWRITE_TAC[]))]];;

let S2N_PRCH_TP_KEPT_TAC pre keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN pre THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_PRCH_KEPT_PREP THEN
  S2N_PRCH_TP_ATOM_TAC keeps vars frame;;

(* a version of the instantiation of the quantified drivers that does not    *)
(* split disjunctions                                                        *)
let S2N_PRCH_TP_INST_FRESH vars0 =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let fvs = itlist (fun (_,th) -> union (frees (concl th))) asl (frees w) in
    let fresh = filter (fun v -> type_of v = `:num` && not (mem v vars0)) fvs
      in
    let qs = filter (fun (_,th) ->
      let c = concl th in
      is_forall c && type_of(fst(dest_forall c)) = `:num` &&
      not(is_iff(snd(dest_forall c)))) asl in
    MAP_EVERY (fun (_,th) ->
      MAP_EVERY (fun v ->
        let th' = SPEC v th in
        let c = concl th' in
        if is_imp c &&
           forall (fun x -> mem x facts) (conjuncts (lhand c))
        then MAP_EVERY ASSUME_TAC
               (CONJUNCTS (MP th' (end_itlist CONJ (map (fun x -> snd(find (fun
                 (_,t) -> concl t = x) asl)) (conjuncts (lhand c))))))
        else if is_imp c then ALL_TAC
        else MAP_EVERY ASSUME_TAC (CONJUNCTS th')) fresh) qs);;

(* thinning of the context of an atom: keep the facts that mention a         *)
(* variable of the address of the atom, the atoms at the state s, the frame  *)
(* fact and the arithmetic about the stack and pc                            *)
let S2N_PRCH_TP_THIN_ATOM : tactic = fun (asl,w) ->
  let l = lhand w in
  let c = rand(rator l) in
  let e = (match rand c with
      Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
        -> a
    | Comb(Const("bytes",_), p) -> fst(dest_pair p)
    | Comb(Const("bytelist",_), p) -> fst(dest_pair p)
    | _ -> failwith "TP_THIN_ATOM") in
  let spec = filter (fun v -> not(mem (fst(dest_var v)) ("s'" :: "s" ::
    s2n_prch_tp_global_names))) (frees e) in
  let spec = if spec = [] then filter (fun v -> not(mem (fst(dest_var v)) ("s'"
    :: "s" :: ["stackpointer";"tlsb"]))) (frees e) else spec in
  let spec = s2n_prch_tp_close spec asl in
  let is_global v = mem (fst(dest_var v)) s2n_prch_tp_global_names in
  let has_read c = can (find_term (fun u -> is_const u && fst(dest_const u) =
    "read")) c in
  let relevant (_,th) =
    let c = concl th in
    let fvs = frees c in
    exists (fun v -> mem v fvs) spec ||
    (forall is_global fvs && not(has_read c)) ||
    mem `s:armstate` fvs ||
    mem `s':armstate` fvs ||
    (match c with
       Comb(Comb(Const("nonoverlapping",_),_),_) -> forall is_global fvs
     | Comb(Comb(Const("contained",_),_),_) -> forall is_global fvs
     | _ -> not(is_forall c) && not(is_imp c) && not(has_read c)) in
  (null_meta, [(filter relevant asl, w)], fun _ [th] -> th);;

let S2N_PRCH_TP_ATOM_TAC2 keeps vars0 frame =
  FIRST [S2N_PRCH_ZERO_ATOM;
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_PRCH_TP_THIN_ATOM THEN S2N_PRCH_UNGUARD THEN S2N_PRCH_TP_INST_FRESH
    vars0 THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  S2N_PRCH_ABBREV_APPS THEN S2N_PRCH_CONTAINED_DRIVERS THEN
  W(fun (asl,w) ->
    let l = lhand w in
    let s' = rand l in
    let c = rand(rator l) in
    let bc = rand c in
    let (kind, e, nopt) =
      match bc with
        Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
          -> (k, a, None)
      | Comb(Const("bytes",_), p) -> let (a,n) = dest_pair p in ("bytes", a,
        Some n)
      | Comb(Const("bytelist",_), p) -> let (a,n) = dest_pair p in ("bytelist",
        a, Some n)
      | _ -> failwith "TP_ATOM_TAC: kind" in
    let lem = assoc kind keeps in
    let th0 = match nopt with None -> SPEC e lem | Some n -> SPEC e (SPEC n
      lem) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(f,_),t) -> f = frame && t = s' | _ -> false) (map snd asl) in
    let s = rand(rator(concl fh)) in
    MP_TAC th0 THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN S2N_PRCH_TP_THIN THEN
      NONOVERLAPPING_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MP (SPECL [s;s'] th) fh)) THEN
    S2N_PRCH_UNGUARD THEN
    ASM_REWRITE_TAC[]))]];;

let S2N_PRCH_TP_KEPT_TAC2 pre keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN pre THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_PRCH_KEPT_PREP THEN S2N_PRCH_TP_ATOM_TAC2 keeps vars frame;;

let S2N_PRCH_SEG_P3A_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_tp3a_c;;

let S2N_PRCH_SEG_P3B_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_tp3b_c;;

let s2n_prch_tp3a_J_abs = mk_abs(s2n_prch_td_s, list_mk_conj s2n_prch_tp3a_J);;

let s2n_prch_tp3b_J_abs = mk_abs(s2n_prch_td_s, list_mk_conj s2n_prch_tp3b_J);;

let S2N_PRCH_SEG_P3A' = prove(S2N_PRCH_SEG_P3A'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_tp3a_psi;
                                   s2n_prch_tp3a_qsi; s2n_prch_tp3a_c;
                                     s2n_prch_tp3a_J_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_TP_KEPT_TAC2 S2N_PRCH_TI_NZ_TAC S2N_PRCH_SEG_P3A_KEEPS
     s2n_prch_tp3_vars s2n_prch_tp3a_c;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_tp3_vars S2N_PRCH_SEG_P3A) THEN
        ASM_REWRITE_TAC[])]);;

let S2N_PRCH_SEG_P3B' = prove(S2N_PRCH_SEG_P3B'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_tp3b_psi;
                                   s2n_prch_tp3b_qsi; s2n_prch_tp3b_c;
                                     s2n_prch_tp3b_J_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_TP_KEPT_TAC2 S2N_PRCH_TI_NZ_TAC S2N_PRCH_SEG_P3B_KEEPS
     s2n_prch_tp3_vars s2n_prch_tp3b_c;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_tp3_vars S2N_PRCH_SEG_P3B) THEN
        ASM_REWRITE_TAC[])]);;

(* the tail P3                                                               *)
let s2n_prch_tp3_eq_cfg = `word (s2n_elp_bytes_gcc13_O2 (cci:num) 8 8) =
  (config:int64)`;;

let s2n_prch_tp3_eq_ovr = `word (s2n_elp_bytes_gcc13_O2 (cci:num) 16 8) =
  (override:int64)`;;

let s2n_prch_tp3_pure_T = s2n_prch_td_dedup (s2n_prch_tp3_pure_a @
  [s2n_prch_tp3_eq_cfg; s2n_prch_tp3_eq_ovr]);;

let s2n_prch_tp3_pre_T = mk_abs(s2n_prch_td_s, list_mk_conj
  (conjuncts s2n_prch_tp3_regs_a_text @ (s2n_prch_tp3_J @
    [s2n_prch_tp_ecc_a1])));;

let s2n_prch_tp3_qi = s2n_prch_tp3_sub (snd(dest_abs s2n_prch_ti_post_T));;

let s2n_prch_tp3_post_T = mk_abs(s2n_prch_td_s, mk_cond(`(eccp:int64) = word
  0`, s2n_prch_tp_errs_post, s2n_prch_tp3_qi));;

let s2n_prch_tp3_c_T =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(word_add stackpointer (word 56),8);
             memory :> bytes(conn,4280);
             memory :> bytes(sec,8);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_TAIL_P3_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp3_vars s2n_prch_tp3_pure_T
    s2n_prch_tp3_pre_T s2n_prch_tp3_post_T s2n_prch_tp3_c_T in fun () -> t;;

let s2n_prch_tp3_c4 = el 4 s2n_prch_ti_conn_atoms;;

let s2n_prch_tp3_c12 = el 12 s2n_prch_ti_conn_atoms;;

let S2N_PRCH_TP_CONN_ATOM_TAC : tactic = fun (asl,w) ->
  let rec core t = if is_forall t then core(snd(dest_forall t)) else if is_imp
    t then core(snd(dest_imp t)) else t in
  let w' = core w in
  let (l,r) = dest_eq w' in
  let c = rand(rator l) in
  let x = rand c in
  let a = (match x with Comb(_,a) -> a | _ -> failwith "TP_CONN_ATOM_TAC") in
  let sub tm = SUBGOAL_THEN tm ASSUME_TAC in
  let reg = (`4280`,`cci:num`) in
  let ft = (match x with
      Comb(Const("bytes8",_),_) -> S2N_PRCH_F8
    | Comb(Const("bytes16",_),_) -> S2N_PRCH_F16
    | Comb(Const("bytes32",_),_) -> if a = `conn:int64` then S2N_PRCH_F32_0
      else S2N_PRCH_F32
    | Comb(Const("bytes64",_),_) -> S2N_PRCH_F64
    | Comb(Const("bytes",_),_) -> S2N_PRCH_FR
    | Comb(Const("bytelist",_),_) -> S2N_PRCH_FL
    | _ -> failwith "TP_CONN_ATOM_TAC: kind") in
  let ft' = if a = `conn:int64` then SPECL [a; `4280`; `cci:num`] ft
            else (match x with
                    Comb(Const(k,_),p) when k = "bytes" || k = "bytelist" ->
                      let (a0,m) = dest_pair p in
                      (match a0 with
                         Comb(Comb(Const("word_add",_),b),_) -> SPECL [b;
                           `4280`; `cci:num`] ft
                       | _ -> failwith "TP_CONN_ATOM_TAC: addr")
                  | Comb(Const(k,_),a0) ->
                      (match a0 with
                         Comb(Comb(Const("word_add",_),b),_) -> SPECL [b;
                           `4280`; `cci:num`] ft
                       | _ -> failwith "TP_CONN_ATOM_TAC: addr")
                  | _ -> failwith "TP_CONN_ATOM_TAC") in
  (REPEAT STRIP_TAC THEN S2N_PRCH_INST_FRESH s2n_prch_tp3_vars THEN
   (* the ghost on the right by its equation(s) *)
   TRY(FIRST_ASSUM(fun th ->
     if is_eq(concl th) && rhs(concl th) = r then SUBST1_TAC (SYM th) else
       NO_TAC)) THEN
   MATCH_MP_TAC ft' THEN
   REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC; S2N_VAL_ARITH_TAC;
     ASM_REWRITE_TAC[]])
  (asl,w);;

let s2n_prch_tp_fin = S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[s2n_prch_quic_gcc13_O2; s2n_prch_sel_ok_gcc13_O2; ARITH_EQ];;

let s2n_prch_tp3_ilist_seg = S2N_PRCH_ILIST S2N_PRCH_SEG_P3A';;

let s2n_prch_tp3_ilist_segb = S2N_PRCH_ILIST S2N_PRCH_SEG_P3B';;

let s2n_prch_tp3_ilist_I = map (fun v -> if v = `curve0:int64` then
  s2n_prch_tp_curve0 else v) (S2N_PRCH_ILIST S2N_PRCH_TAIL_I);;

let s2n_prch_tp3_c4s = vsubst [`s0:armstate`,`s:armstate`] s2n_prch_tp3_c4;;

let s2n_prch_tp3_c12s = vsubst [`s0:armstate`,`s:armstate`] s2n_prch_tp3_c12;;

let S2N_PRCH_TAIL_P3 = prove(S2N_PRCH_TAIL_P3_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN s2n_prch_tp3_c4s ASSUME_TAC THENL [S2N_PRCH_TP_CONN_ATOM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN s2n_prch_tp3_c12s ASSUME_TAC THENL [S2N_PRCH_TP_CONN_ATOM_TAC;
    ALL_TAC] THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TP_EX S2N_PRCH_SEG_P3A' s2n_prch_tp3_ilist_seg
    1 THENL
   [S2N_PRCH_UNGUARD THEN
    S2N_CONTRACT_SIM_TAC S2N_PRCH_TP_EX S2N_PRCH_SEG_P3B'
      s2n_prch_tp3_ilist_segb 2 THEN
    S2N_CONTRACT_SIM_TAC S2N_PRCH_TP_EX S2N_PRCH_TAIL_I s2n_prch_tp3_ilist_I 3
      THEN s2n_prch_tp_fin;
    s2n_prch_tp_fin]);;
(* ------------------------------------------------------------------------- *)
(* Tail P1, from the entry 0x51640: the security policy and the protocol     *)
(* version of a connection without TLS 1.3.                                  *)
(* ------------------------------------------------------------------------- *)

(* the tail P1: from the entry 0x51640                                       *)
let s2n_prch_tp1_new = [`c0:num`; `sv0:byte`; `ntab:num`; `ver:num->int64`;
  `ptab:num->int64`;
               `ftab:num->byte`; `mrv:num->byte`];;

let s2n_prch_tp1_vars = s2n_prch_tp3_vars @ s2n_prch_tp1_new;;

let s2n_prch_tp1_tab1 =
 `!i. i <= ntab
      ==> read (memory :> bytes64
            (word(pc + data_security_policy_selection + 24 * i))) s =
          (ver:num->int64) i`;;

let s2n_prch_tp1_tab2 =
 `!i. i < ntab
      ==> read (memory :> bytes64
            (word(pc + data_security_policy_selection + 24 * i + 8))) s =
          (ptab:num->int64) i /\
          read (memory :> bytes8
            (word(pc + data_security_policy_selection + 24 * i + 16))) s =
          (ftab:num->byte) i`;;

let s2n_prch_tp1_mrv =
 `!j. j < val (ncs:int16)
      ==> read (memory :> bytes64 (word_add (suites:int64) (word(8 * j)))) s =
          (cs:num->int64) j /\
          read (memory :> bytes8 (word_add (cs j) (word s2n_sps_min_version)))
            s =
          (mrv:num->byte) j`;;

let s2n_prch_tp1_c162 = `read (memory :> bytes8 (word_add conn (word 162))) s =
  (sv0:byte)`;;

let s2n_prch_tp1_o0 = el 0 s2n_prch_ti_other_atoms;;

let s2n_prch_tp1_o25 = el 25 s2n_prch_ti_other_atoms;;

let s2n_prch_tp1_o32 = el 32 s2n_prch_ti_other_atoms;;

let s2n_prch_tp1_o35 = el 35 s2n_prch_ti_other_atoms;;

let s2n_prch_tp1_o36 = el 36 s2n_prch_ti_other_atoms;;

let s2n_prch_tp1_o37 = el 37 s2n_prch_ti_other_atoms;;

let s2n_prch_tp1_gots = [el 4 s2n_prch_ti_other_atoms; el 22
  s2n_prch_ti_other_atoms; el 23 s2n_prch_ti_other_atoms];;

let s2n_prch_tp1_c4 = el 4 s2n_prch_ti_conn_atoms;;

let s2n_prch_tp1_c12 = el 12 s2n_prch_ti_conn_atoms;;

let s2n_prch_tp1_c5 = el 5 s2n_prch_ti_conn_atoms;;

let s2n_prch_tp1_P = filter (fun t -> not(mem t s2n_prch_ti_saved) && t <>
  s2n_prch_tp1_o0) (s2n_prch_tp3_J @ [s2n_prch_tp_ecc_a1]);;

let s2n_prch_tp1_pre_atoms = s2n_prch_tp1_P @ [s2n_prch_tp1_tab1;
  s2n_prch_tp1_tab2; s2n_prch_tp1_mrv; s2n_prch_tp1_c4; s2n_prch_tp1_c12;
  s2n_prch_tp1_c5; s2n_prch_tp1_c162];;

let s2n_prch_tp1_all_atoms = s2n_prch_tp1_pre_atoms @ s2n_prch_ti_saved @
  [s2n_prch_tp1_o0];;

(* registers                                                                 *)
let s2n_prch_tp1_regs_entry_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x51640) /\
  read SP s = word_add stackpointer (word 64) /\
  read X30 s = returnaddress /\
  read X0 s = conn /\
  read X19 s = x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init /\
  read (memory :> bytes(conn,4280)) s = (c0:num)`;;

let s2n_prch_tp1_regs_mid_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x517d4) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read (memory :> bytes(conn,4280)) s = (c0:num)`;;

(* the clamped contents and the choice                                       *)
let s2n_prch_tp1_sps = `s2n_sps_supports_tls13_gcc13_O2
   (if (override:int64) = word 0 then (cpolicy:int64) else override)
   ntab ptab ftab cp ncs mrv`;;

let s2n_prch_tp1_clamp = `(if val (sv0:byte) <= 33 then val sv0 else 33)`;;

let s2n_prch_tp1_cci_def =
  subst [s2n_prch_tp1_sps,`SPS:bool`; s2n_prch_tp1_clamp,`CL:num`]
 `(cci:num) = (if (SPS:bool) then (c0:num)
               else s2n_prch_splice_gcc13_O2 c0 0 4280
                      [(162,2,(CL:num) + 256 * CL)])`;;

let s2n_prch_tp1_ccx = rhs s2n_prch_tp1_cci_def;;

(* S_P1ab: the prologue, the checks, s2n_connection_get_security_policy and  *)
(* s2n_connection_supports_tls13                                             *)
let s2n_prch_tp1ab_atoms = [s2n_prch_tp1_c5; s2n_prch_tp1_o25; s2n_prch_tp1_c4;
  s2n_prch_tp1_c12; s2n_prch_tp1_o32] @ s2n_prch_tp1_gots;;

let s2n_prch_tp1ab_psi = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_tp1_regs_entry_text @ s2n_prch_tp1ab_atoms));;

let s2n_prch_tp1ab_qsi = mk_abs(s2n_prch_td_s, list_mk_conj (tl(conjuncts
  s2n_prch_tp1_regs_mid_text) @
  s2n_prch_ti_saved @ [s2n_prch_tp1_o0]));;

let s2n_prch_tp1ab_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64);
             memory :> bytes(stackpointer,64);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* S_P1c: s2n_security_policy_supports_tls13 and the clamp                   *)
let s2n_prch_tp1c_atoms = [s2n_prch_tp1_o0; s2n_prch_tp1_tab1;
  s2n_prch_tp1_tab2; s2n_prch_tp1_o35; s2n_prch_tp1_o36; s2n_prch_tp1_o37;
  s2n_prch_tp1_mrv;
                  s2n_prch_tp1_c162];;

let s2n_prch_tp1c_psi = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_tp1_regs_mid_text @ s2n_prch_tp1c_atoms));;

let s2n_prch_tp1c_qsi = mk_abs(s2n_prch_td_s, list_mk_conj [
  `read PC s = word(pc + 0x516a4)`; `read SP s = stackpointer`;
  `read X19 s = conn`;
  mk_eq(`read (memory :> bytes(conn,4280)) s`, s2n_prch_tp1_ccx)]);;

let s2n_prch_tp1c_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X30] ,,
  MAYCHANGE [memory :> bytes(word_add conn (word 162),2);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* the pure facts                                                            *)
let s2n_prch_tp1_pure_new =
 [`~((ocs:int64) = word 0)`;
  `(ver:num->int64) ntab = word 0`;
  `!i. i < ntab ==> ~((ver:num->int64) i = word 0)`;
  `ntab <= 216`;
  `~((if (override:int64) = word 0 then (cpolicy:int64) else override) = word
    0)`;
  `~(word_add (stackpointer:int64) (word 48) = word 0)`;
  s2n_prch_tp1_cci_def];;

let s2n_prch_tp1_pure = s2n_prch_td_dedup (filter (fun t -> not(mem t
  [s2n_prch_tp3_eq_cfg; s2n_prch_tp3_eq_ovr])) s2n_prch_tp3_pure_T @
  s2n_prch_tp1_pure_new);;

let s2n_prch_tp1_pure_seg = filter (fun t -> t <> s2n_prch_tp1_cci_def)
  s2n_prch_tp1_pure;;

let S2N_PRCH_SEG_P1AB_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp1_vars s2n_prch_tp1_pure_seg
    s2n_prch_tp1ab_psi s2n_prch_tp1ab_qsi s2n_prch_tp1ab_c in fun () -> t;;

let S2N_PRCH_SEG_P1C_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp1_vars s2n_prch_tp1_pure_seg
    s2n_prch_tp1c_psi s2n_prch_tp1c_qsi s2n_prch_tp1c_c in fun () -> t;;

let S2N_PRCH_TP_GSP_THM =
  S2N_CONNECTION_GET_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PRCH_TP_SUP_THM =
  S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PRCH_TP_PSUP_THM =
  S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_prch_tp1_gsp_ilist =
 [`conn:int64`; `word_add stackpointer (word 48):int64`; `config:int64`;
  `override:int64`; `cpolicy:int64`; `pc:num`; `read X30 s:int64`;
  `read SP s:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`];;

let s2n_prch_tp1_sup_ilist =
 [`conn:int64`; `pc:num`; `read X30 s:int64`; `read SP s:int64`; `tga:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_prch_tp1_psup_ilist =
 [`(if (override:int64) = word 0 then (cpolicy:int64) else override)`;
  `ntab:num`; `ver:num->int64`; `ptab:num->int64`; `ftab:num->byte`;
  `cp:int64`; `ncs:int16`; `suites:int64`; `cs:num->int64`;
  `mrv:num->byte`; `pc:num`; `read X30 s:int64`];;

let s2n_prch_tp1_sps_pol = `s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab ftab
  cp ncs mrv`;;

let S2N_PRCH_TP1_GAPS =
  S2N_PRCH_REGION_FACT `s0:armstate` `conn:int64` 4280 `c0:num` 0 162 THEN
  S2N_PRCH_REGION_FACT `s0:armstate` `conn:int64` 4280 `c0:num` 164 4116;;

let S2N_PRCH_TP1_CLAMP_TAC =
  REWRITE_TAC S2N_PRCH_VB_GSYM THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sv0:byte`,`bq0:byte`) THEN GEN_TAC THEN
  SUBGOAL_THEN `val (bq0:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `bq0:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
     CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let n = `n:num` and b = `bq0:byte` in
    let gn = vsubst [mk_comb(`word:num->byte`,n),b] w in
    let stmt = mk_forall(n, mk_imp(`n < 256`, gn)) in
    SUBGOAL_THEN stmt ASSUME_TAC THENL
     [CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
      CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
        INT_RED_CONV)) THEN
      REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `val (bq0:byte)` o check (fun th -> concl th
        = stmt)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[WORD_VAL]]);;

let S2N_PRCH_SEG_P1AB = prove(S2N_PRCH_SEG_P1AB_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_TP_START THEN
  ABBREV_TAC `pol:int64 = (if (override:int64) = word 0 then (cpolicy:int64)
    else override)` THEN
  ARM_STEPS_TAC S2N_PRCH_TP_EX (1--12) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TP_EX, S2N_PRCH_TP_GSP_THM)
     s2n_prch_tp1_gsp_ilist 13 THEN
  ARM_STEPS_TAC S2N_PRCH_TP_EX (14--16) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TP_EX, S2N_PRCH_TP_SUP_THM)
     s2n_prch_tp1_sup_ilist 17 THEN
  ARM_STEPS_TAC S2N_PRCH_TP_EX [18] THEN S2N_PRCH_TP_FIN);;

let S2N_PRCH_TP1_SPLICE_FULL =
  MATCH_MP_TAC S2N_PRCH_SPLICE_STATE THEN S2N_PRCH_OK_NORM THEN REPEAT CONJ_TAC
    THEN
  FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
         S2N_PRCH_TP1_CLAMP_TAC THEN NO_TAC;
         W(fun (asl,w) ->
           Printf.printf "SPLICE UNSOLVED: %s\n%!" (string_of_term w);
             NO_TAC)];;

let S2N_PRCH_SEG_P1C = prove(S2N_PRCH_SEG_P1C_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
    S2N_PRCH_TP_START THEN
  S2N_PRCH_TP1_GAPS THEN
  ABBREV_TAC `pol:int64 = (if (override:int64) = word 0 then (cpolicy:int64)
    else override)` THEN
  ARM_STEPS_TAC S2N_PRCH_TP_EX (1--2) THEN
  (ASM_CASES_TAC s2n_prch_tp1_sps_pol THENL
    [S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TP_EX, S2N_PRCH_TP_PSUP_THM)
        s2n_prch_tp1_psup_ilist 3 THEN
     ARM_STEPS_TAC S2N_PRCH_TP_EX (4--5) THEN S2N_PRCH_TP_FIN;
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PRCH_TP_EX, S2N_PRCH_TP_PSUP_THM)
        s2n_prch_tp1_psup_ilist 3 THEN
     ARM_STEPS_TAC S2N_PRCH_TP_EX (4--13) THEN S2N_PRCH_TP_FIN THEN
       S2N_PRCH_TP1_SPLICE_FULL]));;

(* S_P1AB' and S_P1C': the segments with the kept atoms                      *)
let S2N_PRCH_TP_KEPT_TAC2 pre keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN pre THEN
  S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_PRCH_KEPT_PREP THEN S2N_PRCH_TP_ATOM_TAC2 keeps vars frame;;

let s2n_prch_tp1ab_J = s2n_prch_tp1_pre_atoms;;

let s2n_prch_tp1c_J = filter (fun t -> t <> s2n_prch_tp1_c162)
  s2n_prch_tp1_all_atoms;;

let s2n_prch_tp1ab_pre' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tp1ab_psi), list_mk_conj s2n_prch_tp1ab_J));;

let s2n_prch_tp1ab_post' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tp1ab_qsi), list_mk_conj s2n_prch_tp1ab_J));;

let s2n_prch_tp1c_pre' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tp1c_psi), list_mk_conj s2n_prch_tp1c_J));;

let s2n_prch_tp1c_post' = mk_abs(s2n_prch_td_s, mk_conj(snd(dest_abs
  s2n_prch_tp1c_qsi), list_mk_conj s2n_prch_tp1c_J));;

let S2N_PRCH_SEG_P1AB'_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp1_vars s2n_prch_tp1_pure_seg
    s2n_prch_tp1ab_pre' s2n_prch_tp1ab_post' s2n_prch_tp1ab_c in fun () -> t;;

let S2N_PRCH_SEG_P1C'_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp1_vars s2n_prch_tp1_pure_seg
    s2n_prch_tp1c_pre' s2n_prch_tp1c_post' s2n_prch_tp1c_c in fun () -> t;;

let S2N_PRCH_SEG_P1AB_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_tp1ab_c;;

let S2N_PRCH_SEG_P1C_KEEPS = s2n_prch_mk_keep_lemmas s2n_prch_tp1c_c;;

let s2n_prch_tp1ab_J_abs = mk_abs(s2n_prch_td_s, list_mk_conj
  s2n_prch_tp1ab_J);;

let s2n_prch_tp1c_J_abs = mk_abs(s2n_prch_td_s, list_mk_conj s2n_prch_tp1c_J);;

let S2N_PRCH_TP1_PRE = S2N_PRCH_TI_NZ_TAC;;

let S2N_PRCH_SEG_P1AB' = prove(S2N_PRCH_SEG_P1AB'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_tp1ab_psi;
                                   s2n_prch_tp1ab_qsi; s2n_prch_tp1ab_c;
                                     s2n_prch_tp1ab_J_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_TP_KEPT_TAC2 S2N_PRCH_TP1_PRE S2N_PRCH_SEG_P1AB_KEEPS
     s2n_prch_tp1_vars s2n_prch_tp1ab_c;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_tp1_vars S2N_PRCH_SEG_P1AB) THEN
        ASM_REWRITE_TAC[])]);;

let S2N_PRCH_SEG_P1C' = prove(S2N_PRCH_SEG_P1C'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_prch_tp1c_psi;
                                   s2n_prch_tp1c_qsi; s2n_prch_tp1c_c;
                                     s2n_prch_tp1c_J_abs]
                            ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PRCH_TP_KEPT_TAC2 S2N_PRCH_TP1_PRE S2N_PRCH_SEG_P1C_KEEPS
     s2n_prch_tp1_vars s2n_prch_tp1c_c;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_prch_tp1_vars S2N_PRCH_SEG_P1C) THEN
        ASM_REWRITE_TAC[])]);;

(* the tail P1                                                               *)
let s2n_prch_tp1_pre_T = mk_abs(s2n_prch_td_s, list_mk_conj (conjuncts
  s2n_prch_tp1_regs_entry_text @ s2n_prch_tp1_pre_atoms));;

let s2n_prch_tp1_post_T = s2n_prch_tp3_post_T;;

let s2n_prch_tp1_c_T =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(stackpointer,64);
             memory :> bytes(conn,4280);
             memory :> bytes(sec,8);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PRCH_TAIL_P1_STMT_FN =
  let t = s2n_prch_tp_mk_stmt_p s2n_prch_tp1_vars s2n_prch_tp1_pure
    s2n_prch_tp1_pre_T s2n_prch_tp1_post_T s2n_prch_tp1_c_T in fun () -> t;;

let s2n_prch_tp1_saved_def = ref TRUTH;;

let s2n_prch_tp1_eq_tac k eqt =
  SUBGOAL_THEN eqt ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `cci:num`; k; `s2:armstate`]
     S2N_PRCH_F64) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC;
                    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC];;

let s2n_prch_tp1_ilist_ab = S2N_PRCH_ILIST S2N_PRCH_SEG_P1AB';;

let s2n_prch_tp1_ilist_c = S2N_PRCH_ILIST S2N_PRCH_SEG_P1C';;

let s2n_prch_tp1_ilist_p3 = S2N_PRCH_ILIST S2N_PRCH_TAIL_P3;;

let S2N_PRCH_TAIL_P1 = prove(S2N_PRCH_TAIL_P1_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PRCH_EXPAND_COPIES THEN S2N_PRCH_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PRCH_UNGUARD THEN
  SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN s2n_prch_tp1_cci_def (fun th -> s2n_prch_tp1_saved_def := th;
    ALL_TAC) THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TP_EX S2N_PRCH_SEG_P1AB' s2n_prch_tp1_ilist_ab
    1 THEN
  S2N_PRCH_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TP_EX S2N_PRCH_SEG_P1C' s2n_prch_tp1_ilist_c 2
    THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = s2n_prch_tp1_ccx
    then ASSUME_TAC(REWRITE_RULE[GSYM !s2n_prch_tp1_saved_def] th) else NO_TAC)
      THEN
  s2n_prch_tp1_eq_tac `8` s2n_prch_tp3_eq_cfg THEN s2n_prch_tp1_eq_tac `16`
    s2n_prch_tp3_eq_ovr THEN
  S2N_CONTRACT_SIM_TAC S2N_PRCH_TP_EX S2N_PRCH_TAIL_P3 s2n_prch_tp1_ilist_p3 3
    THEN s2n_prch_tp_fin);;

(* ------------------------------------------------------------------------- *)
(* The theorem: the tail P1 for the statement of the spec file, where the    *)
(* terms that occur many times are abbreviated: the equations of the         *)
(* abbreviations are substituted, and the tail P1 applies to the rest.       *)
(* ------------------------------------------------------------------------- *)

let S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let vs = fst(strip_forall(concl S2N_PRCH_TAIL_P1)) in
  let abbrevs = ["wins1"; "pol"; "wins2"; "flg1"; "wins3"; "res_a"; "wins4";
                 "wins5"; "wins6"; "wins7"; "vmin"; "ccx"; "vact"; "res_v"] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MAP_EVERY (fun nm ->
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && is_var(lhs c) && fst(dest_var(lhs c)) = nm
      then SUBST_ALL_TAC th else NO_TAC)) abbrevs THEN
  MP_TAC(SPECL vs S2N_PRCH_TAIL_P1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;
