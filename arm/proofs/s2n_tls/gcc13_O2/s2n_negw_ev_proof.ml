(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the obligation S2N_NEGW_OBL_EV_R of the wrapper s2n_negotiate    *)
(* (statement in s2n_negw_ev_spec.ml). The facts of the invariant at the     *)
(* state s after the call of the driver are collected as small lemmas (the   *)
(* decoded parts of the invariant: the keys, the heap, the suite, the        *)
(* choice and the configuration parts, the environment), the strings of the  *)
(* four curve names are read from the image, and the geometry of the         *)
(* regions comes from the lemmas of the glue (the live blocks and the        *)
(* objects of the image are apart from the window W of the wrapper). The     *)
(* statement at s (S2N_NEV_EV_AT) and the blindness of s2n_negw_ev to a      *)
(* change of the state in W (S2N_NEV_EV_AGREE) give the obligation.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_ev_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "common/tls13_server_nfin.ml";;

(* ------------------------------------------------------------------------- *)
(* The trace of a connection whose handshake is complete has messages (the   *)
(* choice part of the invariant is about the connection once a message is    *)
(* in the trace).                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_NEV_MSGS = prove
 (`!P cfg fair_r fair_w (g:tls_ghost) (g':tls_ghost).
     tls_step P cfg fair_r fair_w g g' OcDone
     ==> ~(tls_ev_msgs (APPEND (tls_g_tr g') (tls_g_fl g')) = [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_step; tls_oc_post; tls_inv_st; tls_srv_view] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_SRV_TRACE_NFIN_CONNECTED) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC
   `tls_nfin (tls_ev_msgs (APPEND (tls_g_tr g') (tls_g_fl g'))) = 2` THEN
  ASM_REWRITE_TAC[tls_nfin; FILTER; LENGTH] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Facts of the parts of the invariant.                                      *)
(* ------------------------------------------------------------------------- *)

(* the choice part: the negotiated curve is not NULL *)
let S2N_NEV_CHOICE_CURVE = prove
 (`!cfg conn ms (s:armstate).
     s2n_int_choice cfg conn ms s /\ ~(ms = [])
     ==> ~(read (memory :> bytes64 (word_add conn (word s2n_gc_curve))) s =
           word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the suite part: the cipher suite is a static one, the curve is NULL or *)
(* a curve of the policy *)
let S2N_NEV_SUITE_PARTS = prove
 (`!pc conn (s:armstate).
     s2n_int_suite pc conn s
     ==> EX (\t. read (memory :> bytes64
                  (read (memory :> bytes64
                    (word_add conn (word s2n_connection__secure))) s)) s =
                 word(pc + FST t)) s2n_static_suites_gcc13_O2 /\
         contained (read (memory :> bytes64
                     (read (memory :> bytes64
                       (word_add conn (word s2n_connection__secure))) s)) s,
                    s2n_cipher_suite_size)
                   (word(pc + libs2n_data),libs2n_data_size) /\
         (read (memory :> bytes64 (word_add conn (word s2n_gc_curve))) s =
          word 0 \/
          MEM (read (memory :> bytes64 (word_add conn (word s2n_gc_curve))) s)
              (s2n_pol_curve_list conn s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_suite; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL; WORD_ADD_0]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[]);;

(* the configuration part: the policy is in the image, the curves of the *)
(* policy are static, the KEM group of the connection is NULL *)
let S2N_NEV_CFG_PARTS = prove
 (`!pc conn (s:armstate).
     s2n_cfg_ok pc conn s
     ==> s2n_pol_static pc conn s /\
         ALL (\cu. EX (\t. cu = word(pc + FST t)) s2n_static_curves_gcc13_O2)
             (s2n_pol_curve_list conn s) /\
         read (memory :> bytes64 (word_add conn (word s2n_kgn_kem_group))) s =
         word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_pol_closed; ALL]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_NEV_POLICY_NZ = prove
 (`!pc conn (s:armstate).
     s2n_pol_static pc conn s
     ==> ~(s2n_policy_of conn s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pol_static] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "s2n_pol_regions"))
        (concl th))) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(s2n_policy_of conn (s:armstate),72)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM;
                PAIR_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[SND; FST] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC TAUT);;

let S2N_NEV_POLICY_PARTS = prove
 (`!conn (s:armstate).
     ~(s2n_policy_of conn s = word 0)
     ==> ~(read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__security_policy_override))) s =
           word 0 /\
           read (memory :> bytes64
                  (word_add (read (memory :> bytes64
                              (word_add conn (word s2n_connection__config)))
                              s)
                            (word s2n_config__security_policy))) s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* the table of the named policies *)
let S2N_NEV_TABLE = prove
 (`!pc (s:armstate).
     s2n_lib_static_tab pc s
     ==> (!i. i < 216
              ==> ~(read (memory :> bytes64
                      (word(pc + data_security_policy_selection + 24 * i))) s =
                    word 0)) /\
         read (memory :> bytes64
           (word(pc + data_security_policy_selection + 24 * 216))) s =
         word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_lib_static_tab] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* the keys part and the heap part *)
let S2N_NEV_KEYS_NZ = prove
 (`!P aeadv ka kl conn ms ss (s:armstate).
     s2n_rel_keys P aeadv ka kl conn ms ss s
     ==> ~(read (memory :> bytes64
             (word_add conn (word s2n_connection__secure))) s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rel_keys; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_NEV_SRV_HEAP_SEC = prove
 (`!conn (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_srv_heap conn live h s
     ==> MEM (conn,s2n_connection_size) (live h) /\
         (~(read (memory :> bytes64
              (word_add conn (word s2n_connection__secure))) s = word 0)
          ==> MEM (read (memory :> bytes64
                    (word_add conn (word s2n_connection__secure))) s,
                  s2n_crypto_parameters_size) (live h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* a live block of the allocator is not NULL *)
let S2N_NEV_LIVE_NZ = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (b:int64) n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (b,n) (live h)
     ==> ~(b = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`] o
                check (fun th -> is_forall(concl th) &&
                  (let _,b = strip_forall(concl th) in is_imp b &&
                     (match lhand b with
                        Comb(Comb(Var("heap_repr",_),_),_) -> true
                      | _ -> false)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(b:int64,n:num)`) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Small facts about words and the image.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_NEV_CONTAINED_IMG = prove
 (`!pc a k n. a + k <= n /\ n < 2 EXP 64
              ==> contained (word(pc + a):int64,k) (word pc,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `a:num`; `k:num`; `0`; `n:num`]
           S2N_NEGW_CONTAINED_PC) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LE_0]);;

let S2N_NEV_CONTAINED_SELF = prove
 (`!(a:int64) k n. k <= n /\ n < 2 EXP 64 ==> contained (a,k) (a,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `0`; `k:num`; `n:num`] S2N_NEGW_CONTAINED_OFF) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

let S2N_NEV_WORD_NZ = prove
 (`!pc a. 0 < a /\ pc + a < 2 EXP 64 ==> ~(word(pc + a):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_0; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(pc + a) MOD 2 EXP 64 = pc + a` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let NEV_MEM_OF_DISJ = prove
 (`!(x:int64) (l:int64 list). (x = word 0 \/ MEM x l) /\ ~(x = word 0)
                              ==> MEM x l`,
  MESON_TAC[]);;

let NEV_ALL_MEM = prove
 (`!(P:A->bool) x l. ALL P l /\ MEM x l ==> P x`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The strings of the four curve names, from the bytes of the image: the     *)
(* chunk of read-only data that holds them is loaded, and the bytes from     *)
(* the offset of the string are computed by S2N_NEV_SUB_LIST_CONV, which     *)
(* drops 64 bytes of the explicit list at a time.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_NEV_SUB_LIST_APPEND = prove
 (`!(l:A list) t m n.
     SUB_LIST(m + LENGTH l,n) (APPEND l t) = SUB_LIST(m,n) t`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_NEV_DROP_BLOCK =
  let xs = map (fun i -> mk_var("x"^string_of_int i,`:byte`)) (0--63) in
  let th = ISPECL [mk_list(xs,`:byte`); `t:byte list`; `m:num`; `n:num`]
             S2N_NEV_SUB_LIST_APPEND in
  CONV_RULE(DEPTH_CONV NUM_SUC_CONV) (REWRITE_RULE[LENGTH; APPEND] th);;

let S2N_NEV_SUB_LIST_CONV =
  let c1,c3,c4 = match CONJUNCTS SUB_LIST_CLAUSES with
      [a;_;c;d] -> a,c,d | _ -> failwith "S2N_NEV_SUB_LIST_CONV" in
  let plus = `(+):num->num->num` and n64 = `64` in
  let block_conv tm =
    let k = dest_small_numeral(lhand(rand(rator tm))) in
    let eq = SYM(NUM_ADD_CONV(mk_binop plus (mk_small_numeral(k - 64)) n64)) in
    (LAND_CONV(LAND_CONV(K eq)) THENC REWR_CONV S2N_NEV_DROP_BLOCK) tm in
  let drop_conv = LAND_CONV(LAND_CONV num_CONV) THENC REWR_CONV c3 in
  let rec take_conv tm =
    let n = rand(rand(rator tm)) in
    if n = `0` then REWR_CONV c1 tm
    else (LAND_CONV(RAND_CONV num_CONV) THENC REWR_CONV c4 THENC
          RAND_CONV take_conv) tm in
  fun tm ->
    let th = ref (REFL tm) in
    let k () = dest_small_numeral(lhand(rand(rator(rhs(concl !th))))) in
    while k() >= 64 do th := TRANS !th (block_conv (rhs(concl !th))) done;
    while k() > 0 do th := TRANS !th (drop_conv (rhs(concl !th))) done;
    TRANS !th (take_conv (rhs(concl !th)));;

(* the bytes of the string (with its NUL) at the offset abs_off of the image *)
let s2n_nev_string_thm (abs_off:int) (str:string) =
  let chunk = "gap_98e60" in
  let def = s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk in
  let img = s2n_image_get S2N_TLS_GCC13_O2_IMAGE in
  let base = img.s2n_chunks.(Hashtbl.find img.s2n_index chunk).c_lo in
  let off = abs_off - base in
  let n = String.length str + 1 in
  let nt = mk_small_numeral n in
  let subth =
    (RAND_CONV(REWR_CONV def) THENC S2N_NEV_SUB_LIST_CONV)
    (mk_comb(mk_comb(`SUB_LIST:num#num->byte list->byte list`,
                     mk_pair(mk_small_numeral off,nt)),
             lhs(concl def))) in
  let bytes = String.concat "; "
    (map (fun i -> Printf.sprintf "word %d" (Char.code str.[i]))
         (0--(String.length str - 1)) @ ["word 0"]) in
  let stmt = parse_term (Printf.sprintf
    "!(s:armstate) (pc:num).
       aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc
       ==> read (memory :> bytelist(word(pc + %d),%d)) s = [%s]"
    abs_off n bytes) in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (S2N_TLS_GCC13_O2_DATA_RULE chunk)) THEN
    DISCH_THEN(MP_TAC o SPECL [mk_small_numeral off; nt] o
               MATCH_MP BYTES_LOADED_SUB_LIST) THEN
    REWRITE_TAC[subth; bytes_loaded; LENGTH] THEN
    CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]);;

(* the four names: secp256r1, secp384r1, secp521r1, x25519 *)
let s2n_nev_strings =
  map (fun (a,str) -> (a,str,s2n_nev_string_thm a str))
   [0x9e8f0,"x25519"; 0x9e918,"secp256r1"; 0x9e908,"secp384r1";
    0x9e8f8,"secp521r1"];;

let nev_cnt_th str =
  let (_,_,th) = find (fun (_,s,_) -> s = str) s2n_nev_strings in th;;

(* ------------------------------------------------------------------------- *)
(* The name of the negotiated curve: the slot of the name of each static     *)
(* curve is a relocated pointer to a string of the image.                    *)
(* ------------------------------------------------------------------------- *)

let nev_slot_tac slots =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env" th then
      let rth = find (negw_has_head "elf_relocated")
                     (CONJUNCTS (REWRITE_RULE[s2n_srv_env] th)) in
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at slots) rth))
    else NO_TAC);;

let nev_name_case_tac slot str =
  nev_slot_tac [slot] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhs(concl th)) &&
       fst(dest_var(lhs(concl th))) = "x" then SUBST_ALL_TAC th
    else NO_TAC) THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC (mk_list(map (fun i -> parse_term
    (Printf.sprintf "word %d:byte" (Char.code str.[i])))
    (0--(String.length str - 1)), `:byte`)) THEN
  REWRITE_TAC[LENGTH; APPEND; MEM] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV);;

let nev_name_close str =
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEV_WORD_NZ THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_NEV_CONTAINED_IMG THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP (nev_cnt_th str));
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
    MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN CONV_TAC NUM_REDUCE_CONV];;

let S2N_NEV_NAME = prove
 (`!pc imp hs12 sm12 (s:armstate) (s':armstate) x.
     s2n_srv_env pc imp hs12 sm12 s /\
     aligned_bytes_loaded s' (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     pc + libs2n_size <= 2 EXP 64 /\
     EX (\t. x = word(pc + FST t)) s2n_static_curves_gcc13_O2
     ==> ?cns.
           ~(read (memory :> bytes64 (word_add x (word 8))) s = word 0) /\
           contained (read (memory :> bytes64 (word_add x (word 8))) s,
                      LENGTH cns + 1) (word pc,libs2n_size) /\
           read (memory :> bytelist(read (memory :> bytes64
                 (word_add x (word 8))) s,LENGTH cns + 1)) s' =
           APPEND cns [word 0] /\
           ~MEM (word 0) cns /\
           contained (word_add x (word 8),8)
                     (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_static_curves_gcc13_O2; EX] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST] THEN
  STRIP_TAC THENL
   [nev_name_case_tac 0xf8738 "secp256r1" THEN nev_name_close "secp256r1";
    nev_name_case_tac 0xf8718 "secp384r1" THEN nev_name_close "secp384r1";
    nev_name_case_tac 0xf86f8 "secp521r1" THEN nev_name_close "secp521r1";
    nev_name_case_tac 0xf86d8 "x25519" THEN nev_name_close "x25519"]);;

(* ------------------------------------------------------------------------- *)
(* The key exchange of the static suites: the slot of each is a relocated    *)
(* pointer to one of the four key exchange structs of the data of the image. *)
(* ------------------------------------------------------------------------- *)

let nev_suite_offsets =
  map (fun t -> dest_small_numeral(fst(dest_pair t)) + 32)
      (dest_list(rand(concl s2n_static_suites_gcc13_O2)));;

let S2N_NEV_KEX = prove
 (`!pc imp hs12 sm12 (s:armstate) su.
     s2n_srv_env pc imp hs12 sm12 s /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2
     ==> ~(read (memory :> bytes64
                (word_add su (word s2n_cipher_suite__key_exchange_alg))) s =
           word 0) /\
         contained (read (memory :> bytes64
                     (word_add su
                       (word s2n_cipher_suite__key_exchange_alg))) s,
                    s2n_kex_size)
                   (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  nev_slot_tac nev_suite_offsets THEN
  DISCH_THEN(MAP_EVERY (ASSUME_TAC o REWRITE_RULE[GSYM WORD_ADD]) o
             CONJUNCTS) THEN
  UNDISCH_TAC
   `EX (\t. (su:int64) = word(pc + FST t)) s2n_static_suites_gcc13_O2` THEN
  REWRITE_TAC[s2n_static_suites_gcc13_O2; EX] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhs(concl th)) &&
       fst(dest_var(lhs(concl th))) = "su" then SUBST_ALL_TAC th
    else NO_TAC) THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEV_WORD_NZ THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN CONV_TAC NUM_REDUCE_CONV]));;

(* the cipher suite is not NULL *)
let S2N_NEV_SUITE_NZ = prove
 (`!pc (su:int64).
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2
     ==> ~(su = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `EX (\t. (su:int64) = word(pc + FST t)) s2n_static_suites_gcc13_O2` THEN
  REWRITE_TAC[s2n_static_suites_gcc13_O2; EX] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhs(concl th)) &&
       fst(dest_var(lhs(concl th))) = "su" then SUBST_ALL_TAC th
    else NO_TAC) THEN
  MATCH_MP_TAC S2N_NEV_WORD_NZ THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Geometry. The reads of s2n_negw_ev at the connection avoid the flag and   *)
(* the embedded event (S2N_NEV_CONN_WIN); a region that is safe (apart from  *)
(* the stack window, the connection, the thread-local block and errno) is    *)
(* apart from the window W of the wrapper (S2N_NEV_SAFE_WIN); the objects of *)
(* the image and of its data (S2N_NEV_SAFE_STATIC) and the live blocks other *)
(* than the connection (S2N_NEV_SAFE_LIVE) are safe.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_NEV_NONOV_OFF = prove
 (`!(x:int64) a m b n.
     (a + m <= b \/ b + n <= a) /\ a + m < 2 EXP 64 /\ b + n < 2 EXP 64
     ==> nonoverlapping (word_add x (word a),m) (word_add x (word b),n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_64_OFFSET_BOTH THEN ASM_ARITH_TAC);;

let S2N_NEV_CONN_WIN = prove
 (`!pc sp conn tlsb ea el eloc k m.
     s2n_negw_geom pc sp conn tlsb ea el eloc /\
     (k + m <= 4114 \/ 4115 <= k /\ k + m <= 4216)
     ==> ALL (nonoverlapping (word_add conn (word k),m))
             (s2n_negw_win sp conn tlsb eloc)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_negw_geom; s2n_negw_win; ALL] THEN
  STRIP_TAC THEN
  (SUBGOAL_THEN `k + m <= s2n_connection_size` ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `contained (word_add (conn:int64) (word k),m)
                           (conn,s2n_connection_size)` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_ARITH_TAC;
     ALL_TAC] THEN
   REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
     EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC S2N_NEV_NONOV_OFF THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_ARITH_TAC;
     MATCH_MP_TAC S2N_NEV_NONOV_OFF THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_ARITH_TAC;
     MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
     EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[] THEN
     ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
     EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[] THEN
     ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]]));;

let nev_acc_tac =
  FIRST_ASSUM(fun th -> ACCEPT_TAC th ORELSE
                        ACCEPT_TAC(ONCE_REWRITE_RULE[S2N_NEGW_NONOV_SYM] th));;

let S2N_NEV_SAFE_WIN = prove
 (`!sp conn tlsb eloc (x:int64#num) (y:int64#num).
     s2n_nev_safe sp conn tlsb eloc x /\ contained y x
     ==> ALL (nonoverlapping y) (s2n_negw_win sp conn tlsb eloc)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_nev_safe; s2n_negw_win; ALL] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN nev_acc_tac;
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
      nev_acc_tac];
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
      nev_acc_tac];
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN nev_acc_tac;
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN nev_acc_tac]);;

let S2N_NEV_SAFE_STATIC = prove
 (`!pc sp conn tlsb ea el eloc (x:int64#num).
     s2n_negw_geom pc sp conn tlsb ea el eloc /\
     EX (contained x)
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size]
     ==> s2n_nev_safe sp conn tlsb eloc x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_nev_safe; s2n_negw_geom; EX; ALL] THEN
  STRIP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word pc:int64,libs2n_size)` THEN ASM_REWRITE_TAC[] THEN
    nev_acc_tac;
    REPEAT CONJ_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size)` THEN
    ASM_REWRITE_TAC[] THEN nev_acc_tac]);;

let S2N_NEV_SAFE_LIVE = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (stackpointer:int64) sk (tlsb:int64) (eloc:int64) (conn:int64)
    (b:int64) n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h) /\
     MEM (b,n) (live h) /\ ~(n = s2n_connection_size) /\
     ALL (nonoverlapping (word_sub stackpointer (word (sk + 131072)),
                          sk + 131072)) regions /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) regions /\
     ALL (nonoverlapping (eloc,4)) regions /\
     sk + 131072 <= val stackpointer
     ==> s2n_nev_safe stackpointer conn tlsb eloc (b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_nev_safe; ALL] THEN
  SUBGOAL_THEN `EX (contained (b:int64,n)) (regions:(int64#num)list)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_LIVE_CONTAINED THEN
    MAP_EVERY EXISTS_TAC
     [`align:num`; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `h:H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (conn:int64,s2n_connection_size) (b:int64,n)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC S2N_NEGW_LIVE_PAIRWISE THEN
    MAP_EVERY EXISTS_TAC
     [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
    EXISTS_TAC `(word_sub (stackpointer:int64) (word (sk + 131072)),
                 sk + 131072)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_STACK_SUB THEN
    MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The geometry from the environment of the statement (the variables of the  *)
(* statement of s2n_negotiate, the heap and the state as in the glue).       *)
(* ------------------------------------------------------------------------- *)

let nev_h' = mk_var("h'", type_of (negw_V "h"));;
let nev_vs' = map (fun v -> if v = negw_V "h" then nev_h' else v) wr_vs;;

let S2N_NEV_BOUNDS_OF_ENV_STMT =
  list_mk_forall(wr_vs, mk_imp(wr_env,
    `pc + libs2n_size <= 2 EXP 64 /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64`));;

let S2N_NEV_BOUNDS_OF_ENV = prove(S2N_NEV_BOUNDS_OF_ENV_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_stack; s2n_srv_env_lib;
              s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS; ALL;
              ALL_APPEND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_NEV_LIVE_SAFE_OF_ENV_STMT =
  let vs = wr_vs @ [`b0:int64`; `n0:num`; `s:armstate`] in
  let hyp = mk_conj(wr_env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h) /\
    MEM (b0:int64,n0:num) (live h) /\ ~(n0 = s2n_connection_size)`) in
  list_mk_forall(vs, mk_imp(hyp,
    `s2n_nev_safe stackpointer conn tlsb eloc (b0:int64,n0:num)`));;

let S2N_NEV_LIVE_SAFE_OF_ENV = prove(S2N_NEV_LIVE_SAFE_OF_ENV_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env_hyp" th then
      MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_stack; s2n_srv_env_lib;
              s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS; ALL;
              ALL_APPEND] th)
    else NO_TAC) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC S2N_NEV_SAFE_LIVE THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
    `sk:num`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_NEV_LIVE_NZ_OF_ENV_STMT =
  let vs = wr_vs @ [`b0:int64`; `n0:num`; `s:armstate`] in
  let hyp = mk_conj(wr_env, `(heap_repr:H->armstate->bool) (h:H) s /\
    MEM (b0:int64,n0:num) ((live:H->(int64#num)list) h)`) in
  list_mk_forall(vs, mk_imp(hyp, `~(b0:int64 = word 0)`));;

let S2N_NEV_LIVE_NZ_OF_ENV = prove(S2N_NEV_LIVE_NZ_OF_ENV_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env_hyp" th then
      MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib] th)
    else NO_TAC) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC S2N_NEV_LIVE_NZ THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`;
    `free:H->int64->H`; `h:H`; `s:armstate`; `n0:num`] THEN
  ASM_REWRITE_TAC[]);;

(* the table of the named policies and the image are apart from W *)
let S2N_NEV_TABLE_WIN_OF_ENV_STMT =
  let vs = wr_vs @ [`s:armstate`] in
  let hyp = mk_conj(wr_env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  list_mk_forall(vs, mk_imp(hyp,
    `ALL (nonoverlapping (word(pc + data_security_policy_selection),
                          24 * 217))
         (s2n_negw_win stackpointer conn tlsb eloc)`));;

let S2N_NEV_TABLE_WIN_OF_ENV = prove(S2N_NEV_TABLE_WIN_OF_ENV_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL (wr_vs @ [`s:armstate`]) S2N_NEGW_STATIC_OF_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[s2n_negw_static] THEN STRIP_TAC] THEN
  MATCH_MP_TAC S2N_NEGW_SUB_NONOV THEN
  EXISTS_TAC `[word pc:int64,libs2n_size; word(pc + libs2n_data):int64,
               libs2n_data_size; (ea:int64),el]` THEN
  ASM_REWRITE_TAC[EX] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_NEV_IMAGE_WIN_OF_ENV_STMT =
  let vs = wr_vs @ [`s:armstate`] in
  let hyp = mk_conj(wr_env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  list_mk_forall(vs, mk_imp(hyp,
    `ALL (nonoverlapping (word pc:int64,libs2n_size))
         (s2n_negw_win stackpointer conn tlsb eloc)`));;

let S2N_NEV_IMAGE_WIN_OF_ENV = prove(S2N_NEV_IMAGE_WIN_OF_ENV_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL (wr_vs @ [`s:armstate`]) S2N_NEGW_STATIC_OF_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[s2n_negw_static] THEN STRIP_TAC] THEN
  MATCH_MP_TAC S2N_NEGW_SUB_NONOV THEN
  EXISTS_TAC `[word pc:int64,libs2n_size; word(pc + libs2n_data):int64,
               libs2n_data_size; (ea:int64),el]` THEN
  ASM_REWRITE_TAC[EX; CONTAINED_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The readings of s2n_negw_ev are unchanged when the state changes in W:    *)
(* the transfer lemmas, each from the apartness of the region that is read.  *)
(* ------------------------------------------------------------------------- *)

let S2N_NEV_XFER_SAFE64 = prove
 (`!sp conn tlsb eloc (x:int64#num) (a:int64) (s:armstate) (s':armstate).
     s2n_negw_agree (s2n_negw_win sp conn tlsb eloc) s s' /\
     s2n_nev_safe sp conn tlsb eloc x /\ contained (a,8) x
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_READ64 THEN
  EXISTS_TAC `s2n_negw_win sp conn tlsb eloc` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEV_SAFE_WIN THEN EXISTS_TAC `x:int64#num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_NEV_XFER_SAFELIST = prove
 (`!sp conn tlsb eloc (x:int64#num) (a:int64) n (s:armstate) (s':armstate).
     s2n_negw_agree (s2n_negw_win sp conn tlsb eloc) s s' /\
     s2n_nev_safe sp conn tlsb eloc x /\ contained (a,n) x
     ==> read (memory :> bytelist(a,n)) s' =
         read (memory :> bytelist(a,n)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RDLIST] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN
  EXISTS_TAC `s2n_negw_win sp conn tlsb eloc` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEV_SAFE_WIN THEN EXISTS_TAC `x:int64#num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_NEV_XFER_CONN64 = prove
 (`!pc sp conn tlsb ea el eloc k (s:armstate) (s':armstate).
     s2n_negw_agree (s2n_negw_win sp conn tlsb eloc) s s' /\
     s2n_negw_geom pc sp conn tlsb ea el eloc /\
     (k + 8 <= 4114 \/ 4115 <= k /\ k + 8 <= 4216)
     ==> read (memory :> bytes64 (word_add conn (word k))) s' =
         read (memory :> bytes64 (word_add conn (word k))) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_READ64 THEN
  EXISTS_TAC `s2n_negw_win sp conn tlsb eloc` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEV_CONN_WIN THEN EXISTS_TAC `pc:num` THEN
  MAP_EVERY EXISTS_TAC [`ea:int64`; `el:num`] THEN ASM_REWRITE_TAC[]);;

let S2N_NEV_XFER_CONN32 = prove
 (`!pc sp conn tlsb ea el eloc k (s:armstate) (s':armstate).
     s2n_negw_agree (s2n_negw_win sp conn tlsb eloc) s s' /\
     s2n_negw_geom pc sp conn tlsb ea el eloc /\
     (k + 4 <= 4114 \/ 4115 <= k /\ k + 4 <= 4216)
     ==> read (memory :> bytes32 (word_add conn (word k))) s' =
         read (memory :> bytes32 (word_add conn (word k))) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_READ32 THEN
  EXISTS_TAC `s2n_negw_win sp conn tlsb eloc` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEV_CONN_WIN THEN EXISTS_TAC `pc:num` THEN
  MAP_EVERY EXISTS_TAC [`ea:int64`; `el:num`] THEN ASM_REWRITE_TAC[]);;

let S2N_NEV_XFER_CONN8 = prove
 (`!pc sp conn tlsb ea el eloc k (s:armstate) (s':armstate).
     s2n_negw_agree (s2n_negw_win sp conn tlsb eloc) s s' /\
     s2n_negw_geom pc sp conn tlsb ea el eloc /\
     (k + 1 <= 4114 \/ 4115 <= k /\ k + 1 <= 4216)
     ==> read (memory :> bytes8 (word_add conn (word k))) s' =
         read (memory :> bytes8 (word_add conn (word k))) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_READ8 THEN
  EXISTS_TAC `s2n_negw_win sp conn tlsb eloc` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEV_CONN_WIN THEN EXISTS_TAC `pc:num` THEN
  MAP_EVERY EXISTS_TAC [`ea:int64`; `el:num`] THEN ASM_REWRITE_TAC[]);;

let S2N_NEV_XFER_TABLE0 = prove
 (`!sp conn tlsb eloc pc i (s:armstate) (s':armstate).
     s2n_negw_agree (s2n_negw_win sp conn tlsb eloc) s s' /\
     ALL (nonoverlapping (word(pc + data_security_policy_selection),24 * 217))
         (s2n_negw_win sp conn tlsb eloc) /\
     i <= 216
     ==> read (memory :> bytes64
           (word(pc + data_security_policy_selection + 24 * i))) s' =
         read (memory :> bytes64
           (word(pc + data_security_policy_selection + 24 * i))) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_READ64 THEN
  EXISTS_TAC `s2n_negw_win sp conn tlsb eloc` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
  EXISTS_TAC `(word(pc + data_security_policy_selection):int64,24 * 217)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_NEV_XFER_TABLE8 = prove
 (`!sp conn tlsb eloc pc i (s:armstate) (s':armstate).
     s2n_negw_agree (s2n_negw_win sp conn tlsb eloc) s s' /\
     ALL (nonoverlapping (word(pc + data_security_policy_selection),24 * 217))
         (s2n_negw_win sp conn tlsb eloc) /\
     i <= 216
     ==> read (memory :> bytes64
           (word(pc + data_security_policy_selection + 24 * i + 8))) s' =
         read (memory :> bytes64
           (word(pc + data_security_policy_selection + 24 * i + 8))) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_READ64 THEN
  EXISTS_TAC `s2n_negw_win sp conn tlsb eloc` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
  EXISTS_TAC `(word(pc + data_security_policy_selection):int64,24 * 217)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* the image loaded at s' is loaded at s too *)
let S2N_NEV_ALIGNED_AGREE = prove
 (`!pc (W:(int64#num)list) (s:armstate) (s':armstate).
     s2n_negw_agree W s s' /\
     ALL (nonoverlapping (word pc:int64,libs2n_size)) W /\
     aligned_bytes_loaded s' (word pc) s2n_tls_libs2n_gcc13_O2_mc
     ==> aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `aligned_bytes_loaded s' (word pc) s2n_tls_libs2n_gcc13_O2_mc` THEN
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES;
              LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word pc:int64,846976)) s' =
    read (memory :> bytes(word pc:int64,846976)) s`
  (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tactics of the two parts. The reads of the statement are built from       *)
(* strings (the witnesses of s2n_negw_ev are the readings at a state).       *)
(* ------------------------------------------------------------------------- *)

let nev_rd w a st =
  "read (memory :> bytes" ^ w ^ " (" ^ a ^ ")) (" ^ st ^ ")";;
(* (a layout name alone under word needs no parentheses: word(NAME) leaves
   it a free variable, word NAME and word(NAME + 8) are numerals) *)
let nev_off a k =
  "word_add (" ^ a ^ ") (" ^
  (if String.contains k ' ' then "word(" ^ k ^ ")" else "word " ^ k) ^ ")";;

(* the readings at the state st: the crypto parameters, the suite, ... *)
let nev_sec st =
  nev_rd "64" (nev_off "conn:int64" "s2n_connection__secure") st;;
let nev_cs st = nev_rd "64" (nev_sec st) st;;
let nev_kex st =
  nev_rd "64" (nev_off (nev_cs st) "s2n_cipher_suite__key_exchange_alg") st;;
let nev_cur st = nev_rd "64" (nev_off "conn:int64" "s2n_gc_curve") st;;
let nev_cname st =
  nev_rd "64" (nev_off (nev_cur st) "s2n_ecc_named_curve__name") st;;
let nev_cfg st =
  nev_rd "64" (nev_off "conn:int64" "s2n_connection__config") st;;

let nev_s = "s:armstate";;

(* the witnesses of s2n_negw_ev at the state s: the readings *)
let nev_at_witnesses =
  map parse_term
   [nev_rd "8" (nev_off "conn:int64" "s2n_connection__actual_protocol_version")
      nev_s;
    nev_sec nev_s;
    nev_cs nev_s;
    nev_rd "64" (nev_off (nev_cs nev_s) "s2n_cipher_suite__name") nev_s;
    nev_kex nev_s;
    nev_rd "64" (nev_off (nev_kex nev_s) "s2n_kex__hybrid") nev_s;
    nev_rd "64" (nev_off (nev_kex nev_s) "s2n_kex__hybrid + 8") nev_s;
    nev_cur nev_s;
    nev_cname nev_s;
    "cns:byte list";
    nev_rd "32" (nev_off "conn:int64"
      "s2n_connection__handshake__handshake_type") nev_s;
    nev_cfg nev_s;
    nev_rd "64" (nev_off "conn:int64"
      "s2n_connection__security_policy_override") nev_s;
    nev_rd "64" (nev_off (nev_cfg nev_s) "s2n_config__security_policy") nev_s;
    "216";
    "\\i. read (memory :> bytes64 (word((pc:num) + \
     data_security_policy_selection + 24 * i))) (s:armstate)";
    "\\i. read (memory :> bytes64 (word((pc:num) + \
     data_security_policy_selection + 24 * i + 8))) (s:armstate)";
    nev_rd "64" (nev_off "conn:int64" "s2n_connection__handshake_event__group")
      nev_s;
    nev_rd "64" (nev_off "conn:int64"
      "s2n_connection__handshake_event__security_policy_label") nev_s;
    nev_rd "64" (nev_off (nev_cfg nev_s) "s2n_config__subscriber") nev_s];;

(* a layout name that is not a numeral would be a free variable here *)
let () = List.iter (fun t ->
  List.iter (fun v -> if not (mem (fst(dest_var v))
                            ["conn"; "s"; "s'"; "pc"; "cns"; "i"]) then
    failwith ("s2n_negw_ev_proof.ml: free variable " ^ fst(dest_var v)))
   (frees t)) nev_at_witnesses;;

let nev_sec0 = parse_term (nev_sec nev_s);;
let nev_su0 = parse_term (nev_cs nev_s);;
let nev_cur0 = parse_term (nev_cur nev_s);;
let nev_cfg0 = parse_term (nev_cfg nev_s);;
let nev_kex0 = parse_term (nev_kex nev_s);;
let nev_cname0 = parse_term (nev_cname nev_s);;

(* the parts of the invariant after the call, from the done case *)
let nev_dparts_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_negw_dparts" th then
      let ths = CONJUNCTS (REWRITE_RULE[s2n_negw_dparts] th) in
      let mem_th = find (negw_has_head "s2n_drv_mem") ths in
      let int2_th = find (negw_has_head "s2n_srv_int2") ths in
      let heap_th = find (negw_has_head "s2n_srv_heap") ths in
      let keys_th = find (negw_has_head "s2n_rel_keys") ths in
      let memel = CONJUNCTS (REWRITE_RULE[s2n_drv_mem] mem_th) in
      let env_th = find (negw_has_head "s2n_srv_env") memel in
      let cfgok_th = find (negw_has_head "s2n_cfg_ok") memel in
      let core_th = find (negw_has_head "s2n_srv_int_core")
                      (CONJUNCTS (REWRITE_RULE[s2n_srv_int2] int2_th)) in
      let coreel = CONJUNCTS (REWRITE_RULE[s2n_srv_int_core] core_th) in
      let suite_th = find (negw_has_head "s2n_int_suite") coreel in
      let choice_th = find (negw_has_head "s2n_int_choice") coreel in
      let ih_th = find (negw_has_head "s2n_int_heap") coreel in
      MAP_EVERY ASSUME_TAC [env_th; cfgok_th; suite_th; choice_th; ih_th;
                            heap_th; keys_th]
    else NO_TAC);;

(* an instance of a lemma of the environment, its hypotheses from the
   assumptions (the heap h' of the done case in place of h) *)
let nev_inst lem extra =
  MP_TAC(SPECL (nev_vs' @ extra) lem) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV; NO_TAC];
    DISCH_TAC];;

let nev_inst_c lem extra =
  MP_TAC(SPECL (nev_vs' @ extra) lem) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV; NO_TAC];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the crypto parameters, the trace, the curve, the cipher suite, the
   configuration: the facts of the parts *)
let nev_at_tac1 =
  nev_dparts_tac THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_NEV_SRV_HEAP_SEC) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_NEV_KEYS_NZ) THEN
  FIRST_ASSUM(fun imp -> if is_imp(concl imp) then
     FIRST_ASSUM(fun a -> ASSUME_TAC(MP imp a)) else NO_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_NEV_MSGS);;

let nev_at_tac2 =
  MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`;
                `tls_ev_msgs (APPEND (tls_g_tr g') (tls_g_fl g'))`;
                `s:armstate`] S2N_NEV_CHOICE_CURVE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_NEV_SUITE_PARTS) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_NEV_CFG_PARTS) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

(* the curve is one of the static curves; the bounds; the name of the curve
   from the image; the key exchange of the suite *)
let nev_at_tac3 =
  FIRST_ASSUM(fun d -> FIRST_ASSUM(fun nz ->
    ASSUME_TAC(MATCH_MP NEV_MEM_OF_DISJ (CONJ d nz)))) THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun m ->
    ASSUME_TAC(BETA_RULE(MATCH_MP NEV_ALL_MEM (CONJ a m))))) THEN
  MP_TAC(SPECL wr_vs S2N_NEV_BOUNDS_OF_ENV) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(ISPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                 `s:armstate`; `s:armstate`; nev_cur0] S2N_NEV_NAME) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `cns:byte list`
                               STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                 `s:armstate`; nev_su0] S2N_NEV_KEX) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the geometry; the live blocks; the policy, the table and the callbacks *)
let nev_at_tac4 =
  nev_inst_c S2N_NEGW_GEOM_OF_ENV [`s:armstate`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_INT_HEAP_CONFIG) THEN
  nev_inst S2N_NEV_LIVE_SAFE_OF_ENV [nev_sec0; `952`; `s:armstate`] THEN
  nev_inst S2N_NEV_LIVE_SAFE_OF_ENV [nev_cfg0; `552`; `s:armstate`] THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP S2N_NEV_POLICY_NZ th)) THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP S2N_NEV_POLICY_PARTS th)) THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env" th then
      let t = find (negw_has_head "s2n_lib_static_tab")
                (CONJUNCTS (REWRITE_RULE[s2n_srv_env] th)) in
      MP_TAC(MATCH_MP S2N_NEV_TABLE t)
    else NO_TAC) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_NEGW_CFG_OK_EXT) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

(* the configuration and the cipher suite are not NULL *)
let nev_at_extra =
  nev_inst S2N_NEV_LIVE_NZ_OF_ENV [nev_cfg0; `552`; `s:armstate`] THEN
  MP_TAC(ISPECL [`pc:num`; nev_su0] S2N_NEV_SUITE_NZ) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* the regions of the cipher suite, its key exchange, the name of the curve
   and the string are safe *)
let nev_safe_static_tac x (side:tactic) =
  MP_TAC(SPECL [`pc:num`; `stackpointer:int64`; `conn:int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `eloc:int64`; x]
           S2N_NEV_SAFE_STATIC) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[EX] THEN side THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC];;

let nev_at_tac5 =
  nev_safe_static_tac
    (parse_term ("(" ^ nev_cs nev_s ^ ",104)")) DISJ2_TAC THEN
  nev_safe_static_tac
    (parse_term ("(" ^ nev_kex nev_s ^ ",88)")) DISJ2_TAC THEN
  nev_safe_static_tac
    (parse_term ("(word_add (" ^ nev_cur nev_s ^ ") (word 8),8)"))
    DISJ2_TAC THEN
  nev_safe_static_tac
    (parse_term ("(" ^ nev_cname nev_s ^ ",LENGTH (cns:byte list) + 1)"))
    DISJ1_TAC;;

let nev_at_closer =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REFL_TAC;
         FIRST_ASSUM(fun th -> ACCEPT_TAC(REWRITE_RULE[s2n_nev_safe] th));
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The statement at the state s after the call.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_NEV_EV_AT = prove(S2N_NEV_EV_AT_STMT,
  STRIP_TAC THEN nev_at_tac1 THEN nev_at_tac2 THEN nev_at_tac3 THEN
  nev_at_tac4 THEN nev_at_extra THEN nev_at_tac5 THEN
  REWRITE_TAC[s2n_negw_ev] THEN MAP_EVERY EXISTS_TAC nev_at_witnesses THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC THEN nev_at_closer);;

(* ------------------------------------------------------------------------- *)
(* The blindness of s2n_negw_ev to a change of the state in W: every         *)
(* reading at the state s' is the reading at s (the transfer lemmas), the    *)
(* witnesses stay, except the two readings in the embedded event.            *)
(* ------------------------------------------------------------------------- *)

(* the two readings in the embedded event, at the state s' *)
let nev_grp' = parse_term (nev_rd "64" (nev_off "conn:int64"
  "s2n_connection__handshake_event__group") "s':armstate");;
let nev_lab' = parse_term (nev_rd "64" (nev_off "conn:int64"
  "s2n_connection__handshake_event__security_policy_label") "s':armstate");;
let () = List.iter (fun t ->
  List.iter (fun v -> if not (mem (fst(dest_var v)) ["conn"; "s'"]) then
    failwith ("s2n_negw_ev_proof.ml: free variable " ^ fst(dest_var v)))
   (frees t)) [nev_grp'; nev_lab'];;

let nev_safe_tac tm =
  SUBGOAL_THEN
   (mk_comb(`s2n_nev_safe (sp:int64) (conn:int64) (tlsb:int64) (eloc:int64)`,
            tm)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_nev_safe] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let nev_ante =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC CONTAINED_REFL;
         MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
         MATCH_MP_TAC S2N_NEV_CONTAINED_SELF THEN CONV_TAC NUM_REDUCE_CONV;
         CONV_TAC NUM_REDUCE_CONV];;

let nev_xfer_conn lem k =
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`conn:int64`;`tlsb:int64`;`ea:int64`;
                `el:num`;`eloc:int64`; mk_small_numeral k; `s:armstate`;
                `s':armstate`] lem) THEN
  ANTS_TAC THENL [nev_ante; DISCH_TAC];;

let nev_xfer_safe x a =
  MP_TAC(ISPECL [`sp:int64`;`conn:int64`;`tlsb:int64`;`eloc:int64`; x; a;
                 `s:armstate`; `s':armstate`] S2N_NEV_XFER_SAFE64) THEN
  ANTS_TAC THENL [nev_ante; DISCH_TAC];;

let nev_table_tac lem =
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`sp:int64`;`conn:int64`;`tlsb:int64`;`eloc:int64`;`pc:num`;
                `i:num`;`s:armstate`;`s':armstate`] lem) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun ath -> MATCH_MP_TAC ath THEN FIRST_ASSUM ACCEPT_TAC)];;

let nev_ag_closer =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REFL_TAC;
         FIRST_ASSUM(fun xth -> FIRST_ASSUM(fun ath ->
           ACCEPT_TAC(TRANS xth ath)));
         nev_table_tac S2N_NEV_XFER_TABLE0;
         nev_table_tac S2N_NEV_XFER_TABLE8];;

let S2N_NEV_EV_AGREE = prove(S2N_NEV_EV_AGREE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_negw_ev] THEN STRIP_TAC THEN
  nev_safe_tac `(sec:int64,952)` THEN
  nev_safe_tac `(cs:int64,104)` THEN
  nev_safe_tac `(kex:int64,88)` THEN
  nev_safe_tac `(word_add (curve:int64) (word 8),8)` THEN
  nev_safe_tac `(cname:int64,LENGTH (cns:byte list) + 1)` THEN
  nev_safe_tac `(config:int64,552)` THEN
  nev_xfer_conn S2N_NEV_XFER_CONN8 163 THEN
  nev_xfer_conn S2N_NEV_XFER_CONN64 176 THEN
  nev_xfer_safe `(sec:int64,952)` `sec:int64` THEN
  nev_xfer_safe `(cs:int64,104)` `word_add (cs:int64) (word 8)` THEN
  nev_xfer_safe `(cs:int64,104)` `word_add (cs:int64) (word 32)` THEN
  nev_xfer_safe `(kex:int64,88)` `word_add (kex:int64) (word 8)` THEN
  nev_xfer_safe `(kex:int64,88)` `word_add (kex:int64) (word (8 + 8))` THEN
  nev_xfer_conn S2N_NEV_XFER_CONN64 600 THEN
  nev_xfer_safe `(word_add (curve:int64) (word 8),8)`
                `word_add (curve:int64) (word 8)` THEN
  nev_xfer_conn S2N_NEV_XFER_CONN64 664 THEN
  nev_xfer_conn S2N_NEV_XFER_CONN32 2028 THEN
  nev_xfer_conn S2N_NEV_XFER_CONN64 8 THEN
  nev_xfer_conn S2N_NEV_XFER_CONN64 16 THEN
  nev_xfer_safe `(config:int64,552)` `word_add (config:int64) (word 96)` THEN
  nev_xfer_safe `(config:int64,552)` `word_add (config:int64) (word 464)` THEN
  nev_xfer_safe `(config:int64,552)` `word_add (config:int64) (word 472)` THEN
  nev_xfer_safe `(config:int64,552)` `word_add (config:int64) (word 480)` THEN
  MP_TAC(ISPECL [`sp:int64`;`conn:int64`;`tlsb:int64`;`eloc:int64`;
                 `(cname:int64,LENGTH (cns:byte list) + 1)`; `cname:int64`;
                 `LENGTH (cns:byte list) + 1`; `s:armstate`; `s':armstate`]
        S2N_NEV_XFER_SAFELIST) THEN
  ANTS_TAC THENL [nev_ante; DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`v:byte`; `sec:int64`; `cs:int64`; `csname:int64`; `kex:int64`;
    `h0:int64`; `h1:int64`; `curve:int64`; `cname:int64`; `cns:byte list`;
    `htype:int32`; `config:int64`; `override:int64`; `cpolicy:int64`;
    `n:num`; `ver:num->int64`; `pol:num->int64`;
    nev_grp'; nev_lab'; `sub:int64`] THEN
  REPEAT CONJ_TAC THEN nev_ag_closer);;

(* ------------------------------------------------------------------------- *)
(* The obligation: the image loaded at s' is loaded at s, the statement at   *)
(* s holds (S2N_NEV_EV_AT), and s2n_negw_ev is blind to the change of the    *)
(* state in W.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_OBL_EV_R_PROVED = prove(S2N_NEGW_OBL_EV_R_STMT,
  STRIP_TAC THEN
  nev_dparts_tac THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_NEV_SRV_HEAP_SEC) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  nev_inst S2N_NEV_IMAGE_WIN_OF_ENV [`s:armstate`] THEN
  SUBGOAL_THEN `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEV_ALIGNED_AGREE THEN
    EXISTS_TAC `s2n_negw_win stackpointer conn tlsb eloc` THEN
    EXISTS_TAC `s':armstate` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_negw_ev pc conn stackpointer tlsb eloc s` ASSUME_TAC THENL
   [MP_TAC S2N_NEV_EV_AT THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  nev_inst_c S2N_NEGW_GEOM_OF_ENV [`s:armstate`] THEN
  nev_inst S2N_NEV_TABLE_WIN_OF_ENV [`s:armstate`] THEN
  MP_TAC(SPECL [`pc:num`; `stackpointer:int64`; `conn:int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `eloc:int64`; `s:armstate`;
                `s':armstate`] S2N_NEV_EV_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;
