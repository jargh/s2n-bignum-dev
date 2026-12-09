(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The zone of the read of s2n_handshake_read_io for the lemma S2N_RIO_      *)
(* KBLIND_N (s2n_rio_kblind_spec.ml): the part Kn of the invariant is blind  *)
(* to the regions that the read writes, to the client's record MAC and       *)
(* sequence number in the two blocks of crypto parameters (s2n_rio_wcp), and *)
(* to the region of AWS-LC. The zone of s2n_rio_kzone.ml is used with the    *)
(* empty region of AWS-LC (the part Kn does not read it), and the two blocks *)
(* of crypto parameters, which the read writes in part, are replaced in it   *)
(* by their pieces that it does not write: the first 40 bytes (cipher suite  *)
(* and keys), the bytes 472 to 936 and the server sequence number            *)
(* (s2n_rkn_gaps_of). Three parts of Kn read inside these blocks (s2n_int_   *)
(* suite, s2n_int_choice and s2n_int_out: the cipher suite pointer and the   *)
(* server sequence number), and their classification lemmas use the pieces.  *)
(* The package of facts of the zone (S2N_RKN_PKG_OF) is derived from the     *)
(* heap part of the invariant: the foreign read sets are apart from the      *)
(* blocks that the connection owns, so the two blocks can be dropped from    *)
(* the live blocks of the zone. The windows of the read in the blocks are    *)
(* apart from the pieces by arithmetic on the offsets (S2N_RKN_ZF_WCP).      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone.ml";;

(* ========================================================================= *)
(* The crypto parameter blocks (initial, secure) are only partly written:    *)
(* the pieces that the read does not write are pieces of the zone            *)
(* ========================================================================= *)

(* the bytes 0..40 (the cipher suite and the keys), 472..936 (the server    *)
(* record MAC, the IVs) and 944..952 (the server sequence number) of a      *)
(* block of crypto parameters; empty for a NULL pointer                     *)
let s2n_rkn_gaps_of = new_definition
 `s2n_rkn_gaps_of (p:int64) : (int64#num)list =
    [s2n_fp_blk p 40; s2n_fp_blko p 472 464; s2n_fp_blko p 944 8]`;;

let s2n_rkn_gaps = new_definition
 `s2n_rkn_gaps (conn:int64) (s:armstate) : (int64#num)list =
    APPEND (s2n_rkn_gaps_of (read (memory :> bytes64
              (word_add conn (word s2n_connection__initial))) s))
           (s2n_rkn_gaps_of (read (memory :> bytes64
              (word_add conn (word s2n_connection__secure))) s))`;;

(* the facts that the read sets inside the blocks need: the pieces *)
let s2n_rkn_pkgc = new_definition
 `s2n_rkn_pkgc (conn:int64) (L:(int64#num)list) (s:armstate) <=>
    let ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s
    and sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    (ini = word 0 \/ MEM (ini,40) L) /\
    (ini = word 0 \/ MEM (word_add ini (word 944),8) L) /\
    (sec = word 0 \/ MEM (sec,40) L) /\
    (sec = word 0 \/ MEM (word_add sec (word 944),8) L)`;;

(* the live blocks of the zone of N: the pieces of the crypto parameter     *)
(* blocks that the read does not write, and the live blocks other than the  *)
(* block of buffer_in and the two blocks of crypto parameters               *)
let s2n_rkn_list = new_definition
 `s2n_rkn_list (conn:int64) (live:H->(int64#num)list) (h:H) (hd:int64)
    (hs:num) (s:armstate) : (int64#num)list =
    let ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s
    and sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    APPEND (s2n_rkn_gaps conn s)
     (FILTER (\b. ~(b = s2n_fp_blk ini s2n_crypto_parameters_size) /\
                  ~(b = s2n_fp_blk sec s2n_crypto_parameters_size))
             (FILTER (\b. ~(b = (hd,hs))) (live h)))`;;

let S2N_RKN_PKG_FACTS =
  fun th ->
    CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (REWRITE_RULE[s2n_rkz_pkg; s2n_rkz_pkgc; s2n_rkn_pkgc; ALL;
                    S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] th));;

(* a region inside a piece of a block at an offset *)
let S2N_RKN_PIECE = prove
 (`!(p:int64) q m k n.
     q <= k /\ k + n <= q + m /\ q + m < 2 EXP 64
     ==> contained (word_add p (word k),n) (word_add p (word q),m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add p (word k):int64 =
                word_add (word_add p (word q)) (word(k - q))`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_RKN_ZONE_PTR_FIELD = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (p:int64) k0 sz k n.
     k0 <= k /\ k + n <= k0 + sz /\ k + n <= 4096 /\ k0 + sz < 2 EXP 64 /\
     ~(sz = s2n_connection_size) /\
     (p = word 0 \/ MEM (word_add p (word k0),sz) L)
     ==> EX (contained (word_add p (word k),n))
            (s2n_rkz_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC S2N_RKZ_ZONE_KNOWN THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN
    CONJ_TAC THENL [REWRITE_TAC[s2n_rkz_known; MEM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC S2N_RKZ_ZONE_LIVE THEN
    EXISTS_TAC `(word_add (p:int64) (word k0),sz:num)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC S2N_RKN_PIECE THEN ASM_ARITH_TAC]);;

(* a region read through a pointer of the connection: any fact of the shape *)
(* p = 0 \/ MEM (p + k0,sz) L, or MEM (p,sz) L, that contains it             *)
let S2N_RKN_PTR_TAC : tactic =
  fun (asl,w) ->
    let ex = rand w in
    let r = rand(rand(rator ex)) in
    let (a,_) = dest_pair r in
    let (p,_) = dest_binop `word_add:int64->int64->int64` a in
    let cands = mapfilter (fun (_,th) ->
      let c = concl th in
      let mem = if is_disj c then (if lhand(lhand c) = p then rand c
                                   else failwith "p") else c in
      let (pr,sz) = dest_pair(rand(rator mem)) in
      if fst(dest_const(rator(rator mem))) <> "MEM" then failwith "mem"
      else if pr = p then (None,sz)
      else if lhand pr = p then (Some(rand(rand pr)),sz)
      else failwith "base") asl in
    FIRST (map (fun (k0,sz) ->
      (match k0 with
         None ->
           DISJ2_TAC THEN MATCH_MP_TAC S2N_RKZ_ZONE_PTR_FIELD THEN
           EXISTS_TAC sz THEN ASM_REWRITE_TAC[] THEN
           CONV_TAC NUM_REDUCE_CONV
       | Some k0 ->
           DISJ2_TAC THEN MATCH_MP_TAC S2N_RKN_ZONE_PTR_FIELD THEN
           MAP_EVERY EXISTS_TAC [k0;sz] THEN ASM_REWRITE_TAC[] THEN
           CONV_TAC NUM_REDUCE_CONV) THEN NO_TAC) cands) (asl,w);;

let S2N_RKN_ATOM_TAC : tactic =
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_RKZ_ZONE_CONN THEN
         FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ASM_ARITH_TAC];
         S2N_RKN_PTR_TAC;
         S2N_RKZ_KNOWN_ATOM_TAC];;

let S2N_RKN_LIST_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_RKZ_ZC_NIL; S2N_RKZ_ZC_CONS; S2N_RKZ_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN S2N_RKN_ATOM_TAC;;

let S2N_RKN_HEAP_TAC (defs:thm list) : tactic =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKN_PKG_FACTS) THEN
  REWRITE_TAC (defs @ [S2N_RKZ_ZC_NIL; S2N_RKZ_ZC_CONS; S2N_RKZ_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_RKN_ATOM_TAC];;

let S2N_RKN_ZC_FPL_INT_OUT = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkn_pkgc conn L s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_fpl_int_out conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKN_PKG_FACTS) THEN
  S2N_RKN_LIST_TAC [s2n_fpl_int_out; s2n_fp_stuffer]);;

let S2N_RKN_ZC_FPL_SUITE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkn_pkgc conn L s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_fpl_suite conn s)`,
  REPEAT GEN_TAC THEN
  S2N_RKN_HEAP_TAC [s2n_fpl_suite; s2n_fpl_roots; s2n_fpl_pol;
                    s2n_fpl_polbase]);;

let S2N_RKN_ZC_FPL_CHOICE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkn_pkgc conn L s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_fpl_choice ms conn s)`,
  REPEAT GEN_TAC THEN
  S2N_RKN_HEAP_TAC [s2n_fpl_choice; s2n_fpl_roots; s2n_fp_default_certs;
                    MAP]);;

(* ------------------------------------------------------------------------- *)
(* s2n_cfg_ok with the configuration relation of another AWS-LC region than  *)
(* the one of the zone (the zone of the blindness lemma without the region   *)
(* of AWS-LC has the empty region there)                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_RKN_ZC_FPL_CFGOK_CERTS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv ka2 kl2
    (s:armstate).
     s2n_cfg_rel pkv ka2 kl2 conn cfg s
     ==> s2n_rkz_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_fpl_cfgok_certs conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_RKZ_PKG_FACTS) THEN
  REWRITE_TAC[s2n_fpl_cfgok_certs; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
    `\p:num#int64. s2n_cfgok_cert_fields p (s:armstate)`
    S2N_RKZ_ZC_ITLIST)) THEN
  X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka2:int64`; `kl2:num`;
                `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
               S2N_CFG_REL_CERT_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_cfgok_cert_fields; LET_DEF; LET_END_DEF; S2N_RKZ_ZC_CONS;
              S2N_RKZ_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_RKZ_ZC_MEM2 THEN
  EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
  FIRST
   [EXISTS_TAC `SND (p:num#int64)` THEN
    EXISTS_TAC `(s2n_cert_chain_and_key_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV THEN
    NO_TAC;
    EXISTS_TAC `read (memory :> bytes64
                  (word_add (SND (p:num#int64))
                    (word s2n_cert_chain_and_key__private_key)))
                (s:armstate)` THEN
    EXISTS_TAC `48` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RKN_ZC_FPL_CFG_OK = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv ka2 kl2
    (s:armstate).
     s2n_cfg_rel pkv ka2 kl2 conn cfg s
     ==> s2n_rkz_pkg pc ka kl io iol cfg ms conn L s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_fpl_cfg_ok pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_rkz_zc pc ka kl io iol (conn:int64) (L:(int64#num)list)
      (s2n_fpl_cfgok_certs conn (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `cfg:tls_cfg`; `ms:(byte list)list`;
                  `pkv:num->int64->num option`; `ka2:int64`; `kl2:num`;
                  `s:armstate`]
                 S2N_RKN_ZC_FPL_CFGOK_CERTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKZ_PKG_FACTS o
    check (fun th -> rkz_head_is "s2n_rkz_pkg" (concl th))) THEN
  REWRITE_TAC[s2n_fpl_cfg_ok; s2n_fpl_cfgok_c; s2n_fpl_pol; s2n_fpl_polbase;
              s2n_fpl_env; S2N_RKZ_ZC_NIL; S2N_RKZ_ZC_CONS; S2N_RKZ_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_RKZ_ATOM_TAC]);;

(* ========================================================================= *)
(* The environment for the zone without the region of AWS-LC                 *)
(* ========================================================================= *)

(* the known regions without the region of AWS-LC (the empty region) *)
let S2N_RKN_KNOWN0 = prove
 (`!pc ka kl io iol (P:int64#num->bool).
     ALL P (s2n_rkz_known pc ka kl io iol) /\ P (ka,0)
     ==> ALL P (s2n_rkz_known pc ka 0 io iol)`,
  REWRITE_TAC[s2n_rkz_known; ALL] THEN MESON_TAC[]);;

let S2N_RKN_ENV_FACTS_STMT =
  let (vs,body) = strip_forall S2N_RKZ_ENV_FACTS2_STMT in
  let (hyp,_) = dest_imp body in
  let concl_ = list_mk_conj
   [`ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
         (s2n_rkz_known pc ka 0 io iol)`;
    `ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkz_known pc ka 0 io iol))
         ((live:H->(int64#num)list) h)`;
    `ALL (\k. ALL (nonoverlapping k) (regions:(int64#num)list))
         (s2n_rkz_known pc ka 0 io iol)`;
    `ALL (nonoverlapping (ka:int64,kl:num)) (regions:(int64#num)list)`;
    `ALL (nonoverlapping (ka:int64,kl:num)) (s2n_rkz_known pc ka 0 io iol)`] in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let () = if frees S2N_RKN_ENV_FACTS_STMT <> []
         then failwith "S2N_RKN_ENV_FACTS_STMT: free variables";;

let S2N_RKN_NONOV_ZERO = prove
 (`!(ka:int64) (r:int64#num).
     nonoverlapping (ka,0) r /\ nonoverlapping r (ka,0)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
  REWRITE_TAC[]);;

let S2N_RKN_ENV_FACTS = prove(S2N_RKN_ENV_FACTS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_RKZ_ENV_FACTS2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  negw_env_facts_tac THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RKN_KNOWN0 THEN EXISTS_TAC `kl:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[S2N_RKN_NONOV_ZERO]];
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> t = `s2n_rkz_known`)) (concl th) &&
         is_comb(concl th) && rkz_is_all (concl th) &&
         can (find_term (fun t -> t = `live:H->(int64#num)list`)) (concl th)
      then MP_TAC th else NO_TAC) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN MATCH_MP_TAC S2N_RKN_KNOWN0 THEN EXISTS_TAC `kl:num` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[S2N_RKN_NONOV_ZERO]];
    MATCH_MP_TAC S2N_RKN_KNOWN0 THEN EXISTS_TAC `kl:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RKN_NONOV_ZERO]];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[s2n_rkz_known; ALL] THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[S2N_RKN_NONOV_ZERO]]]);;

(* ========================================================================= *)
(* The two crypto parameter blocks among the blocks that the connection      *)
(* owns, and what the regions of the foreign read sets are apart from        *)
(* ========================================================================= *)

(* the rows of the initial (x3) and secure (x4) blocks of the pairwise       *)
(* disjoint owned blocks                                                     *)
let S2N_RKN_PW12 = prove
 (`!(x0:int64#num) (x1:int64#num) (x2:int64#num) (x3:int64#num)
    (x4:int64#num) (x5:int64#num) (x6:int64#num) (x7:int64#num)
    (x8:int64#num) (x9:int64#num) (x10:int64#num) (x11:int64#num).
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> nonoverlapping x3 x0 /\ nonoverlapping x3 x1 /\
         nonoverlapping x3 x2 /\ nonoverlapping x3 x4 /\
         nonoverlapping x3 x5 /\ nonoverlapping x3 x6 /\
         nonoverlapping x3 x7 /\ nonoverlapping x3 x8 /\
         nonoverlapping x3 x9 /\ nonoverlapping x3 x10 /\
         nonoverlapping x3 x11 /\
         nonoverlapping x4 x0 /\ nonoverlapping x4 x1 /\
         nonoverlapping x4 x2 /\ nonoverlapping x4 x3 /\
         nonoverlapping x4 x5 /\ nonoverlapping x4 x6 /\
         nonoverlapping x4 x7 /\ nonoverlapping x4 x8 /\
         nonoverlapping x4 x9 /\ nonoverlapping x4 x10 /\
         nonoverlapping x4 x11`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]);;

(* the regions of the foreign read sets are apart from a block that the      *)
(* connection owns (or empty): they are in the known regions of the image    *)
(* (apart from the live blocks) or in a live block and apart from the owned  *)
(* blocks                                                                    *)
let S2N_RKN_FOREIGN_NO = prove
 (`!(R:(int64#num)list) (owned:(int64#num)list) (K3:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (B:int64#num).
     ALL (\r. EX (contained r) K3 \/
              (EX (contained r) (live h) /\ ALL (nonoverlapping r) owned)) R /\
     MEM B owned /\ (SND B = 0 \/ MEM B (live h)) /\
     ALL (\x. nonoverlapping x B) K3
     ==> ALL (\r. SND r = 0 \/ nonoverlapping r B) R`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if rkz_is_all (concl th) && rkz_has_const "contained" (concl th)
    then MP_TAC th else NO_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  BETA_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && rkz_has_const "contained" (concl th)
    then DISJ_CASES_THEN STRIP_ASSUME_TAC th else NO_TAC) THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM EX_MEM] o
      check (fun th -> match concl th with
        Comb(Comb(Const("EX",_),_),_) -> true | _ -> false)) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int64#num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nonoverlapping (B:int64#num) (k:int64#num)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
        check (fun th -> rkz_is_all (concl th) &&
          can (find_term (fun t -> t = `B:int64#num`)) (concl th) &&
          not (rkz_has_const "contained" (concl th)))) THEN
      DISCH_THEN(MP_TAC o SPEC `k:int64#num`) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `k:int64#num` THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> rkz_is_all (concl th) &&
        can (find_term (fun t -> t = `owned:(int64#num)list`)) (concl th) &&
        not (rkz_has_const "contained" (concl th)))) THEN
    DISCH_THEN(MP_TAC o SPEC `B:int64#num`) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Dropping the two blocks of crypto parameters from the live blocks of the  *)
(* zone (their pieces that the read does not write are added instead)        *)
(* ========================================================================= *)

let S2N_RKN_ZC_SHRINK = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (g:(int64#num)list)
    (B1:int64#num) (B2:int64#num) (R:(int64#num)list).
     s2n_rkz_zc pc ka kl io iol conn L R /\
     ALL (\r. SND r = 0 \/ nonoverlapping r B1 /\ nonoverlapping r B2) R
     ==> s2n_rkz_zc pc ka kl io iol conn
           (APPEND g (FILTER (\b. ~(b = B1) /\ ~(b = B2)) L)) R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkz_zc] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[GSYM ALL_CONJ_LIST]) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  BETA_TAC THEN
  ASM_CASES_TAC `SND (r:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_rkz_zone; S2N_EX_APPEND]) THEN
  REWRITE_TAC[s2n_rkz_zone; S2N_EX_APPEND; FILTER_APPEND] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_disj(concl th) &&
      rkz_has_const "s2n_rkz_cpieces" (concl th))) THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM EX_MEM; MEM_FILTER] o
      check (fun th -> match concl th with
        Comb(Comb(Const("EX",_),_),_) -> true | _ -> false)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int64#num` STRIP_ASSUME_TAC) THEN
    REPEAT DISJ2_TAC THEN
    REWRITE_TAC[GSYM EX_MEM; MEM_FILTER] THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[S2N_RKZ_CONTAINED_NONOV]]);;

let S2N_RKN_MEM_SHRINK = prove
 (`!(g:(int64#num)list) (L:(int64#num)list) (B1:int64#num) (B2:int64#num)
    (c:int64#num).
     MEM c L /\ ~(c = B1) /\ ~(c = B2)
     ==> MEM c (APPEND g (FILTER (\b. ~(b = B1) /\ ~(b = B2)) L))`,
  REWRITE_TAC[MEM_APPEND; MEM_FILTER] THEN MESON_TAC[]);;

let S2N_RKN_BLK_OK_SHRINK = prove
 (`!(conn:int64) (g:(int64#num)list) (L:(int64#num)list) (B1:int64#num)
    (B2:int64#num) (d:int64) size.
     s2n_rkz_blk_ok conn L d size /\
     nonoverlapping (s2n_fp_blk d size) B1 /\
     nonoverlapping (s2n_fp_blk d size) B2
     ==> s2n_rkz_blk_ok conn
           (APPEND g (FILTER (\b. ~(b = B1) /\ ~(b = B2)) L)) d size`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkz_blk_ok] THEN
  ASM_CASES_TAC `d:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `size = 0` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_fp_blk; MEM_APPEND; MEM_FILTER] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`(d:int64,size:num)`; `B1:int64#num`] S2N_RKZ_NONOV_NE) THEN
    ASM_REWRITE_TAC[SND];
    MP_TAC(SPECL [`(d:int64,size:num)`; `B2:int64#num`] S2N_RKZ_NONOV_NE) THEN
    ASM_REWRITE_TAC[SND]]);;

(* a block whose size differs from that of the crypto parameters *)
let S2N_RKN_NE_SIZE = prove
 (`!(p:int64) (q:int64) sz.
     ~(sz = 0) /\ ~(sz = s2n_crypto_parameters_size)
     ==> ~((p,sz) = s2n_fp_blk q s2n_crypto_parameters_size)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_fp_blk; PAIR_EQ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ========================================================================= *)
(* The package of facts for the zone of N                                    *)
(* ========================================================================= *)

let S2N_RKN_ALL_COMB = prove
 (`!(R:(int64#num)list) (N1:int64#num->bool) (N2:int64#num->bool).
     ALL (\r. SND r = 0 \/ N1 r) R /\ ALL (\r. SND r = 0 \/ N2 r) R
     ==> ALL (\r. SND r = 0 \/ N1 r /\ N2 r) R`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_RKN_K3_APART = prove
 (`!pc ka io iol (live:H->(int64#num)list) (h:H) (B:int64#num).
     (SND B = 0 \/ MEM B (live h)) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkz_known pc ka 0 io iol))
         (live h)
     ==> ALL (\x. nonoverlapping x B)
             [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832]`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC) ASSUME_TAC) THENL
   [UNDISCH_TAC `SND (B:int64#num) = 0` THEN
    SPEC_TAC(`B:int64#num`,`B:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; SND] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (\b. ALL (\x. nonoverlapping x b)
                           (s2n_rkz_known pc ka 0 io iol))
                     ((live:H->(int64#num)list) h)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `B:int64#num`) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    REWRITE_TAC[ALL_MEM] THEN
    REWRITE_TAC[s2n_rkz_known; ALL] THEN CONV_TAC TAUT]);;

let s2n_rkn_t_B1 = parse_term
  "s2n_fp_blk (read (memory :> bytes64 (word_add (conn:int64) (word 168)))
                 (s:armstate)) 952";;
let s2n_rkn_t_B2 = parse_term
  "s2n_fp_blk (read (memory :> bytes64 (word_add (conn:int64) (word 176)))
                 (s:armstate)) 952";;
let s2n_rkn_t_K3 = parse_term
  "[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832]";;
let s2n_rkn_t_frg = parse_term
  "s2n_fp_foreign (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                  (s:armstate)";;
let s2n_rkn_t_owned = parse_term "s2n_owned (conn:int64) (s:armstate)";;
let s2n_rkn_t_live = parse_term "(live:H->(int64#num)list)";;

(* the foreign read sets are apart from the block b (an owned block)        *)
let s2n_rkn_fno_tac (b:term) : tactic =
  let disj0 = mk_eq(mk_comb(`SND:int64#num->num`,b),`0`) in
  let allt = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
     mk_abs(`r:int64#num`, mk_disj(`SND (r:int64#num) = 0`,
       mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                       `r:int64#num`),b)))),
     s2n_rkn_t_frg) in
  let blk_fact = FIRST_ASSUM(fun th ->
    if is_disj(concl th) && lhand(concl th) = disj0 then ACCEPT_TAC th
    else NO_TAC) in
  SUBGOAL_THEN allt ASSUME_TAC THENL
   [MP_TAC(ISPECL [s2n_rkn_t_frg; s2n_rkn_t_owned; s2n_rkn_t_K3;
                   s2n_rkn_t_live; `h:H`; b] S2N_RKN_FOREIGN_NO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if rkz_is_all (concl th) && rkz_has_const "s2n_fp_foreign" (concl th)
             && rkz_has_const "contained" (concl th)
          then ACCEPT_TAC th else NO_TAC);
        REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; MEM];
        blk_fact;
        MATCH_MP_TAC S2N_RKN_K3_APART THEN
        MAP_EVERY EXISTS_TAC [`ka:int64`; `io:int64`; `iol:num`;
                              `live:H->(int64#num)list`; `h:H`] THEN
        CONJ_TAC THENL [blk_fact; FIRST_ASSUM ACCEPT_TAC]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the facts of the heap and the pairwise disjointness of the owned blocks, *)
(* the foreign read sets apart from the crypto parameter blocks             *)
let s2n_rkn_pkg_prelude : tactic =
  FIRST_ASSUM(fun th ->
    if rkz_head_is "PAIRWISE" (concl th) &&
       rkz_has_const "s2n_owned" (concl th)
    then MAP_EVERY ASSUME_TAC (map (CONV_RULE(DEPTH_CONV NUM_ADD_CONV))
           (CONJUNCTS (MATCH_MP S2N_RKN_PW12
             (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th))))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if rkz_is_all (concl th) && rkz_has_const "s2n_owned" (concl th) &&
       rkz_has_const "MEM" (concl th) && rkz_has_const "SND" (concl th) &&
       not (rkz_has_const "nonoverlapping" (concl th))
    then MAP_EVERY ASSUME_TAC (map (CONV_RULE(DEPTH_CONV NUM_ADD_CONV))
           (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL] th)))
    else NO_TAC) THEN
  s2n_rkn_fno_tac s2n_rkn_t_B1 THEN s2n_rkn_fno_tac s2n_rkn_t_B2;;

let s2n_rkn_pkg_of_stmt =
 `!pc ka io iol cfg ms (conn:int64) (live:H->(int64#num)list) (h:H)
    (hd:int64) (hs:num) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1680))) s) = hs /\
     (hd = word 0 ==> hs = 0) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkz_known pc ka 0 io iol))
         (live h)
     ==> s2n_rkz_pkg pc ka 0 io iol cfg ms conn
           (s2n_rkn_list conn live h hd hs s) s /\
         s2n_rkn_pkgc conn (s2n_rkn_list conn live h hd hs s) s /\
         s2n_rkz_pkgc conn (FILTER (\b. ~(b = (hd,hs))) (live h)) s`;;

let s2n_rkn_pkg_start : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `0`; `io:int64`; `iol:num`;
                `cfg:tls_cfg`; `ms:(byte list)list`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKZ_PKG_OF) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF;
                                          LET_END_DEF] th))
    else NO_TAC) THEN
  s2n_rkn_pkg_prelude;;

(* the facts of the package for the zone of the heap and the foreign read    *)
(* sets apart from the two blocks of crypto parameters                       *)
let s2n_rkn_find_fno (b:term) (asl:(string*thm)list) : thm =
  snd(find (fun (_,th) ->
    let c = concl th in
    rkz_is_all c && rkz_has_const "s2n_fp_foreign" c &&
    not (rkz_has_const "contained" c) &&
    can (find_term (fun t -> t = b)) c) asl);;
let s2n_rkn_pkg_facts_tac : tactic =
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKZ_PKG_FACTS o
    check (fun th -> rkz_head_is "s2n_rkz_pkg" (concl th))) THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKZ_PKG_FACTS o
    check (fun th -> rkz_head_is "s2n_rkz_pkgc" (concl th))) THEN
  (fun (asl,w) ->
    let f1 = s2n_rkn_find_fno s2n_rkn_t_B1 asl
    and f2 = s2n_rkn_find_fno s2n_rkn_t_B2 asl in
    let comb = MATCH_MP S2N_RKN_ALL_COMB (CONJ f1 f2) in
    let parts = CONJUNCTS (REWRITE_RULE[s2n_fp_foreign; ALL_APPEND] comb) in
    MAP_EVERY ASSUME_TAC parts (asl,w));;

(* closing the conjuncts of the package *)
let s2n_rkn_bit_row : tactic =
  FIRST_ASSUM(fun bt ->
    if rkz_head_is "bit" (concl bt)
    then FIRST_ASSUM(fun th -> ACCEPT_TAC (REWRITE_RULE[bt] th))
    else NO_TAC);;
let s2n_rkn_ne_size : tactic =
  CONJ_TAC THEN MATCH_MP_TAC S2N_RKN_NE_SIZE THEN CONV_TAC NUM_REDUCE_CONV;;
let s2n_rkn_ptr_close : tactic = fun (asl,w) ->
  let eq = lhand w in
  FIRST_ASSUM(fun th ->
    if is_disj(concl th) && lhand(concl th) = eq
    then DISJ_CASES_THEN2 (fun e -> DISJ1_TAC THEN ACCEPT_TAC e)
           (fun m -> DISJ2_TAC THEN MATCH_MP_TAC S2N_RKN_MEM_SHRINK THEN
                     CONJ_TAC THENL [ACCEPT_TAC m; s2n_rkn_ne_size]) th
    else NO_TAC) (asl,w);;
let s2n_rkn_blk_close : tactic =
  MATCH_MP_TAC S2N_RKN_BLK_OK_SHRINK THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN s2n_rkn_bit_row;
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN s2n_rkn_bit_row];;
let s2n_rkn_raw_close : tactic =
  MATCH_MP_TAC S2N_RKN_BLK_OK_SHRINK THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];;
let s2n_rkn_pkg_close : tactic = fun (asl,w) ->
  let c = w in
  (if rkz_head_is "s2n_rkz_zc" c then
     MATCH_MP_TAC S2N_RKN_ZC_SHRINK THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
   else if rkz_head_is "MEM" c then
     MATCH_MP_TAC S2N_RKN_MEM_SHRINK THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; s2n_rkn_ne_size]
   else if rkz_head_is "s2n_rkz_pkgc" c then FIRST_ASSUM ACCEPT_TAC
   else if is_imp c then DISCH_TAC THEN s2n_rkn_blk_close
   else if rkz_head_is "s2n_rkz_blk_ok" c then s2n_rkn_raw_close
   else if is_disj c then
     (if rkz_has_const "s2n_rkn_gaps" c &&
         (try rkz_head_is "word_add" (rand(rator(rand c))) ||
              true with Failure _ -> true)
      then FIRST [s2n_rkn_ptr_close;
                  (ASM_CASES_TAC (lhand c) THEN ASM_REWRITE_TAC[] THEN
                   REWRITE_TAC[MEM_APPEND; MEM; s2n_rkn_gaps; s2n_rkn_gaps_of;
                               s2n_fp_blk; s2n_fp_blko; PAIR_EQ] THEN
                   ASM_REWRITE_TAC[])]
      else NO_TAC)
   else NO_TAC) (asl,w);;

let S2N_RKN_PKG_OF = prove(s2n_rkn_pkg_of_stmt,
  s2n_rkn_pkg_start THEN s2n_rkn_pkg_facts_tac THEN
  REWRITE_TAC[s2n_rkz_pkg; s2n_rkn_pkgc; ALL; s2n_rkn_list; LET_DEF;
              LET_END_DEF; S2N_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REPEAT CONJ_TAC THEN
  s2n_rkn_pkg_close);;

(* ========================================================================= *)
(* The zone of N: the pieces of the crypto parameter blocks, and the windows *)
(* of the read in them, are apart from it                                    *)
(* ========================================================================= *)

let S2N_RKN_ALL_EMPTY = prove
 (`!(a:int64) (R:(int64#num)list). ALL (nonoverlapping (a,0)) R`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  ASM_REWRITE_TAC[S2N_RKN_NONOV_ZERO]);;

let S2N_RKN_GAPS_IN = prove
 (`!(p:int64). ~(p = word 0)
     ==> ALL (\g. contained g (p,s2n_crypto_parameters_size))
             (s2n_rkn_gaps_of p)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_rkn_gaps_of; s2n_fp_blk; s2n_fp_blko; ALL] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
         MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RKN_GAPS_OK = prove
 (`!(p:int64) (regions:(int64#num)list) (live:H->(int64#num)list) (h:H).
     (p = word 0 \/ MEM (p,s2n_crypto_parameters_size) (live h))
     ==> ALL (\g. ALL (nonoverlapping g) regions \/ EX (contained g) (live h))
             (s2n_rkn_gaps_of p)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[s2n_rkn_gaps_of; s2n_fp_blk; s2n_fp_blko; ALL] THEN
    ASM_REWRITE_TAC[S2N_RKN_ALL_EMPTY];
    DISCH_TAC THEN
    MP_TAC(SPEC `p:int64` S2N_RKN_GAPS_IN) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `g:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
    EXISTS_TAC `(p:int64,s2n_crypto_parameters_size)` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_RKN_ALL_FILTER = prove
 (`!(P:int64#num->bool) (f:int64#num->bool) (l:(int64#num)list).
     ALL P l ==> ALL P (FILTER f l)`,
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

let S2N_RKN_ZOK = prove
 (`!pc ka io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (regions:(int64#num)list) (hd:int64) (hs:num) (s:armstate).
     MEM (conn,s2n_connection_size) (live h) /\
     ALL (\k. ALL (nonoverlapping k) regions) (s2n_rkz_known pc ka 0 io iol) /\
     (read (memory :> bytes64 (word_add conn (word s2n_connection__initial))) s
        = word 0 \/
      MEM (read (memory :> bytes64
                   (word_add conn (word s2n_connection__initial))) s,
          s2n_crypto_parameters_size) (live h)) /\
     (read (memory :> bytes64 (word_add conn (word s2n_connection__secure))) s
        = word 0 \/
      MEM (read (memory :> bytes64
                   (word_add conn (word s2n_connection__secure))) s,
          s2n_crypto_parameters_size) (live h))
     ==> s2n_rkz_zok pc ka 0 io iol conn (s2n_rkn_list conn live h hd hs s)
           regions live h`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[s2n_rkz_zok; s2n_rkz_zone; ALL_APPEND; s2n_rkn_list;
              s2n_rkn_gaps; LET_DEF; LET_END_DEF; FILTER_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `conn:int64` S2N_RKZ_CPIECES_IN) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `p:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[GSYM EX_MEM] THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (\k. ALL (nonoverlapping k) (regions:(int64#num)list))
                     (s2n_rkz_known pc ka 0 io iol)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `k:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RKN_ALL_FILTER THEN
    MATCH_MP_TAC S2N_RKN_GAPS_OK THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_RKN_ALL_FILTER THEN
    MATCH_MP_TAC S2N_RKN_GAPS_OK THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
    X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN BETA_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `b:int64#num` THEN
    ASM_REWRITE_TAC[S2N_RKZ_CONTAINED_REFL]]);;

let S2N_RKN_CONTAINED_ZERO = prove
 (`!(a:int64) (b:int64#num). contained (a,0) b`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64] THEN
  REWRITE_TAC[LT]);;

let S2N_RKN_EX_SELF = prove
 (`!(p:int64#num) (Z:(int64#num)list). MEM p Z ==> EX (contained p) Z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `p:int64#num` THEN ASM_REWRITE_TAC[S2N_RKZ_CONTAINED_REFL]);;

let S2N_RKN_ZF_SUB = prove
 (`!(W:(int64#num)list) (Z1:(int64#num)list) (Z2:(int64#num)list).
     ALL (\w. ALL (nonoverlapping w) Z1) W /\
     ALL (\p. EX (contained p) Z1) Z2
     ==> ALL (\w. ALL (nonoverlapping w) Z2) W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (\w. ALL (nonoverlapping w) (Z1:(int64#num)list)) W` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `w:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  BETA_TAC THEN
  UNDISCH_TAC `ALL (\p. EX (contained p) (Z1:(int64#num)list)) Z2` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `p:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
  EXISTS_TAC `Z1:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let S2N_RKN_GAPS_EX = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (p:int64).
     (p = word 0 \/ MEM (p,s2n_crypto_parameters_size) L)
     ==> ALL (\g. EX (contained g) (s2n_rkz_zone pc ka kl io iol conn L))
             (s2n_rkn_gaps_of p)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[s2n_rkn_gaps_of; s2n_fp_blk; s2n_fp_blko; ALL] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_RKZ_ZONE_KNOWN THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN
    REWRITE_TAC[s2n_rkz_known; MEM; S2N_RKN_CONTAINED_ZERO];
    DISCH_TAC THEN
    MP_TAC(SPEC `p:int64` S2N_RKN_GAPS_IN) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `g:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN MATCH_MP_TAC S2N_RKZ_ZONE_LIVE THEN
    EXISTS_TAC `(p:int64,s2n_crypto_parameters_size)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RKN_ZONE_SUB = prove
 (`!pc ka io iol (conn:int64) (live:H->(int64#num)list) (h:H) (hd:int64)
    (hs:num) (s:armstate).
     (read (memory :> bytes64 (word_add conn (word s2n_connection__initial))) s
        = word 0 \/
      MEM (read (memory :> bytes64
                   (word_add conn (word s2n_connection__initial))) s,
          s2n_crypto_parameters_size)
         (FILTER (\b. ~(b = (hd,hs))) (live h))) /\
     (read (memory :> bytes64 (word_add conn (word s2n_connection__secure))) s
        = word 0 \/
      MEM (read (memory :> bytes64
                   (word_add conn (word s2n_connection__secure))) s,
          s2n_crypto_parameters_size) (FILTER (\b. ~(b = (hd,hs))) (live h)))
     ==> ALL (\p. EX (contained p)
             (s2n_rkz_zone pc ka 0 io iol conn
                (FILTER (\b. ~(b = (hd,hs))) (live h))))
        (s2n_rkz_zone pc ka 0 io iol conn (s2n_rkn_list conn live h hd hs s))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  GEN_REWRITE_TAC RAND_CONV [s2n_rkz_zone] THEN
  REWRITE_TAC[ALL_APPEND; s2n_rkn_list; s2n_rkn_gaps;
              LET_DEF; LET_END_DEF; FILTER_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:int64#num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC S2N_RKN_EX_SELF THEN
    REWRITE_TAC[s2n_rkz_zone; MEM_APPEND] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:int64#num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC S2N_RKN_EX_SELF THEN
    REWRITE_TAC[s2n_rkz_zone; MEM_APPEND] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RKN_ALL_FILTER THEN
    MATCH_MP_TAC S2N_RKN_GAPS_EX THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_RKN_ALL_FILTER THEN
    MATCH_MP_TAC S2N_RKN_GAPS_EX THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN X_GEN_TAC `p:int64#num` THEN
    STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC S2N_RKN_EX_SELF THEN
    REWRITE_TAC[s2n_rkz_zone; MEM_APPEND; MEM_FILTER] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_RKN_ZF_WIN_CP = prove
 (`!pc ka io iol (conn:int64) (live:H->(int64#num)list) (h:H) (hd:int64)
    (hs:num) (s:armstate) (B:int64#num) (w:int64#num).
     PAIRWISE nonoverlapping (live h) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkz_known pc ka 0 io iol))
         (live h) /\
     MEM B (live h) /\ contained w B /\
     nonoverlapping B (conn,s2n_connection_size) /\
     ALL (nonoverlapping w) (s2n_rkn_gaps conn s) /\
     (B = s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__initial))) s)
        s2n_crypto_parameters_size \/
      B = s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__secure))) s)
        s2n_crypto_parameters_size)
     ==> ALL (nonoverlapping w)
           (s2n_rkz_zone pc ka 0 io iol conn
              (s2n_rkn_list conn live h hd hs s))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_RKZ_ZONE_APART_GEN THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `B:int64#num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_ALL_NONOV_R THEN EXISTS_TAC `B:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\b. ALL (\x. nonoverlapping x b)
                           (s2n_rkz_known pc ka 0 io iol))
                     ((live:H->(int64#num)list) h)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `B:int64#num`) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[ALL_MEM];
    REWRITE_TAC[s2n_rkn_list; LET_DEF; LET_END_DEF; FILTER_APPEND;
                ALL_APPEND] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RKN_ALL_FILTER THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN X_GEN_TAC `b:int64#num` THEN
      STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `B:int64#num` THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
      MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
      EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (fun th ->
        is_disj(concl th) && rkz_has_const "s2n_fp_blk" (concl th))) THEN
      ASM_MESON_TAC[]]]);;

let s2n_rkn_nonov_off (c:term) (o1:int) (n1:int) (o2:int) (n2:int) : tactic =
  let tm x = mk_small_numeral x in
  MP_TAC(SPECL [c; tm o1; tm n1; tm o2; tm n2] S2N_NONOV_OFFSETS) THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC];;

let S2N_RKN_GAPS_OWN = prove
 (`!(p:int64).
     ALL (nonoverlapping (s2n_fp_blko p 40 432)) (s2n_rkn_gaps_of p) /\
     ALL (nonoverlapping (s2n_fp_blko p 936 8)) (s2n_rkn_gaps_of p)`,
  GEN_TAC THEN ASM_CASES_TAC `p:int64 = word 0` THENL
   [ASM_REWRITE_TAC[s2n_rkn_gaps_of; s2n_fp_blk; s2n_fp_blko; ALL] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
    REWRITE_TAC[];
    ASM_REWRITE_TAC[s2n_rkn_gaps_of; s2n_fp_blk; s2n_fp_blko; ALL] THEN
    REPEAT CONJ_TAC THENL
     [s2n_rkn_nonov_off `p:int64` 40 432 0 40;
      s2n_rkn_nonov_off `p:int64` 40 432 472 464;
      s2n_rkn_nonov_off `p:int64` 40 432 944 8;
      s2n_rkn_nonov_off `p:int64` 936 8 0 40;
      s2n_rkn_nonov_off `p:int64` 936 8 472 464;
      s2n_rkn_nonov_off `p:int64` 936 8 944 8]]);;

let S2N_RKN_GAPS_APART = prove
 (`!(q:int64) (w:int64#num).
     (q = word 0 \/ nonoverlapping w (q,s2n_crypto_parameters_size))
     ==> ALL (nonoverlapping w) (s2n_rkn_gaps_of q)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[s2n_rkn_gaps_of; s2n_fp_blk; s2n_fp_blko; ALL] THEN
    SPEC_TAC(`w:int64#num`,`w:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPEC `q:int64` S2N_RKN_GAPS_IN) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `g:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(q:int64,s2n_crypto_parameters_size)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_RKN_WCP_GAPS_I = prove
 (`!(ini:int64) (sec:int64) off n.
     (off = 40 /\ n = 432 \/ off = 936 /\ n = 8) /\
     (sec = word 0 \/
      nonoverlapping (s2n_fp_blko ini off n) (sec,s2n_crypto_parameters_size))
     ==> ALL (nonoverlapping (s2n_fp_blko ini off n))
             (APPEND (s2n_rkn_gaps_of ini) (s2n_rkn_gaps_of sec))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC) o
      check (fun th -> is_disj(concl th) && is_conj(lhand(concl th)) &&
        can (find_term (fun t -> t = `off:num`)) (concl th))) THEN
    REWRITE_TAC[S2N_RKN_GAPS_OWN];
    MATCH_MP_TAC S2N_RKN_GAPS_APART THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_RKN_WCP_GAPS_S = prove
 (`!(ini:int64) (sec:int64) off n.
     (off = 40 /\ n = 432 \/ off = 936 /\ n = 8) /\
     (ini = word 0 \/
      nonoverlapping (s2n_fp_blko sec off n) (ini,s2n_crypto_parameters_size))
     ==> ALL (nonoverlapping (s2n_fp_blko sec off n))
             (APPEND (s2n_rkn_gaps_of ini) (s2n_rkn_gaps_of sec))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RKN_GAPS_APART THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC) o
      check (fun th -> is_disj(concl th) && is_conj(lhand(concl th)) &&
        can (find_term (fun t -> t = `off:num`)) (concl th))) THEN
    REWRITE_TAC[S2N_RKN_GAPS_OWN]]);;

let S2N_RKN_ZF_WCP = prove
 (`!pc ka io iol (conn:int64) (live:H->(int64#num)list) (h:H) (hd:int64)
    (hs:num) (s:armstate) (p:int64) (q:int64) off n.
     PAIRWISE nonoverlapping (live h) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkz_known pc ka 0 io iol))
         (live h) /\
     (p = word 0 \/ MEM (p,s2n_crypto_parameters_size) (live h)) /\
     (p = word 0 \/
      nonoverlapping (p,s2n_crypto_parameters_size)
                     (conn,s2n_connection_size)) /\
     (p = word 0 \/ q = word 0 \/
      nonoverlapping (p,s2n_crypto_parameters_size)
                     (q,s2n_crypto_parameters_size)) /\
     (off = 40 /\ n = 432 \/ off = 936 /\ n = 8) /\
     ((p = read (memory :> bytes64
                  (word_add conn (word s2n_connection__initial))) s /\
       q = read (memory :> bytes64
                  (word_add conn (word s2n_connection__secure))) s) \/
      (p = read (memory :> bytes64
                  (word_add conn (word s2n_connection__secure))) s /\
       q = read (memory :> bytes64
                  (word_add conn (word s2n_connection__initial))) s))
     ==> ALL (nonoverlapping (s2n_fp_blko p off n))
           (s2n_rkz_zone pc ka 0 io iol conn
              (s2n_rkn_list conn live h hd hs s))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [ASM_REWRITE_TAC[s2n_fp_blko; S2N_RKN_ALL_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (p:int64,s2n_crypto_parameters_size)
                  ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (p:int64,s2n_crypto_parameters_size)
                  (conn:int64,s2n_connection_size)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:int64) = word 0 \/ nonoverlapping
                  (p:int64,s2n_crypto_parameters_size)
                  (q:int64,s2n_crypto_parameters_size)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `contained (s2n_fp_blko (p:int64) off n)
                  (p:int64,s2n_crypto_parameters_size)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_blko] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC) o
      check (fun th -> is_disj(concl th) && is_conj(lhand(concl th)) &&
        can (find_term (fun t -> t = `off:num`)) (concl th)) ) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:int64) = word 0 \/ nonoverlapping
                  (s2n_fp_blko (p:int64) off n)
                  (q:int64,s2n_crypto_parameters_size)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun d -> DISJ1_TAC THEN ACCEPT_TAC d)
       (fun nn -> DISJ2_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
          EXISTS_TAC `(p:int64,s2n_crypto_parameters_size)` THEN
          ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
          ACCEPT_TAC nn) o
     check (fun th -> is_disj(concl th) &&
        (try lhand(concl th) = `(q:int64) = word 0` with Failure _ -> false) &&
        can (find_term (fun t -> t = `p:int64`)) (concl th) &&
        not (can (find_term (fun t -> t = `off:num`)) (concl th))));
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (s2n_fp_blko (p:int64) off n))
                     (s2n_rkn_gaps conn (s:armstate))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_rkn_gaps] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
      check (fun th -> is_disj(concl th) && is_conj(lhand(concl th)) &&
        can (find_term (fun t -> t = `q:int64`)) (concl th) &&
        not (can (find_term (fun t -> t = `off:num`)) (concl th))))
      THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `p:int64`
                              then SUBST_ALL_TAC th else NO_TAC) THEN
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhs(concl th) = `q:int64`
        then SUBST_ALL_TAC th else NO_TAC) THEN
      MATCH_MP_TAC S2N_RKN_WCP_GAPS_I THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if is_disj(concl th) && is_conj(lhand(concl th))
                              then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhs(concl th) = `p:int64`
        then SUBST_ALL_TAC th else NO_TAC) THEN
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhs(concl th) = `q:int64`
        then SUBST_ALL_TAC th else NO_TAC) THEN
      MATCH_MP_TAC S2N_RKN_WCP_GAPS_S THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if is_disj(concl th) && is_conj(lhand(concl th))
                              then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`; `(p:int64,s2n_crypto_parameters_size)`;
                `s2n_fp_blko (p:int64) off n`] S2N_RKN_ZF_WIN_CP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
             check (fun th -> is_disj(concl th) && is_conj(lhand(concl th)) &&
               can (find_term (fun t -> t = `q:int64`)) (concl th) &&
               not (can (find_term (fun t -> t = `off:num`)) (concl th))))
           THENL
            [DISJ1_TAC; DISJ2_TAC] THEN
            FIRST_X_ASSUM(fun th ->
              if is_eq(concl th) && lhs(concl th) = `p:int64`
              then SUBST_ALL_TAC th else NO_TAC) THEN
            REWRITE_TAC[s2n_fp_blk] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_RKN_ZONE_SUB1 = prove
 (`!(w:int64#num) (Z1:(int64#num)list) (Z2:(int64#num)list).
     ALL (nonoverlapping w) Z1 /\ ALL (\p. EX (contained p) Z1) Z2
     ==> ALL (nonoverlapping w) Z2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`[w:int64#num]`; `Z1:(int64#num)list`; `Z2:(int64#num)list`]
               S2N_RKN_ZF_SUB) THEN
  REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The glue of the proof of N                                                *)
(* ========================================================================= *)

(* the form of the facts of the owned blocks, for the zone lemmas *)
let S2N_RKN_BLK_FORM = prove
 (`!(p:int64) (X:int64#num).
     nonoverlapping (s2n_fp_blk p s2n_crypto_parameters_size) X
     ==> (p = word 0 \/ nonoverlapping (p,s2n_crypto_parameters_size) X)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_fp_blk] THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN ASM_REWRITE_TAC[]);;

let S2N_RKN_BLK_FORM2 = prove
 (`!(p:int64) (q:int64).
     nonoverlapping (s2n_fp_blk p s2n_crypto_parameters_size)
                    (s2n_fp_blk q s2n_crypto_parameters_size)
     ==> (p = word 0 \/ q = word 0 \/
          nonoverlapping (p,s2n_crypto_parameters_size)
                         (q,s2n_crypto_parameters_size))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_fp_blk] THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `q:int64 = word 0` THEN ASM_REWRITE_TAC[]);;

let S2N_RKN_WIN_KNOWN0 = prove
 (`!pc ka kl io iol (w:int64#num).
     ALL (nonoverlapping w) (s2n_rkz_known pc ka kl io iol)
     ==> ALL (nonoverlapping w) (s2n_rkz_known pc ka 0 io iol)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_RKN_KNOWN0 THEN
  EXISTS_TAC `kl:num` THEN ASM_REWRITE_TAC[S2N_RKN_NONOV_ZERO]);;

(* the table of the transfer lemmas of N: those of F for the parts that do  *)
(* not read the crypto parameter blocks, the lemmas of the zone with the    *)
(* pieces of the blocks for those that do                                   *)
let s2n_rkn_xf_table : (string * thm) list ref = ref [];;

let () =
  let own = ["s2n_int_choice"; "s2n_int_suite"; "s2n_int_out"; "s2n_cfg_ok"] in
  s2n_rkn_xf_table :=
    map (fun (n,a,z) -> (n, s2n_rkz_xf_build a z))
     ["s2n_int_choice", S2N_AGREE_CHOICE, S2N_RKN_ZC_FPL_CHOICE;
      "s2n_int_suite", S2N_AGREE_SUITE, S2N_RKN_ZC_FPL_SUITE;
      "s2n_int_out", S2N_AGREE_INT_OUT, S2N_RKN_ZC_FPL_INT_OUT;
      "s2n_cfg_ok", S2N_AGREE_CFG_OK, S2N_RKN_ZC_FPL_CFG_OK] @
    filter (fun (n,_) -> not (mem n own)) !s2n_rkz_xf_table;;

let S2N_RKN_XFER_ANY_TAC : tactic =
  fun (asl,w) ->
    let (h,_) = strip_comb w in
    let name = (try fst(dest_const h)
                with Failure _ -> failwith "S2N_RKN_XFER_ANY_TAC: head") in
    let xf = (try assoc name !s2n_rkn_xf_table
              with Failure _ ->
                failwith ("S2N_RKN_XFER_ANY_TAC: no lemma for " ^ name)) in
    S2N_XFER_TAC xf (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The blocks of the crypto parameters among the blocks that the connection  *)
(* owns, in the form that the zone lemmas use                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RKN_MEM_FORM = prove
 (`!(p:int64) (L:(int64#num)list).
     (SND (s2n_fp_blk p s2n_crypto_parameters_size) = 0 \/
      MEM (s2n_fp_blk p s2n_crypto_parameters_size) L)
     ==> (p = word 0 \/ MEM (p,s2n_crypto_parameters_size) L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_fp_blk; SND] THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN ASM_REWRITE_TAC[ARITH_EQ]);;

let s2n_rkn_heap_cp_stmt =
 `!pc cfg ms (conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> (read (memory :> bytes64 (word_add conn (word 168))) s = word 0 \/
          MEM (read (memory :> bytes64 (word_add conn (word 168))) s,952)
              (live h)) /\
         (read (memory :> bytes64 (word_add conn (word 176))) s = word 0 \/
          MEM (read (memory :> bytes64 (word_add conn (word 176))) s,952)
              (live h)) /\
         (read (memory :> bytes64 (word_add conn (word 168))) s = word 0 \/
          nonoverlapping (read (memory :> bytes64
                            (word_add conn (word 168))) s,952) (conn,4280)) /\
         (read (memory :> bytes64 (word_add conn (word 176))) s = word 0 \/
          nonoverlapping (read (memory :> bytes64
                            (word_add conn (word 176))) s,952) (conn,4280)) /\
         (read (memory :> bytes64 (word_add conn (word 168))) s = word 0 \/
          read (memory :> bytes64 (word_add conn (word 176))) s = word 0 \/
          nonoverlapping (read (memory :> bytes64
                            (word_add conn (word 168))) s,952)
                         (read (memory :> bytes64
                            (word_add conn (word 176))) s,952)) /\
         (read (memory :> bytes64 (word_add conn (word 176))) s = word 0 \/
          read (memory :> bytes64 (word_add conn (word 168))) s = word 0 \/
          nonoverlapping (read (memory :> bytes64
                            (word_add conn (word 176))) s,952)
                         (read (memory :> bytes64
                            (word_add conn (word 168))) s,952))`;;

let S2N_RKN_HEAP_CP = prove(s2n_rkn_heap_cp_stmt,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if rkz_head_is "PAIRWISE" (concl th) &&
       rkz_has_const "s2n_owned" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_RKN_PW12
           (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if rkz_is_all (concl th) && rkz_has_const "s2n_owned" (concl th) &&
       rkz_has_const "MEM" (concl th) && rkz_has_const "SND" (concl th) &&
       not (rkz_has_const "nonoverlapping" (concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF;
                                           LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_RKN_MEM_FORM THEN FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_RKN_BLK_FORM THEN FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_RKN_BLK_FORM2 THEN FIRST_ASSUM ACCEPT_TAC]);;
