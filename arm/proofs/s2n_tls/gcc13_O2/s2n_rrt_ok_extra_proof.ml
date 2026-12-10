(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the proof of the fact        *)
(* S2N_RRT_OK_EXTRA of s2n_rrt_ok_extra_spec.ml from the head invariant:     *)
(* when the cipher of the crypto parameters that the record parse uses is    *)
(* the null cipher of the image, the parse block is the initial block of the *)
(* connection.                                                               *)
(*                                                                           *)
(* The parse block p is the initial block ip or the client's block cp (the   *)
(* server's block is not used in the server mode). The pointer cp is the     *)
(* initial block until the first Finished message is in the trace and the    *)
(* secure block after it (s2n_int_misc). With the secure block and at least  *)
(* one Finished message the trace is not empty, so that the choices of the   *)
(* handshake are legal (s2n_int_choice, s2n_rel_choice): the suite of the    *)
(* secure block has an IANA value that is a known TLS 1.3 suite, not 0. The  *)
(* suite is one of the static suites of the image (s2n_int_suite) and the    *)
(* only static suite with the IANA value 0 is the null suite (the table      *)
(* s2n_static_suites_gcc13_O2, with its IANA values s2n_lib_static_tab). The *)
(* record algorithm of a static suite other than the null suite is 0 or a    *)
(* static record algorithm other than the null one (s2n_lib_init), and it is *)
(* not 0 as it lies in the data segment (s2n_int_suite); the cipher of a     *)
(* static record algorithm other than the null one is not the null cipher    *)
(* (the last conjunct of s2n_lib_static_tab). The lemmas are the pieces:     *)
(*  - S2N_RRT_OX_TABLES: the static tables give that the cipher of the       *)
(*    record algorithm of a suite with IANA value other than 0 is not the    *)
(*    null cipher;                                                           *)
(*  - S2N_RRT_OX_CHOICE: the choices give the IANA value (not 0);            *)
(*  - S2N_RRT_OX_NZ: an address of the data segment is not 0;                *)
(*  - the others are the pure steps of the glue.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ok_extra_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* An address of the data segment of the image is not 0.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_OX_NZ = prove
 (`!(pc:num) (a:int64) (n:num).
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\ 0 < n /\
     contained (a,n) (word(pc + libs2n_data):int64,libs2n_data_size)
     ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq (concl th) && lhs (concl th) = `a:int64`)) THEN
  FIRST_X_ASSUM(MP_TAC o
    REWRITE_RULE[contained; contained_modulo; DIMINDEX_64] o
    check (fun th -> can (find_term (fun t -> is_const t &&
                                      fst(dest_const t) = "contained"))
                         (concl th))) THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[VAL_WORD_0; VAL_WORD; DIMINDEX_64; CONG; ADD_CLAUSES] THEN
  SUBGOAL_THEN `(pc + libs2n_data) MOD 2 EXP 64 = pc + libs2n_data`
    SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((pc + libs2n_data) + j) MOD 2 EXP 64 =
                (pc + libs2n_data) + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Small facts: the sum of an offset and a constant in the form of the       *)
(* tables, the only static suite with the IANA value 0 is the null suite,    *)
(* the big-endian read of two zero bytes.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_OX_WADD = prove
 (`!(pc:num) (a:num) (k:num).
     word_add (word (pc + a):int64) (word k) = word (pc + (a + k))`,
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_RRT_OX_E1 = prove
 (`ALL (\(a,iana,auth,prf,minv). a = data_s2n_null_cipher_suite ==> iana = 0)
       s2n_static_suites_gcc13_O2`,
  REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RRT_OX_BE16_LE = prove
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

(* ------------------------------------------------------------------------- *)
(* The static tables: the cipher of the record algorithm of a static suite   *)
(* with the IANA value other than 0 is not the null cipher.                  *)
(* ------------------------------------------------------------------------- *)

(* the lists of the tables as membership facts: ALL P l as !x. MEM x l ==>   *)
(* P x, EX P l as ?x. P x /\ MEM x l, with the tuples taken apart            *)

let rrt_ox_memform th = CONV_RULE (DEPTH_CONV GEN_BETA_CONV)
  (REWRITE_RULE[GSYM ALL_MEM; GSYM EX_MEM; FORALL_PAIR_THM; EXISTS_PAIR_THM]
     th);;

let rrt_ox_is_mem th =
  match concl th with Comb(Comb(Const("MEM",_),_),_) -> true | _ -> false;;

let rrt_ox_has_const nm t =
  can (find_term (fun u -> is_const u && fst(dest_const u) = nm)) t;;

let rrt_ox_nm (n:string) (f:unit -> 'a) : 'a =
  try f () with Failure m -> failwith ("rrt_ox_nm " ^ n ^ ": " ^ m);;

(* a universal fact of n variables whose consequent after the MEM            *)
(* antecedent satisfies pred                                                 *)

let rrt_ox_forall_n (n:int) (pred:term->bool) (ths:thm list) : thm =
  find (fun th ->
    is_forall (concl th) &&
    (let (vs,b) = strip_forall (concl th) in
     length vs = n && is_imp b && pred (snd(dest_imp b)))) ths;;

let rrt_ox_be16_zero =
  REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV
    (SPECL [`word (pc + a + 24):int64`; `s:armstate`; `0`]
           S2N_RRT_OX_BE16_LE));;

(* the proof once the suite (a,b,c,d,e) of the tables is chosen: the facts   *)
(* of the tables at it (found by shape), then the chain: the suite is not    *)
(* the null suite (its IANA value is not 0), so its record algorithm is not  *)
(* the null one, it is a static record algorithm (not 0), not the null one,  *)
(* and its cipher is not the null cipher                                     *)

let rrt_ox_tables_tac : tactic = fun (asl,w) ->
  let ths = map snd asl in
  let abcde = [`a:num`; `b:num`; `c:num`; `d:num`; `e:num`] in
  let memth = rrt_ox_nm "memth" (fun () ->
    find (fun th -> rrt_ox_is_mem th &&
                    rrt_ox_has_const "s2n_static_suites_gcc13_O2"
                      (concl th)) ths) in
  let inst th = MP (SPECL abcde th) memth in
  let e1 = rrt_ox_nm "e1" (fun () -> inst (rrt_ox_forall_n 5 (fun c ->
    is_imp c && is_eq(lhand c) && rand(lhand c) = `1067208` &&
    is_eq(rand c) && rand(rand c) = `0`) ths)) in
  let tab = rrt_ox_nm "tab" (fun () -> inst (rrt_ox_forall_n 5 (fun c ->
    is_conj c && rrt_ox_has_const "bytes16" (lhand c)) ths)) in
  let nn = rrt_ox_nm "nn" (fun () -> inst (rrt_ox_forall_n 5 (fun c ->
    is_imp c && is_neg (lhand c)) ths)) in
  let ra = rrt_ox_nm "ra" (fun () -> inst (rrt_ox_forall_n 5 (fun c ->
    is_disj c) ths)) in
  let be = rrt_ox_nm "be" (fun () -> find (fun th ->
    is_neg(concl th) && rrt_ox_has_const "s2n_rd_be16" (concl th)) ths) in
  let ranz = rrt_ox_nm "ranz" (fun () -> find (fun th ->
    is_neg(concl th) && is_eq(rand(concl th)) &&
    rand(rand(concl th)) = `word 0:int64` &&
    rrt_ox_has_const "bytes64" (concl th) &&
    not(rrt_ox_has_const "s2n_rd_be16" (concl th)) &&
    not(rrt_ox_has_const "MEM" (concl th)) &&
    can (find_term (fun u -> u = `a:num`)) (concl th)) ths) in
  let tras = rrt_ox_nm "tras" (fun () -> rrt_ox_forall_n 2 (fun c ->
    is_imp c && is_neg (lhand c)) ths) in
  let f1 = rrt_ox_nm "f1" (fun () ->
    rrt_pq_prove [("e1",e1); ("t1",CONJUNCT1 tab); ("be",be);
                  ("bl",rrt_ox_be16_zero)]
      `~(a = 1067208)`
      (DISCH_TAC THEN
       SUBGOAL_THEN `b = 0` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
       DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[])) in
  let f2 = MP nn f1 in
  let f3 = rrt_ox_nm "f3" (fun () ->
    rrt_pq_prove [("ra",ra); ("nz",ranz)]
      `?r1 r2. read (memory :> bytes64 (word (pc + a + 48))) s =
               word (pc + r1) /\ MEM (r1,r2) s2n_static_ras_gcc13_O2`
      (ASM_MESON_TAC[])) in
  (X_CHOOSE_THEN `r1:num` (X_CHOOSE_THEN `r2:num` STRIP_ASSUME_TAC) f3 THEN
   W(fun (asl2,w2) ->
     let ths2 = map snd asl2 in
     let eqr = rrt_ox_nm "eqr" (fun () -> find (fun th ->
       is_eq(concl th) && rand(concl th) = `word (pc + r1):int64`) ths2) in
     let memr = rrt_ox_nm "memr" (fun () -> find (fun th ->
       rrt_ox_is_mem th &&
       rrt_ox_has_const "s2n_static_ras_gcc13_O2" (concl th)) ths2) in
     let f4 = rrt_ox_nm "f4" (fun () ->
       rrt_pq_prove [("eq",eqr); ("f2",f2)] `~(r1 = 1029728)`
         (DISCH_TAC THEN ASM_MESON_TAC[])) in
     let g1 = rrt_ox_nm "g1" (fun () ->
       MP (MP (SPECL [`r1:num`; `r2:num`] tras) memr) f4) in
     ASM_REWRITE_TAC[g1])) (asl,w);;

let S2N_RRT_OX_TABLES = prove
 (`!(pc:num) (s:armstate) (su:int64).
     EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2 /\
     s2n_lib_static_tab pc s /\ s2n_lib_init pc s /\
     ~(s2n_rd_be16 (word_add su (word 24)) s = word 0) /\
     ~(read (memory :> bytes64 (word_add su (word 48))) s = word 0)
     ==> ~(read (memory :> bytes64
               (read (memory :> bytes64 (word_add su (word 48))) s)) s =
           word(pc + 1017784))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_lib_static_tab; s2n_lib_init]) THEN
  POP_ASSUM_LIST(fun ths ->
    MAP_EVERY ASSUME_TAC (rev (flat (map rrt_pq_flatc ths)))) THEN
  ASSUME_TAC(rrt_ox_memform S2N_RRT_OX_E1) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_const t &&
          (fst(dest_const t) = "ALL" || fst(dest_const t) = "EX"))) (concl th)
    then rrt_ox_memform th else th) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `d:num`
      (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)))) o
    check (fun th -> is_exists (concl th) &&
                     can (find_term (fun t -> t = `su:int64`))
                         (concl th))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq (concl th) && lhs (concl th) = `su:int64`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RRT_OX_WADD]) THEN
  REWRITE_TAC[S2N_RRT_OX_WADD] THEN
  rrt_ox_tables_tac);;

(* ------------------------------------------------------------------------- *)
(* The choices of the handshake: with messages, the IANA value of the suite  *)
(* of the secure block is not 0 (it is one of the three TLS 1.3 suites).     *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_OX_CHOICE = prove
 (`!(cfg:tls_cfg) (conn:int64) (ms:(byte list)list) (s:armstate).
     ~(ms = []) /\ s2n_int_choice cfg conn ms s
     ==> ~(s2n_conn_suite conn s = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_int_choice cfg conn ms s` THEN
  REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` (MP_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[s2n_rel_choice] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> rrt_ox_has_const "tls_suite_legal" (concl th))) THEN
  REWRITE_TAC[tls_suite_legal; tls_suite_known] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The pure steps of the glue.                                               *)
(* ------------------------------------------------------------------------- *)

(* the parse block of a server is the initial or the client's block *)

let S2N_RRT_OX_PARSE = prove
 (`!(apv:byte) (t:byte) (hc:bool) (ip:int64) (cp:int64) (spp:int64).
     s2n_record_parse_params_gcc13_O2 apv t hc (word 0:int32) ip cp spp = ip \/
     s2n_record_parse_params_gcc13_O2 apv t hc (word 0:int32) ip cp spp = cp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_params_gcc13_O2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* a Finished message in the trace: the trace is not empty *)

let S2N_RRT_OX_NFIN = prove
 (`!(ms:(byte list)list). 1 <= tls_nfin ms ==> ~(ms = [])`,
  GEN_TAC THEN ASM_CASES_TAC `ms:(byte list)list = []` THEN
  ASM_REWRITE_TAC[tls_nfin; FILTER; LENGTH] THEN ARITH_TAC);;

(* the client's block of the connection *)

let S2N_RRT_OX_MISC = prove
 (`!(conn:int64) (g:tls_ghost) (s:armstate).
     s2n_int_misc conn g s
     ==> read (memory :> bytes64 (word_add conn (word 576))) s =
         (if 1 <= tls_nfin (tls_ev_msgs (tls_g_tr g))
          then read (memory :> bytes64 (word_add conn (word 176))) s
          else read (memory :> bytes64 (word_add conn (word 168))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_misc; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the secure block: its suite is a static suite with a known IANA value,    *)
(* so the cipher of its record algorithm is not the null cipher              *)

let S2N_RRT_OX_GLUE = prove
 (`!(pc:num) (s:armstate) (sec:int64) (p:int64) (cs:int64) (ra:int64)
    (c:int64).
     p = sec /\
     cs = read (memory :> bytes64 p) s /\
     ra = read (memory :> bytes64 (word_add cs (word 48))) s /\
     c = read (memory :> bytes64 ra) s /\
     EX (\t. read (memory :> bytes64 sec) s = word(pc + FST t))
        s2n_static_suites_gcc13_O2 /\
     contained (read (memory :> bytes64
                  (word_add (read (memory :> bytes64 sec) s) (word 48))) s,
                24) (word(pc + libs2n_data):int64,libs2n_data_size) /\
     s2n_lib_static_tab pc s /\ s2n_lib_init pc s /\
     ~(s2n_rd_be16 (word_add (read (memory :> bytes64 sec) s) (word 24)) s =
       word 0) /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64
     ==> ~(c = word (pc + 1017784))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq (concl th) && lhs (concl th) = `c:int64`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq (concl th) && lhs (concl th) = `ra:int64`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq (concl th) && lhs (concl th) = `cs:int64`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq (concl th) && lhs (concl th) = `p:int64`)) THEN
  MP_TAC(SPECL [`pc:num`; `s:armstate`;
                `read (memory :> bytes64 (sec:int64)) (s:armstate)`]
               S2N_RRT_OX_TABLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`pc:num`;
                  `read (memory :> bytes64 (word_add (read (memory :> bytes64
                     (sec:int64)) (s:armstate)) (word 48))) s`; `24`]
                 S2N_RRT_OX_NZ) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* the case analysis of the conclusion *)

let S2N_RRT_OX_LOGIC = prove
 (`!(p:int64) (ip:int64) (cp:int64) (r168:int64) (r176:int64) (nf:bool)
    (c:int64) (nl:int64).
     (p = ip \/ p = cp) /\ ip = r168 /\ cp = (if nf then r176 else r168) /\
     (nf ==> p = r176 ==> ~(c = nl))
     ==> c = nl ==> p = r168`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `nf:bool` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                  lhs(concl th) = `cp:int64`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* D1b-xv: no protected record is read before the server's Finished.         *)
(*                                                                           *)
(* s2n_int_misc has the last conjunct s2n_int_noprot g (the records read are *)
(* plaintext while the trace has no Finished message). The record that the   *)
(* call opens is protected only if the cipher of the parse block is not the  *)
(* null cipher, and then a Finished message is in the trace: with none, the  *)
(* client's block is the initial block (s2n_int_misc), whose suite is the    *)
(* null suite (s2n_int_suite), whose record algorithm is the null one        *)
(* (s2n_lib_init), whose cipher is the null cipher (the relocated slot of    *)
(* the null record algorithm).                                               *)
(* ------------------------------------------------------------------------- *)

(* the cipher of the null record algorithm, from the relocations of the      *)
(* loader                                                                    *)

let S2N_RRT_OX_NULL_CIPHER = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1029728))) s =
         word(pc + 1017784)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if rrt_ox_has_const "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xfb660]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* the predicate of the records read at the ghost state after a record       *)

let S2N_RRT_OX_NOPROT_G1 = prove
 (`!(g:tls_ghost) ty d (p:bool) k.
     s2n_int_noprot g /\ (tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0 ==> ~p)
     ==> s2n_int_noprot (s2n_rio_g1 g ty d p k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_noprot; S2N_RRT_G1_FIELDS; FILTER_APPEND] THEN
  REWRITE_TAC[FILTER; tls_rec_prot] THEN
  ASM_CASES_TAC `p:bool` THEN
  ASM_REWRITE_TAC[APPEND_NIL; NOT_CONS_NIL; APPEND_EQ_NIL] THEN
  CONV_TAC TAUT);;

(* the parse block is the initial block when there is no Finished message *)

let S2N_RRT_OX_LOGIC2 = prove
 (`!(p:int64) (ip:int64) (cp:int64) (r168:int64) (r176:int64) (nf:bool).
     (p = ip \/ p = cp) /\ ip = r168 /\ cp = (if nf then r176 else r168)
     ==> ~nf ==> p = r168`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `nf:bool` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                  lhs(concl th) = `cp:int64`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proofs from the invariant: the premises are put among the assumptions *)
(* (the head state is split by S2N_MP_HEAD_SPLIT), the parts that are used   *)
(* are picked by their shapes and the lemmas are applied to them.            *)
(* ------------------------------------------------------------------------- *)

let rrt_ox_hy : thm ref = ref TRUTH;;

let rrt_ox_is_app (name:string) (th:thm) : bool =
  let (h,_) = strip_comb(concl th) in
  is_const h && fst(dest_const h) = name;;

let rrt_ox_setup : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let r1 = CONJUNCT2 th in
    let mid = CONJUNCT1 r1 in
    let r2 = CONJUNCT2 r1 in
    let defs = CONJUNCT1 r2 in
    let r3 = CONJUNCT2 r2 in
    let t2h = CONJUNCT1 r3 in
    let side = CONJUNCT2 r3 in
    rrt_ox_hy := hy;
    MAP_EVERY ASSUME_TAC ([hy; mid] @ rrt_pq_flatc mid @ rrt_pq_flatc defs @
                          rrt_pq_flatc t2h @ rrt_pq_flatc side));;

(* the facts of the premises that the proofs use, by name: the parts of the  *)
(* head invariant at the entry state, the definitions of the ghosts of the   *)
(* parse (p, ip, cp, mode, cs, ra, c)                                        *)

let rrt_ox_facts (asl:(string*thm) list) : (string*thm) list =
  let ths = map snd asl in
  let nmx n f = rrt_ox_nm n f in
  let head = nmx "head" (fun () -> find (rrt_ox_is_app "s2n_drv_head") ths) in
  let hpts = rrt_pq_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT))) head) in
  let fl = nmx "fl" (fun () -> find (fun th ->
    aconv (concl th) `tls_g_fl (g:tls_ghost) = []`) hpts) in
  let k = nmx "k" (fun () -> find (rrt_ox_is_app "s2n_mp_K") hpts) in
  let kparts = rrt_pq_flatc (REWRITE_RULE [s2n_mp_K] k) in
  let pick nm = nmx nm (fun () -> find (rrt_ox_is_app nm) kparts) in
  let env = pick "s2n_srv_env" in
  let envparts = rrt_pq_flatc (REWRITE_RULE [s2n_srv_env] env) in
  let tab = nmx "tab" (fun () ->
    find (rrt_ox_is_app "s2n_lib_static_tab") envparts) in
  let init = nmx "init" (fun () ->
    find (rrt_ox_is_app "s2n_lib_init") envparts) in
  let initparts = rrt_pq_flatc (REWRITE_RULE [s2n_lib_init] init) in
  let null_ra = nmx "null_ra" (fun () -> find (fun th ->
    aconv (concl th)
     `read (memory :> bytes64 (word (pc + 1067208 + 48))) (s:armstate) =
      word (pc + 1029728)`) initparts) in
  let slot = MATCH_MP S2N_RRT_OX_NULL_CIPHER env in
  let misc_l = MATCH_MP S2N_RRT_OX_MISC (pick "s2n_int_misc") in
  let mode0 = CONJUNCT1 (REWRITE_RULE [s2n_srv_fields_in; LET_DEF; LET_END_DEF]
                           (pick "s2n_srv_fields_in")) in
  let choice = pick "s2n_int_choice" in
  let suite = rrt_pq_flatc
    (REWRITE_RULE [s2n_int_suite; LET_DEF; LET_END_DEF; WORD_ADD_0]
       (pick "s2n_int_suite")) in
  let ex = nmx "ex" (fun () -> find (rrt_ox_is_app "EX") suite) in
  let cont2 = nmx "cont2" (fun () ->
    el 1 (filter (rrt_ox_is_app "contained") suite)) in
  let suite_null = nmx "suite_null" (fun () -> find (fun th ->
    aconv (concl th)
     `read (memory :> bytes64 (read (memory :> bytes64
        (word_add conn (word 168))) (s:armstate))) s = word (pc + 1067208)`)
    suite) in
  let range = nmx "range" (fun () -> find (fun th ->
    aconv (concl th) `pc + libs2n_data + libs2n_data_size <= 2 EXP 64`)
    (rrt_pq_flatc (REWRITE_RULE [s2n_srv_env_hyp; s2n_srv_env_lib]
                     (CONJUNCT1 !rrt_ox_hy)))) in
  let dfn n = nmx ("def " ^ n) (fun () -> find (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = n && is_comb(rhs(concl th))) ths) in
  ["fl",fl; "tab",tab; "init",init; "null_ra",null_ra; "slot",slot;
   "misc_l",misc_l; "mode0",mode0; "choice",choice; "ex",ex; "cont2",cont2;
   "suite_null",suite_null; "range",range;
   "dp",dfn "p"; "dip",dfn "ip"; "dcp",dfn "cp"; "dmode",dfn "mode";
   "dcs",dfn "cs"; "dra",dfn "ra"; "dc",dfn "c"];;

(* the parse block is the initial block or the client's block: p = ip \/     *)
(* p = cp, and the client's block as a function of the Finished messages     *)

let rrt_ox_parse (f:string->thm) : thm * thm * term list =
  let dp = f "dp" in
  let mode0' = TRANS (f "dmode") (f "mode0") in
  let (_,args) = strip_comb (rhs (concl dp)) in
  let [apv;t;hc;_;ip;cp;spp] = args in
  let dp0 = REWRITE_RULE [mode0'] dp in
  let pp = REWRITE_RULE [SYM dp0]
    (SPECL [apv;t;hc;ip;cp;spp] S2N_RRT_OX_PARSE) in
  let cp_if = TRANS (f "dcp") (f "misc_l") in
  (pp,cp_if,[lhs (concl dp); ip; cp]);;

let rrt_ox_main : tactic = W(fun (asl,w) ->
  let fs = rrt_ox_facts asl in
  let f n = assoc n fs in
  let (pp,cp_if,[p;ip;cp]) = rrt_ox_parse f in
  let dip = f "dip" and dcs = f "dcs" and dra = f "dra" and dc = f "dc" in
  (* with a Finished message the client's block is the secure block, and the *)
  (* cipher of its record algorithm is not the null cipher                   *)
  let nf_tm = `1 <= tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost)))` in
  let sec =
    `read (memory :> bytes64 (word_add conn (word 176))) (s:armstate)` in
  let hp_tm = mk_eq(p,sec) in
  let nf_th = ASSUME nf_tm in
  let ms_ne = REWRITE_RULE [f "fl"; APPEND_NIL]
    (MP (ISPEC `tls_ev_msgs (tls_g_tr (g:tls_ghost))` S2N_RRT_OX_NFIN)
        nf_th) in
  let choice' = REWRITE_RULE [f "fl"; APPEND_NIL] (f "choice") in
  let suite_ne = MP (SPECL [`cfg:tls_cfg`; `conn:int64`;
      `tls_ev_msgs (tls_g_tr (g:tls_ghost))`; `s:armstate`] S2N_RRT_OX_CHOICE)
    (CONJ ms_ne choice') in
  let be = REWRITE_RULE [s2n_conn_suite; WORD_ADD_0] suite_ne in
  let hp_th = ASSUME hp_tm in
  let c = lhs (concl dc) and cs = lhs (concl dcs) and ra = lhs (concl dra) in
  let glue = MP (SPECL [`pc:num`; `s:armstate`; sec; p; cs; ra; c]
                       S2N_RRT_OX_GLUE)
    (end_itlist CONJ [hp_th; dcs; dra; dc; f "ex"; f "cont2"; f "tab";
                      f "init"; be; f "range"]) in
  let g_th = DISCH nf_tm (DISCH hp_tm glue) in
  let r168 =
    `read (memory :> bytes64 (word_add conn (word 168))) (s:armstate)` in
  let logic = MP (SPECL [p; ip; cp; r168; sec; nf_tm; c;
                         `word (pc + 1017784):int64`] S2N_RRT_OX_LOGIC)
    (end_itlist CONJ [pp; dip; cp_if; g_th]) in
  ACCEPT_TAC logic);;

let S2N_RRT_OK_EXTRA = prove(S2N_RRT_OK_EXTRA_STMT,
  rrt_ox_setup THEN rrt_ox_main);;

(* ------------------------------------------------------------------------- *)
(* D1b-xv: with the null cipher no Finished message is needed; a protected   *)
(* record (a cipher other than the null cipher) has one in the trace.        *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_OK_NOPROT_STMT =
  let body = mk_imp(list_mk_conj rrt_common_prem,
    rrt_parse "~(c = word (pc + 1017784)) ==> \
               ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0)") in
  list_mk_forall(frees body,body);;

let () =
  if frees S2N_RRT_OK_NOPROT_STMT <> [] then
    failwith "s2n_rrt_ok_extra_proof: frees";;

let rrt_ox_main2 : tactic = W(fun (asl,w) ->
  let fs = rrt_ox_facts asl in
  let f n = assoc n fs in
  let (pp,cp_if,[p;ip;cp]) = rrt_ox_parse f in
  let dip = f "dip" and dcs = f "dcs" and dra = f "dra" and dc = f "dc" in
  let nf_tm = `1 <= tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost)))` in
  let nf0_tm = `tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 0` in
  let nf0 = ASSUME nf0_tm in
  let not_nf = rrt_pq_prove [("a",nf0)] (mk_neg nf_tm) ASM_ARITH_TAC in
  let sec =
    `read (memory :> bytes64 (word_add conn (word 176))) (s:armstate)` in
  let r168 =
    `read (memory :> bytes64 (word_add conn (word 168))) (s:armstate)` in
  (* the parse block is the initial block, with the null suite, the null     *)
  (* record algorithm and the null cipher                                    *)
  let h_p = MP (MP (SPECL [p; ip; cp; r168; sec; nf_tm] S2N_RRT_OX_LOGIC2)
                   (CONJ pp (CONJ dip cp_if))) not_nf in
  let h_cs = TRANS (REWRITE_RULE [h_p] dcs) (f "suite_null") in
  let h_ra = TRANS (REWRITE_RULE [h_cs; S2N_RRT_OX_WADD] dra) (f "null_ra") in
  let h_c = TRANS (REWRITE_RULE [h_ra] dc) (f "slot") in
  let th = DISCH nf0_tm h_c in
  let (a,b) = dest_imp (concl th) in
  ACCEPT_TAC (EQ_MP (SYM (SPECL [b; a] CONTRAPOS_THM)) th));;

let S2N_RRT_OK_NOPROT = prove(S2N_RRT_OK_NOPROT_STMT,
  rrt_ox_setup THEN rrt_ox_main2);;
