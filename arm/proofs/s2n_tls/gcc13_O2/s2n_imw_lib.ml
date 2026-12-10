(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TACTICS OF THE PROOFS OF THE WRITE ITERATION OF s2n_negotiate_impl    *)
(* (S2N_IMW_ prefix): the proof of the iteration                             *)
(* (s2n_negotiate_impl_write_proof.ml) and the proofs of its label lemmas    *)
(* (s2n_imw_l*_proof.ml) share them.                                         *)
(*                                                                           *)
(*  - the start of the proof of the statement (the environment, the ghosts   *)
(*    of the position fields, the facts of the invariant and of the tables:  *)
(*    S2N_IMW_START_TAC, IDX_TAC, PHASE1_TAC) and of a label lemma           *)
(*    (S2N_IMW_LAB_START_TAC);                                               *)
(*  - the frame facts: the accumulated frame of the simulation is turned     *)
(*    into the agreement of two states outside a list of regions (the        *)
(*    blindness lemmas of the spec file give the invariant at the later      *)
(*    state: S2N_IMW_UNBLIND_TAC) and into the preservation of the heap      *)
(*    (S2N_IMW_HR_TAC);                                                      *)
(*  - the calls of the lifts, whose frames end in MAYCHANGE (MAP .. regions) *)
(*    (S2N_IMW_G_SUB_TAC, copied from the call tactics of                    *)
(*    s2n_establish_session_gen_proof.ml, and S2N_IMW_T_SUB_TAC, which       *)
(*    applies a label lemma at the current state), with the facts that keep  *)
(*    the saved registers on the stack across a call (S2N_IMW_SLOT_FACTS_TAC *)
(*    and S2N_IMW_SLOTS_TAC).                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ---- dev/d3_apart.ml ---- *)
let S2N_IMW_LIVE_REGION = prove
 (`!regions align heap_repr live alloc free (h:H) (s:armstate)
    (p:int64) (n:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> EX (contained (p,n)) regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`] o check (fun th ->
     can (find_term (fun t -> is_const t && fst(dest_const t) = "PAIRWISE"))
         (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(p:int64,n:num)`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The four bytes of the header of a message at the start of the bytes l in  *)
(* memory, in the form of the statement of s2n_handshake_parse_header.       *)
(* ------------------------------------------------------------------------- *)


let S2N_IMW_NONNULL_OFF = prove
 (`!x:int64 k. val x + k < 2 EXP 64 /\ 0 < k
              ==> ~(word_add x (word k) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(x:int64) + k) MOD 2 EXP 64 = val x + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;


let S2N_IMW_NONNULL_SP = prove
 (`!sp:int64 a b. b <= a /\ a - b < val sp
                  ==> ~(word_add (word_sub sp (word a)) (word b) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `word_add (word_sub sp (word a)) (word b):int64 =
                word_sub sp (word(a - b))` SUBST1_TAC THENL
   [SUBGOAL_THEN `word a:int64 = word_add (word b) (word(a - b))`
      SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC WORD_RULE];
    REWRITE_TAC[WORD_SUB_EQ_0] THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(a - b) MOD 2 EXP 64 = a - b` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC;
      ASM_ARITH_TAC]]);;


let S2N_IMW_NEQ_SYM = prove
 (`!a b:int64. ~(a = b) ==> ~(b = a)`, MESON_TAC[]);;


let S2N_IMW_NEQ_PAIR = prove
 (`!p1 p2:int64 n1 n2:num. ~(p1 = p2) ==> ~((p1,n1) = (p2,n2))`,
  REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;


let S2N_IMW_APART_TAC =
  W(fun (asl,w) ->
    let thms = map snd asl in
    let asm p = find (fun th -> p (concl th)) thms in
    let am = asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr0 = asm (fun c ->
      match strip_comb c with
        v,[_;Var("s0",_)] -> v = hr | _ -> false) in
    let h,s0 = match snd(strip_comb(concl hr0)) with
        [h;s0] -> h,s0 | _ -> failwith "heap_repr" in
    let livet = mk_comb(live,h) in
    let blocks = filter (fun th ->
      match concl th with
        Comb(Comb(Const("MEM",_),Comb(Comb(Const(",",_),_),_)),l) -> l = livet
      | _ -> false) thms in
    let exths = map (fun mth ->
      let p,n = dest_pair(rand(rator(concl mth))) in
      MP (ISPECL [regions;align;hr;live;alloc;free;h;s0;p;n]
                 S2N_IMW_LIVE_REGION) (CONJ am (CONJ hr0 mth))) blocks in
    let aths = filter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l) ->
          l = regions
      | _ -> false) thms in
    let wrapth = asm (fun c ->
      match c with
        Comb(Comb(Const("ALL",_),_),l) ->
          l = regions && can (find_term (fun t -> t = `2 EXP 64`)) c &&
          not (can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "nonoverlapping")) c)
      | _ -> false) in
    let facts = flat(map (fun eth ->
      map (fun ath ->
        REWRITE_RULE[NONOVERLAPPING_CLAUSES]
          (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth ath))) aths)
        exths) in
    let nowraps = map (fun eth ->
      let x,k = dest_pair(rand(rand(rator(concl eth)))) in
      MP (ISPECL [regions;x;k] S2N_HSL_EX_NOWRAP) (CONJ eth wrapth)) exths in
    let pwth =
      CONJUNCT1(CONJUNCT2(MP (SPECL [h;s0]
        (CONJUNCT1(REWRITE_RULE[allocator_model] am))) hr0)) in
    let pairs = flat(map (fun m1 -> map (fun m2 -> (m1,m2)) blocks) blocks) in
    let pfacts = mapfilter (fun (m1,m2) ->
      let b1 = rand(rator(concl m1)) and b2 = rand(rator(concl m2)) in
      let p1 = fst(dest_pair b1) and p2 = fst(dest_pair b2) in
      if p1 = p2 then fail() else
      let neq = tryfind (fun th ->
        let c = concl th in
        if c = mk_neg(mk_eq(p1,p2)) then th
        else if c = mk_neg(mk_eq(p2,p1)) then
          MP (SPECL [p2;p1] S2N_IMW_NEQ_SYM) th
        else fail()) thms in
      let nepair = MP (SPECL [p1;p2;snd(dest_pair b1);snd(dest_pair b2)]
                         S2N_IMW_NEQ_PAIR) neq in
      REWRITE_RULE[NONOVERLAPPING_CLAUSES]
        (MATCH_MP S2N_HSL_PAIRWISE_NONOV
          (CONJ pwth (CONJ m1 (CONJ m2 nepair))))) pairs in
    MAP_EVERY ASSUME_TAC exths THEN
    MAP_EVERY ASSUME_TAC facts THEN
    MAP_EVERY ASSUME_TAC nowraps THEN
    MAP_EVERY ASSUME_TAC pfacts);;

(* ---- dev/d2k.ml ---- *)
let S2N_IMW_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_negotiate_impl";
  "plt_tls_get_addr"; "plt_errno_location"];;
let ex = S2N_IMW_EXEC;;
(* ------------------------------------------------------------------------- *)
(* Table lookups of the loop body: the entry of the table of handshakes at   *)
(* the address that the code computes from the sign extension of the message *)
(* number and the handshake type shifted by 7 (X22 = the table).             *)
(* ------------------------------------------------------------------------- *)

let S2N_IMW_SX = prove
 (`!x:int32. val x < 2 EXP 31 ==> word_sx x:int64 = word(val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  MP_TAC(ISPEC `x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let S2N_IMW_ADDR = prove
 (`!b:int64 mn:int32 t:int32.
     val mn < 32
     ==> word_add (word_add b (word_shl (word_sx mn) 2))
                  (word_shl (word_zx t) 7) =
         word_add b (word(128 * val t + 4 * val mn))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(mn:int32) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_IMW_SX]] THEN
  REWRITE_TAC[word_zx; WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_IMW_ENTRY = prove
 (`!pc mn ht (s:armstate).
     read (memory :> bytes(word(pc + 1074704),32768)) s =
     num_of_wordlist tls13_handshakes_gcc13_O2 /\
     val ht < 256 /\ val mn < 32
     ==> read (memory :> bytes32
           (word_add (word_add (word(pc + 1074704))
                       (word_shl (word_sx (mn:int32)) 2))
                     (word_shl (word_zx (ht:int32)) 7))) s =
         word(EL (val mn) (tls13_handshake_row_gcc13_O2 (val ht)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_IMW_ADDR] THEN
  MATCH_MP_TAC TLS13_HANDSHAKES_READ_GCC13_O2 THEN ASM_REWRITE_TAC[]);;


let S2N_IMW_ENV_TAC =
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_srv_env_hyp" (concl th) then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `P:tls_prims`
    then SUBST_ALL_TAC th else NO_TAC);;


let S2N_IMW_GHOSTS =
 [`mn32:int32`, `read (memory :> bytes32 (word_add conn (word 2032)))`;
  `ht32:int32`, `read (memory :> bytes32 (word_add conn (word 2028)))`;
  `sm32:int32`, `read (memory :> bytes32 (word_add conn (word 2060)))`;
  `eom32:int32`, `read (memory :> bytes32 (word_add conn (word 2036)))`;
  `mode32:int32`, `read (memory :> bytes32 (word_add conn (word 92)))`;
  `pause8:byte`, `read (memory :> bytes8 (word_add conn (word 2056)))`;
  `iodata:int64`, `read (memory :> bytes64 (word_add conn (word 1872)))`;
  `iosz:int32`, `read (memory :> bytes32 (word_add conn (word 1880)))`;
  `iorc:int32`, `read (memory :> bytes32 (word_add conn (word 1896)))`;
  `iowc:int32`, `read (memory :> bytes32 (word_add conn (word 1900)))`;
  `iohwm:int32`, `read (memory :> bytes32 (word_add conn (word 1904)))`;
  `iofl:byte`, `read (memory :> bytes8 (word_add conn (word 1908)))`;
  `odata:int64`, `read (memory :> bytes64 (word_add conn (word 1752)))`;
  `osz:int32`, `read (memory :> bytes32 (word_add conn (word 1760)))`;
  `orc:int32`, `read (memory :> bytes32 (word_add conn (word 1776)))`;
  `owc:int32`, `read (memory :> bytes32 (word_add conn (word 1780)))`;
  `ohwm:int32`, `read (memory :> bytes32 (word_add conn (word 1784)))`;
  `ofl:byte`, `read (memory :> bytes8 (word_add conn (word 1788)))`];;


let S2N_IMW_NORM_TAC =
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;



(* projections of the invariant *)

let S2N_IMW_INV_PARTS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
         s2n_srv_env pc imp hs12 sm12 s /\
         s2n_srv_fields_in conn (tls_g_tr g) s /\
         s2n_cfg_ok pc conn s /\
         s2n_srv_heap conn live h s /\
         s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s /\
         s2n_srv_fl_pos conn (tls_g_tr g) (tls_g_fl g) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_mem] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_FIELDS_FACTS = prove
 (`!conn tr s.
     s2n_srv_fields_in conn tr s
     ==> read (memory :> bytes32 (word_add conn (word 92))) s = word 0 /\
         val(read (memory :> bytes32 (word_add conn (word 2028))) s) < 256 /\
         val(read (memory :> bytes32 (word_add conn (word 2032))) s) < 30 /\
         s2n_rel_progress
           (val(read (memory :> bytes32 (word_add conn (word 2060))) s))
           (val(read (memory :> bytes32 (word_add conn (word 2028))) s))
           (val(read (memory :> bytes32 (word_add conn (word 2032))) s)) tr /\
         (val(read (memory :> bytes32 (word_add conn (word 2060))) s) = 2
          ==> ~(tls13_handshake_gcc13_O2
                  (val(read (memory :> bytes32 (word_add conn (word 2028)))
                         s)) = []) /\
              val(read (memory :> bytes32 (word_add conn (word 2032))) s) <
              LENGTH(tls13_handshake_gcc13_O2
                      (val(read (memory :> bytes32 (word_add conn
                             (word 2028))) s)))) /\
         (val(read (memory :> bytes32 (word_add conn (word 2060))) s) = 2
          ==> val(read (memory :> bytes32 (word_add conn (word 2028))) s)
                = 35 \/
              val(read (memory :> bytes32 (word_add conn (word 2028))) s)
                = 51)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_IMW_FLPOS_FACTS = prove
 (`!conn tr fl s.
     s2n_srv_fl_pos conn tr fl s
     ==> ~(fl = [])
         ==> s2n_rel_progress
               (val(read (memory :> bytes32 (word_add conn (word 2060))) s))
               (val(read (memory :> bytes32 (word_add conn (word 2028))) s))
               (val(read (memory :> bytes32 (word_add conn (word 2032))) s) +
                 1)
               (APPEND tr fl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_fl_pos; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun h -> ACCEPT_TAC(CONJUNCT1(MP th h)))));;

(* D1b-xv: the second clause of s2n_srv_fl_pos, the HelloRetryRequest        *)
(* without cookie of the message in flight                                   *)
let S2N_IMW_FLPOS_NC = prove
 (`!conn tr fl s.
     s2n_srv_fl_pos conn tr fl s
     ==> ~(fl = []) ==> s2n_srv_fl_nc tr fl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_fl_pos; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun h -> ACCEPT_TAC(CONJUNCT2(MP th h)))));;

let S2N_IMW_CFG_FACTS = prove
 (`!pc conn s.
     s2n_cfg_ok pc conn s
     ==> read (memory :> bytes32 (word_add conn (word 2036))) s = word 20 /\
         ~bit 1 (read (memory :> bytes8 (word_add conn (word 2056))) s) /\
         read (memory :> bytes8 (word_add conn (word 1858))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_ENV_FACTS = prove
 (`!pc imp hs12 sm12 s.
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes(word(pc + 1074704),32768)) s =
         num_of_wordlist tls13_handshakes_gcc13_O2 /\
         read (memory :> bytes(word(pc + 1140240),504)) s =
         num_of_wordlist (tls13_state_machine_gcc13_O2 pc)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_GHOSTS_TAC =
  GHOST_INTRO_TAC `x7:int64` `read X7` THEN
  MAP_EVERY (fun (v,t) -> GHOST_INTRO_TAC v t) S2N_IMW_GHOSTS;;

let S2N_IMW_ghost_eqs asl =
  map snd (filter (fun (_,th) ->
    let c = concl th in
    is_eq c &&
    (match lhand c with
       Comb(Comb(Const("read",_),
                 Comb(Comb(Const(":>",_),Const("memory",_)),_)),
            Var("s0",_)) -> is_var (rand c)
     | _ -> false)) asl);;


let S2N_IMW_ENTRY_PC = prove
 (`!pc mn ht (s:armstate).
     read (memory :> bytes(word(pc + 1074704),32768)) s =
     num_of_wordlist tls13_handshakes_gcc13_O2 /\
     ht < 256 /\ mn < 32
     ==> read (memory :> bytes32 (word(pc + 1074704 + 4 * mn + 128 * ht))) s =
         word(EL mn (tls13_handshake_row_gcc13_O2 ht))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word(pc + 1074704 + 4 * mn + 128 * ht):int64 =
                word_add (word(pc + 1074704)) (word(128 * ht + 4 * mn))`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TLS13_HANDSHAKES_READ_GCC13_O2 THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_SMBYTE_PC = prove
 (`!pc i (s:armstate).
     read (memory :> bytes(word(pc + 1140240),504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\ i < 21
     ==> read (memory :> bytes8 (word(pc + 1140240 + 2 + 24 * i))) s =
         word(tls13_sm_writer_gcc13_O2 i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word(pc + 1140240 + 2 + 24 * i):int64 =
                word_add (word(pc + 1140240)) (word(24 * i + 2))`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `s:armstate`;
                 `word(pc + 1140240):int64`; `pc:num`; `i:num`]
         TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_IMW_ROW_BOUND = prove
 (`!t k. k < 32 ==> EL k (tls13_handshake_row_gcc13_O2 t) < 21`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
  REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let S2N_IMW_RW_GHOSTS_TAC =
  ASSUM_LIST(fun ths ->
    let eqs = filter (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      (match lhand(concl th) with
         Comb(Comb(Const("read",_),_),_) -> true | _ -> false)) ths in
    RULE_ASSUM_TAC(fun th -> if mem th eqs then th else REWRITE_RULE eqs th));;

let S2N_IMW_SW_FACTS = prove
 (`!pc conn (s:armstate) mn32 ht32 sm32.
     s2n_drv_self_writes pc conn s /\
     read (memory :> bytes(word(pc + 1074704),32768)) s =
     num_of_wordlist tls13_handshakes_gcc13_O2 /\
     read (memory :> bytes(word(pc + 1140240),504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
     read (memory :> bytes32 (word_add conn (word 2032))) s = mn32 /\
     read (memory :> bytes32 (word_add conn (word 2028))) s = ht32 /\
     read (memory :> bytes32 (word_add conn (word 2060))) s = sm32 /\
     val mn32 < 30 /\ val ht32 < 256
     ==> sm32 = word 2 /\
         tls13_sm_writer_gcc13_O2
           (EL (val mn32) (tls13_handshake_row_gcc13_O2 (val ht32))) = 83`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_self_writes; s2n_drv_entry_byte] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  S2N_IMW_RW_GHOSTS_TAC THEN
  MP_TAC(SPECL [`pc:num`; `val(mn32:int32)`; `val(ht32:int32)`; `s:armstate`]
                S2N_IMW_ENTRY_PC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `word 83:byte`
    then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`pc:num`;
                `EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
                  (val(ht32:int32)))`;
                `s:armstate`] S2N_IMW_SMBYTE_PC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i = EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
    (val(ht32:int32)))` THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word i:int32) = i` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `i:num` TLS13_SM_BOUNDS_GCC13_O2) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `tls13_sm_writer_gcc13_O2 i MOD 256 = tls13_sm_writer_gcc13_O2
    i`
   SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SIMP_TAC[]);;

let S2N_IMW_POS_TAC =
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `s0:armstate`; `mn32:int32`;
                `ht32:int32`; `sm32:int32`] S2N_IMW_SW_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `mn32:int32`; `ht32:int32`; `s0:armstate`]
         S2N_IMW_ENTRY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `word_zx(x7:int64):int32 = sm32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read W7 s0 = sm32` then MP_TAC th
                          else NO_TAC) THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
      THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_IMW_RW_GHOSTS_TAC;;


let S2N_IMW_W32_EQ = prove
 (`!i k. i < 4294967296 /\ k < 4294967296
         ==> ((word i:int32 = word k) <=> i = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_IMW_WRITER_20 = prove
 (`tls13_sm_writer_gcc13_O2 20 = 66`,
  CONV_TAC TLS13_TABLES_CONV_GCC13_O2 THEN REFL_TAC);;


let S2N_IMW_NOT_EOM = prove
 (`!i. tls13_sm_writer_gcc13_O2 i = 83 ==> ~(i = 20)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[S2N_IMW_WRITER_20] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_IMW_ENV_GOT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes64(word(pc + got_errno_location))) s =
         imp "__errno_location" /\
         read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
              s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xffd30; 0xff9f8]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

let S2N_IMW_HEAP_TAC =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_srv_heap" (concl th) then
      MP_TAC(REWRITE_RULE[s2n_srv_heap; LET_DEF; LET_END_DEF] th)
    else NO_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th)) THEN
  S2N_IMW_APART_TAC;;

(* the start: environment, ghosts, facts of the invariant, position *)
let S2N_IMW_CONTRACTS_TAC =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_connection_recv_stuffer_errno_location_contract"
         (concl th)
    then LABEL_TAC "errno"
      (REWRITE_RULE[s2n_connection_recv_stuffer_errno_location_contract] th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "tls_get_addr_contract" (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

let S2N_IMW_FACTS_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) -> has_const_named "s2n_drv_inv" (concl th))
      asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    let absth = el 0 parts and headth = el 1 parts and inpth = el 2 parts
    and outth = el 3 parts and envth = el 4 parts and fieldsth = el 5 parts
    and cfgth = el 6 parts and heapth = el 7 parts and iost = el 8 parts
    and flposth = el 9 parts in
    let geq = S2N_IMW_ghost_eqs asl in
    let facts = CONJUNCTS(MATCH_MP S2N_IMW_FIELDS_FACTS fieldsth) @
                CONJUNCTS(MATCH_MP S2N_IMW_CFG_FACTS cfgth) @
                CONJUNCTS(MATCH_MP S2N_IMW_ENV_FACTS envth) @
                CONJUNCTS(MATCH_MP S2N_IMW_ENV_GOT envth) @
                [MATCH_MP S2N_IMW_FLPOS_FACTS flposth] in
    let facts = map (REWRITE_RULE geq) facts in
    MAP_EVERY ASSUME_TAC ([absth; headth; inpth; outth; heapth; iost] @
      facts));;


let S2N_IMW_MEAS_TAC =
  SUBGOAL_THEN `32 * LENGTH(tls_g_inp g) + (32 - val(mn32:int32)) = n`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_drv_measure conn g s0 = n` then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[s2n_drv_measure] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_IMW_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN S2N_IMW_GHOSTS_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN
  S2N_IMW_FACTS_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_CONTRACTS_TAC THEN S2N_IMW_POS_TAC THEN S2N_IMW_HEAP_TAC THEN
  S2N_IMW_MEAS_TAC;;

let S2N_IMW_IDX_TAC =
  ABBREV_TAC `i = EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
    (val(ht32:int32)))` THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(i = 20)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_NOT_EOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(word i:int32 = word 20)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`i:num`; `20`] S2N_IMW_W32_EQ) THEN
    ANTS_TAC THENL [CONJ_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* steps 1 to 11, then the call of __errno_location and the stores        *)
let S2N_IMW_PHASE1_TAC =
  ARM_STEPS_TAC ex (1--3) THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (4--11) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  ARM_STEPS_TAC ex [12] THEN S2N_PLT_TAC ex 12 THEN
  S2N_CALL_TAC "errno" ex [`read X30 s`] 17;;

(* ---- dev/d4_frame.ml ---- *)
let S2N_IMW_REGS_KEEP_BYTES = prove
 (`!(a:int64) k (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
        SP])
      s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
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
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!s s'. (R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,num)component) s' = read c s)
    ==> (R s s' ==> read c s' = read c s)`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let S2N_IMW_FRAME_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
        SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                  MAYCHANGE [X18] ,,
                  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27;
                             X28; X29; X30; SP]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_HSL_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_IMW_REGS_KEEP_BYTES];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The frame of the paths with the memory regions W (a list of regions as a  *)
(* term), derived from the frame that the simulation accumulated, and the    *)
(* bytes outside W that it keeps: for the preservation of the heap.          *)
(* ------------------------------------------------------------------------- *)

let S2N_IMW_FRAME_TM =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; SP] ,,
  MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`;;

let s2n_imw_frame_of w = vsubst [w,`W:(int64#num)list`] S2N_IMW_FRAME_TM;;

let S2N_IMW_FRAME_KEEP = prove
 (`(!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,8)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
         SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s) /\
   (!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,4)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
         SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s) /\
   (!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,1)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
         SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_IMW_FRAME_BYTES) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES64; S2N_HSL_READ_BYTES32;
              S2N_HSL_READ_BYTES8] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the frame fact for the list of regions w (a term): the frame with the     *)
(* regions as a list of components and an empty MAP part is the form that    *)
(* the subsumption tactics know; it is equal to the frame S2N_IMW_FRAME_TM   *)

let s2n_imw_frames w =
  let f = `\r:int64#num. memory :> bytes r` in
  let comps = rhs(concl(REWRITE_CONV[MAP] (mk_comb(mk_comb(
    `MAP:(int64#num->(armstate,num)component)->(int64#num)list->
         ((armstate,num)component)list`,f),w)))) in
  let fr1 = s2n_imw_frame_of w in
  let leaves tm =
    let rec go tm = match tm with
        Comb(Comb(Const(",,",_),a),b) -> a::go b
      | _ -> [tm] in go tm in
  let ls = leaves fr1 in
  let regs = butlast ls in
  let mc = `MAYCHANGE:((armstate,num)component)list->armstate->armstate->bool`
    in
  let memp = mk_comb(mc,comps) in
  let emp = mk_comb(mc,mk_comb(mk_comb(
    `MAP:(int64#num->(armstate,num)component)->(int64#num)list->
         ((armstate,num)component)list`,f),`[]:(int64#num)list`)) in
  let seq = `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
                  armstate->armstate->bool` in
  let fr2 = itlist (fun a b -> mk_comb(mk_comb(seq,a),b)) regs
              (mk_comb(mk_comb(seq,memp),emp)) in
  let eqth = prove(mk_eq(fr2,fr1),
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]) in
  fr1,fr2,eqth;;

let s2n_imw_cur_state asl =
  let tr = snd(find (fun (_,th) -> maychange_term (concl th)) asl) in
  rand(rator(concl tr)),rand(concl tr);;

let S2N_IMW_FRAME_FACT_TAC w =
  let fr1,fr2,eqth = s2n_imw_frames w in
  W(fun (asl,g) ->
    let s' = rand(lhand(fst(dest_conj(fst(dest_disj g))))) in
    let tr = snd(find (fun (_,th) ->
      (maychange_term (concl th) && rand (concl th) = s')) asl) in
    let s = rand(rator(concl tr)) in
    SUBGOAL_THEN (mk_comb(mk_comb(fr1,s),s')) ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [GSYM eqth] THEN
      ALLOC_MONOTONE_MAYCHANGE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE fr2);
      ALL_TAC]);;

(* ---- gen2/shift_a.ml ---- *)
let S2N_IMW_NONOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y ==> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_IMW_ALL_NONOV_SUB = prove
 (`!(l:(int64#num)list) (w1:int64#num) (w2:int64#num).
     contained w1 w2 /\ ALL (nonoverlapping w2) l
     ==> ALL (nonoverlapping w1) l`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `w2:int64#num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IMW_STACK_SHIFT = prove
 (`!(sp:int64) sk w w' d.
     w' + d <= w /\ sk + w < 2 EXP 64
     ==> contained (word_sub (word_sub sp (word d)) (word(sk + w')),sk + w')
                   (word_sub sp (word(sk + w)),sk + w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub (word_sub sp (word d)) (word a)) (word_sub sp (word b))
     =
    word_sub (word b) (word (d + a))`] THEN
  SUBGOAL_THEN `d + (sk + w') <= sk + w` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word(sk + w)) (word(d + (sk + w'))):int64 =
                word((sk + w) - (d + (sk + w')))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[WORD_SUB]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `((sk + w) - (d + (sk + w'))) MOD 2 EXP 64 =
                (sk + w) - (d + (sk + w'))` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ---- gen2/shift_b.ml ---- *)
let S2N_IMW_ENV_SHIFT = prove
 (`!(n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (n1:num) (d:num).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     n1 + d <= n /\ cbw <= n1 /\ d MOD 16 = 0
     ==> s2n_srv_env_hyp pc imp sk n1 cbw (word_sub stackpointer (word d)) tlsb
       ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_srv_env_stack;
              s2n_srv_apart_stack] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d <= val(stackpointer:int64)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub stackpointer (word d):int64) =
                val stackpointer - d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `d MOD 2 EXP 64 = d` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_sub stackpointer (word d):int64)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_SUB THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[aligned; DIMINDEX_64; VAL_WORD] THEN
    SUBGOAL_THEN `d MOD 2 EXP 64 = d` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
      REWRITE_TAC[DIVIDES_LMUL] THEN CONV_TAC NUM_DIVIDES_CONV;
      ASM_REWRITE_TAC[DIVIDES_MOD]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_IMW_ALL_NONOV_SUB THEN
    EXISTS_TAC `(word_sub stackpointer (word(sk + n)),sk + n):int64#num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_IMW_STACK_SHIFT THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC]);;

(* ---- gen2/pf_call.ml ---- *)
let S2N_IMW_G_SLOT_NORM = prove
 (`!(x:int64) a b. word_add (word_sub x (word(a + b))) (word b) =
                   word_sub x (word a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_IMW_G_SLOT_CONV tm =
  match tm with
    Comb(Comb(Const("word_add",_),
              Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),a))),
         Comb(Const("word",_),b))
      when is_numeral a && is_numeral b && dest_numeral a >=/ dest_numeral b &&
           type_of x = `:int64` ->
        let an = dest_numeral a and bn = dest_numeral b in
        let th = ISPECL [x; mk_numeral(an -/ bn); mk_numeral bn]
                        S2N_IMW_G_SLOT_NORM in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
  | _ -> failwith "S2N_IMW_G_SLOT_CONV";;

let S2N_IMW_G_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_IMW_G_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_IMW_G_CONTAINED_SUB THEN
             MP_TAC(ISPEC sp VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               (not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c) ||
                rand c = mk_comb(`val:int64->num`,sp))))) THEN
             ARITH_TAC
         | _ ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC)
    | _ -> failwith "S2N_IMW_G_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)


let S2N_IMW_G_CONTAINED_ADD = prove
 (`!(a:int64) x y n m.
     y <= x /\ (x - y) + n <= m
     ==> contained (word_add a (word x),n) (word_add a (word y),m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add a (word x)) (word_add a (word y)):int64 =
                word(x - y)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`x - y:num`; `x - y:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE)) THEN
  REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC);;

let S2N_IMW_G_CONTAINED_ADD_TAC =
  MATCH_MP_TAC S2N_IMW_G_CONTAINED_ADD THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      let c' = if is_neg c then dest_neg c else c in
      (is_binary "<=" c' || is_binary "<" c') &&
      type_of(lhand c') = `:num` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_IMW_G_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_IMW_G_CONTAINED_TAC ORELSE
     S2N_IMW_G_CONTAINED_ADD_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_IMW_G_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_IMW_G_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV S2N_IMW_G_SLOT_CONV)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_IMW_G_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_IMW_G_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

let S2N_IMW_G_ALLOC_FINAL_STATE_TAC sv =
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_IMW_G_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_IMW_G_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_IMW_G_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_IMW_G_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_IMW_G_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_IMW_G_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_IMW_G_FINAL_TAC sv =
  S2N_IMW_G_IDEMPOT_TAC THEN S2N_IMW_G_ALLOC_FINAL_STATE_TAC sv;;


let S2N_IMW_G_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

let S2N_IMW_G_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_IMW_G_WIN_EQ = prove
 (`!(sp:int64) a y b.
     word_sub (word_sub sp (word a)) (word(y + b)) = word_sub sp (word(y + (a +
       b)))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_IMW_G_WIN_CONV tm =
  match tm with
    Comb(Comb(Const("word_sub",_),
              Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),a))),
         Comb(Const("word",_),Comb(Comb(Const("+",_),y),b)))
      when is_numeral a && is_numeral b && type_of x = `:int64` ->
        let th = ISPECL [x; a; y; b] S2N_IMW_G_WIN_EQ in
        CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
  | _ -> failwith "S2N_IMW_G_WIN_CONV";;

let S2N_IMW_G_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_IMW_G_IDEMPOT_TAC THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(DEPTH_CONV S2N_IMW_G_WIN_CONV)
          (CONV_RULE(ONCE_DEPTH_CONV S2N_IMW_G_STACK_NORM_CONV) th1)))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_IMW_G_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_IMW_G_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory: reads of parts of a region whose bytes    *)
(* are known (copies of the lemmas of s2n_extension_list_process_proof.ml).  *)
(* ------------------------------------------------------------------------- *)

(* the monotone frame tactic of utils/alloc_call.ml with the subsumption     *)
(* tactics of the calls (windows word_sub sp k of callees in the stack)      *)
let S2N_IMW_G_MONOTONE_TAC idem_th =
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_IMW_G_ALLOC_SUBSUMED_TAC idem_th]);;

(* ---- gen2/hr_tac.ml ---- *)
(* the frame fact between the start state of the accumulated frame and the  *)
(* state s' for the memory regions w (a term: a list of regions)             *)
let S2N_IMW_FRAME_FACT_AT w s' =
  let fr1,fr2,eqth = s2n_imw_frames w in
  W(fun (asl,g) ->
    let tr = snd(find (fun (_,th) ->
      maychange_term (concl th) && rand (concl th) = s') asl) in
    let s = rand(rator(concl tr)) in
    SUBGOAL_THEN (mk_comb(mk_comb(fr1,s),s')) ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [GSYM eqth] THEN
      (ALLOC_MONOTONE_MAYCHANGE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE fr2) ORELSE
       S2N_IMW_G_MONOTONE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE fr2));
      ALL_TAC]);;

(* the goal heap_repr h s' from heap_repr h s at the start of the frame when *)
(* only the regions w are written                                            *)
let S2N_IMW_DROP_FRAME w s' =
  let fr1 = s2n_imw_frame_of w in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(f,_),s2) -> f = fr1 && s2 = s'
    | _ -> false)));;

let S2N_IMW_HR_TAC w =
  W(fun (asl,g) ->
    let s' = rand g and hh = rand(rator g) in
    let am = snd(find (fun (_,th) ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "allocator_model"
      with Failure _ -> false) asl) in
    let args = snd(strip_comb(concl am)) in
    let tr = snd(find (fun (_,th) ->
      maychange_term (concl th) && rand (concl th) = s') asl) in
    let s = rand(rator(concl tr)) in
    S2N_IMW_FRAME_FACT_AT w s' THEN
    MP_TAC(SPECL (args @ [hh; s; s'; w]) S2N_HSL_HEAP_KEEP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
        MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 S2N_IMW_FRAME_KEEP)) THEN
        EXISTS_TAC w THEN ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]);;

(* ---- gen2/pf_helpers.ml ---- *)
(* the prims of the environment as P is replaced in the goals *)
let imwP = `s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`;;

(* instantiate the variables of th by the variables of the same name, except *)
(* the overrides (name, term)                                                *)
let s2n_imw_spec th (ovs:(string*term)list) =
  let vs,_ = strip_forall (concl th) in
  SPECL (map (fun v -> try assoc (fst(dest_var v)) ovs with Failure _ -> v)
             vs) th;;

(* the instantiation list of a lift for S2N_SUBROUTINE_SIM_TAC *)
let s2n_imw_ilist th (ovs:(string*term)list) =
  let vs,_ = strip_forall (concl th) in
  map (fun v -> try assoc (fst(dest_var v)) ovs with Failure _ -> v) vs;;

(* the environment hypothesis for the window n1 of a callee called d bytes   *)
(* below the stack pointer                                                   *)
let S2N_IMW_ENV_AT n1 d =
  FIRST_ASSUM(fun envth ->
    match concl envth with
      Comb(_,_) when (let h,_ = strip_comb(concl envth) in
                      is_const h && fst(dest_const h) = "s2n_srv_env_hyp") ->
        let th0 = SPEC_ALL S2N_IMW_ENV_SHIFT in
        let ante,_ = dest_imp(concl th0) in
        let pat = hd(conjuncts ante) in
        let inst = term_match [] pat (concl envth) in
        let th1 = INSTANTIATE_ALL inst th0 in
        let th2 = INST [mk_small_numeral n1,`n1:num`;
                        mk_small_numeral d,`d:num`] th1 in
        MP_TAC th2 THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          FIRST [FIRST_ASSUM ACCEPT_TAC;
                 (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC);
                 ASM_ARITH_TAC];
          DISCH_THEN ASSUME_TAC]
    | _ -> NO_TAC);;

(* the bytes outside w are those of s0 at s', from the frame fact            *)
let S2N_IMW_AGREE_TAC w =
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 S2N_IMW_FRAME_KEEP)) THEN
  EXISTS_TAC w THEN ASM_REWRITE_TAC[];;

(* from the blindness fact (labelled lbl) at s0 to the predicate at s'       *)
let S2N_IMW_UNBLIND_TAC lbl w s' =
  S2N_IMW_FRAME_FACT_AT w s' THEN
  USE_THEN lbl (fun bl ->
    MP_TAC(SPEC s' (REWRITE_RULE[s2n_hsl_blind] bl)) THEN
    ANTS_TAC THENL [S2N_IMW_AGREE_TAC w; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) th))) THEN
  S2N_IMW_DROP_FRAME w s';;

let S2N_IMW_WENV =
  `[(word_sub stackpointer (word(sk + 130960)):int64),sk + 130960;
    (tlsb:int64),libs2n_tls_size; (blocked:int64),4; (eloc:int64),4]`;;

let S2N_IMW_BLIND_INV_TAC =
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_INV
           ["n",`130960`; "P",imwP; "s",`s0:armstate`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "blind_inv")];;

(* ---- gen2/slots4.ml ---- *)
let S2N_IMW_SLOT_IN_FRAME = prove
 (`!(sp:int64) k.
     8 <= k /\ k <= 128
     ==> contained (word_sub sp (word k),8) (word_sub sp (word 128),128)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_IMW_G_CONTAINED_SUB THEN
  ASM_ARITH_TAC);;

let S2N_IMW_SLOT_WIN = prove
 (`!(sp:int64) sk k.
     8 <= k /\ k <= 128 /\ sk + 130960 <= val sp
     ==> nonoverlapping (word_sub sp (word k),8)
                        (word_sub sp (word(sk + 130960)),sk + 130832)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub (sp:int64) (word 128),128)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMW_SLOT_IN_FRAME THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`word_sub (sp:int64) (word 128)`; `sk + 130832`; `128`]
                 ALLOC_STACK_DISJOINT) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[S2N_IMW_G_WIN_EQ; ARITH_RULE `128 + 130832 = 130960`;
                ARITH_RULE `(sk + 130832) + 128 = sk + 130960`] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(MATCH_MP S2N_IMW_NONOV_SYM th))]);;

(* ---- gen2/slots2.ml ---- *)
let S2N_IMW_PWIN =
  `(word_sub stackpointer (word(sk + 130960)):int64),sk + 130960`;;

(* arithmetic from the named facts only *)
let S2N_IMW_ARITH_FROM (tms:term list) =
  MAP_EVERY (fun tm -> FIRST_ASSUM(fun th ->
    if concl th = tm then MP_TAC th else NO_TAC)) tms THEN ARITH_TAC;;

let S2N_IMW_SLOT_IN_PWIN_TAC =
  MATCH_MP_TAC S2N_IMW_G_CONTAINED_SUB THEN
  REPEAT CONJ_TAC THEN
  MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  S2N_IMW_ARITH_FROM [`sk + 130960 <= val(stackpointer:int64)`];;

(* a region of the allocator is apart from the slot, through the window of   *)
(* the pass                                                                  *)
let S2N_IMW_SLOT_REGIONS_TAC =
  MATCH_MP_TAC S2N_IMW_ALL_NONOV_SUB THEN EXISTS_TAC S2N_IMW_PWIN THEN
  CONJ_TAC THENL [S2N_IMW_SLOT_IN_PWIN_TAC; FIRST_ASSUM ACCEPT_TAC];;

let S2N_IMW_SLOT_APART_TAC =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST
   [(MATCH_MP_TAC S2N_IMW_SLOT_WIN THEN
     REPEAT CONJ_TAC THEN
     (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC ORELSE
      S2N_IMW_ARITH_FROM [`sk + 130960 <= val(stackpointer:int64)`]));
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC S2N_IMW_PWIN THEN CONJ_TAC THENL
     [S2N_IMW_SLOT_IN_PWIN_TAC;
      MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN FIRST_ASSUM ACCEPT_TAC]];;

(* ---- gen2/slots3.ml ---- *)
let S2N_IMW_SLOT_KS = [48;56;64;72;80;88;96;104;112;120;128];;

let s2n_imw_slot k =
  vsubst [mk_small_numeral k,`k:num`]
   `(word_sub stackpointer (word k):int64),8`;;

(* the facts that let the simulation carry the facts about the saved slots  *)
(* across a call whose frame is the literal regions lits and the regions    *)
let S2N_IMW_SLOT_FACTS_TAC (lits:term) =
  let ls = dest_list lits in
  MAP_EVERY (fun k ->
    let sl = s2n_imw_slot k in
    MAP_EVERY (fun l ->
      SUBGOAL_THEN
        (mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,sl),l))
        ASSUME_TAC THENL
       [S2N_IMW_SLOT_APART_TAC; ALL_TAC]) ls THEN
    SUBGOAL_THEN
      (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,sl)),
        `regions:(int64#num)list`))
      ASSUME_TAC THENL [S2N_IMW_SLOT_REGIONS_TAC; ALL_TAC])
    S2N_IMW_SLOT_KS;;

let S2N_IMW_SLOT_FACTS_DROP =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),Comb(Comb(Const(",",_),
        Comb(Comb(Const("word_sub",_),Var("stackpointer",_)),
             Comb(Const("word",_),k))),Comb(Const("word",_),n8))),_)
        -> is_numeral k && is_numeral n8
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
        Comb(Comb(Const(",",_),
          Comb(Comb(Const("word_sub",_),Var("stackpointer",_)),
             Comb(Const("word",_),k))),_))),Var("regions",_))
        -> is_numeral k
    | _ -> false)));;

(* ---- gen2/slots_tac.ml ---- *)
let S2N_IMW_SLOTS_TAC =
  W(fun (asl,w) ->
    let sp = `stackpointer:int64` in
    let ths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),Const("memory",_)),
                 Comb(Const("bytes64",_),
                      Comb(Comb(Const("word_sub",_),sp'),
                           Comb(Const("word",_),kn))))),_)),_)
        when sp' = sp && is_numeral kn ->
          let k = Num.int_of_num(dest_numeral kn) in
          if k = 128 || k < 48 then failwith "slot" else
          let eqt = mk_eq(`word_sub stackpointer (word ks):int64`,
            `word_add (word_sub stackpointer (word 128)) (word kd):int64`) in
          let eqt = vsubst [kn,`ks:num`; mk_small_numeral(128 - k),`kd:num`]
            eqt in
          let eqth = WORD_RULE eqt in
          REWRITE_RULE[eqth] th
      | _ -> failwith "slot") asl in
    MAP_EVERY ASSUME_TAC ths);;

let S2N_IMW_FRAME_TAC =
  W(fun (asl,w) ->
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator w)) in
    ALLOC_MONOTONE_MAYCHANGE_TAC idem ORELSE S2N_IMW_G_MONOTONE_TAC idem);;

(* ---- gen2/lab_tac.ml ---- *)
let S2N_IMW_LAB_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN REWRITE_TAC[s2n_imw_regs] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_SLOTS_TAC THEN S2N_IMW_CONTRACTS_TAC;;

let S2N_IMW_ENV_GOT_TAC =
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_srv_env" (concl th) &&
       not (has_const_named "s2n_srv_env_hyp" (concl th))
    then STRIP_ASSUME_TAC(MATCH_MP S2N_IMW_ENV_GOT th) else NO_TAC) THEN
  S2N_PCREL_MEMORY_TAC;;

(* ---- gen2/tsub.ml ---- *)
(* the application of a label lemma at the current state: the lemma goes to  *)
(* the end of the pass; T_CONT_TAC leaves the goal at the state after it     *)
(* (the postcondition of the lemma among the assumptions, the frame of the   *)
(* statement rebased), T_SUB_TAC closes it when that is the postcondition    *)
(* s2n_imw_post of the goal                                                  *)
let S2N_IMW_T_CONT_TAC (execth,subth) =
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_IMW_G_IDEMPOT_TAC THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC th1) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[s2n_imw_regs; WORD_VAL] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      RULE_ASSUM_TAC(fun th ->
        if has_const_named "s2n_imw_regs" (concl th)
        then REWRITE_RULE[s2n_imw_regs] th else th) THEN
      S2N_IMW_NORM_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "T_SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    S2N_IMW_G_ALLOC_REBASE_TAC sv sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER);;

let S2N_IMW_T_SUB_TAC (execth,subth) ilist0 n =
  let sv' = mk_var("s"^string_of_int n,`:armstate`) in
  S2N_IMW_T_CONT_TAC (execth,subth) ilist0 n THEN
  S2N_IMW_G_FINAL_TAC sv' THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_imw_post" (concl th)
    then (ACCEPT_TAC th ORELSE ACCEPT_TAC(REWRITE_RULE[s2n_imw_post] th))
    else NO_TAC);;

(* ---- gen2/lib_more.ml ---- *)
(* ------------------------------------------------------------------------- *)
(* Windows of callees in the stack: word_sub (word_sub sp a) b = word_sub sp *)
(* (a + b) in the accumulated frame (the containment tactics of the frames   *)
(* know the windows word_sub sp k), and a byte of the connection apart from  *)
(* a region that the connection (the live block of 4280 bytes) is apart      *)
(* from.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_IMW_SUBSUB = prove
 (`!(sp:int64) a b. word_sub (word_sub sp (word a)) (word b) =
                    word_sub sp (word(a + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_IMW_NEST_NORM_TAC =
  RULE_ASSUM_TAC(fun th ->
    if maychange_term (concl th)
    then CONV_RULE(DEPTH_CONV(REWR_CONV S2N_IMW_SUBSUB THENC
                              RAND_CONV(RAND_CONV NUM_ADD_CONV))) th
    else th);;

let S2N_IMW_CONN_BYTE_NONOV = prove
 (`!(conn:int64) off (b:int64) n.
     nonoverlapping (conn,4280) (b,n) /\ off < 4280
     ==> nonoverlapping (word_add conn (word off),1) (b,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `off:num`; `0`; `1`; `4280`]
            S2N_IMW_G_CONTAINED_ADD) THEN
    REWRITE_TAC[WORD_ADD_0] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN ASM_REWRITE_TAC[]]);;

(* a 32-bit error code of the type "blocked" (the type is the top 6 bits)   *)

let S2N_IMW_ERRT32 = prove
 (`!e:int32. word_ishr e 26 = (word 3:int32) <=> s2n_drv_blocked_type e`,
  GEN_TAC THEN REWRITE_TAC[s2n_drv_blocked_type] THEN
  SUBGOAL_THEN `val(e:int32) DIV 2 EXP 26 = val(word_ushr e 26:int32)`
    SUBST1_TAC THENL [REWRITE_TAC[VAL_WORD_USHR]; ALL_TAC] THEN
  SUBGOAL_THEN `word_ishr e 26 = (word 3:int32) <=>
                word_ushr e 26 = (word 3:int32)` SUBST1_TAC THENL
   [BITBLAST_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Facts about the first word of the connection and the tables of TLS 1.2   *)
(* ------------------------------------------------------------------------- *)

let S2N_IMW_FLAG20 = prove
 (`!(conn:int64) (s:armstate).
     ~bit 4 (read (memory :> bytes8 (word_add conn (word 2))) s)
     ==> ~bit 20 (read (memory :> bytes32 conn) s:int32)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
              el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  SPEC_TAC(`read (memory :> bytes8 (word_add conn (word 2))) s:byte`,
           `b2:byte`) THEN
  SPEC_TAC(`read (memory :> bytes8 (word_add (word_add conn (word 2))
                                             (word 1))) s:byte`,`b3:byte`) THEN
  SPEC_TAC(`read (memory :> bytes8 (word_add conn (word 1))) s:byte`,
           `b1:byte`) THEN
  SPEC_TAC(`read (memory :> bytes8 conn) s:byte`,`b0:byte`) THEN
  REPEAT GEN_TAC THEN BITBLAST_TAC);;

let S2N_IMW_CFG_DESER = prove
 (`!pc conn (s:armstate).
     s2n_cfg_ok pc conn s
     ==> ~bit 4 (read (memory :> bytes8 (word_add conn (word 2))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the flag bit of the connection from the invariant *)
let S2N_IMW_FLAG20_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) -> has_const_named "s2n_drv_inv" (concl th))
                       asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    let cfgth = el 6 parts in
    ASSUME_TAC(MATCH_MP S2N_IMW_FLAG20 (MATCH_MP S2N_IMW_CFG_DESER cfgth)));;

let S2N_IMW_ENV12_FACTS = prove
 (`!pc imp hs12 sm12 (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes(word(pc + data_handshakes),32768)) s = hs12 /\
         read (memory :> bytes(word(pc + data_state_machine),504)) s = sm12`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_ENV12_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) -> has_const_named "s2n_drv_inv" (concl th))
                       asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    let envth = el 4 parts in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP S2N_IMW_ENV12_FACTS envth))) THEN
  S2N_PCREL_MEMORY_TAC;;

(* the assumption of a goal with the given conclusion *)
let s2n_imw_asm_of (tm:term) = fun (asl,w) ->
  snd(find (fun (_,th) -> concl th = tm) asl);;

(* the slot of clock_gettime in the table of imports (for the callees that  *)
(* read the time)                                                            *)
let S2N_IMW_ENV_GOT_CLOCK = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_clock_gettime))) s =
         imp "clock_gettime"`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xff6d0]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

let S2N_IMW_GOT_CLOCK_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) -> has_const_named "s2n_drv_inv" (concl th))
                       asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    let envth = el 4 parts in
    ASSUME_TAC(MATCH_MP S2N_IMW_ENV_GOT_CLOCK envth)) THEN
  S2N_PCREL_MEMORY_TAC;;

(* the contract of clock_gettime from the library primitives of the         *)
(* environment                                                               *)
let S2N_IMW_CLOCK_TAC =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) ->
      match fst(strip_comb(concl th)) with
        Const("s2n_lib_prims",_) -> true | _ -> false) asl) in
    let ths = CONJUNCTS(REWRITE_RULE[s2n_lib_prims; s2n_lib_libc] th) in
    ASSUME_TAC(find (fun t -> has_const_named
      "s2n_default_monotonic_clock_clock_gettime_contract" (concl t)) ths));;

(* the configuration block of the connection is a live block (non-NULL)     *)
(* whose timing checkpoint callback is NULL, from the invariant              *)
let S2N_IMW_INV_CONFIG = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g (s:armstate).
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s,
              s2n_config_size) (live h) /\
         read (memory :> bytes64
           (word_add (read (memory :> bytes64
                       (word_add conn (word s2n_connection__config))) s)
                     (word s2n_config__on_timing_checkpoint_cb))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_srv_mem;
              s2n_drv_int_core; s2n_int_heap; s2n_cfg_ok; LET_DEF;
              LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_CONFIG_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) -> has_const_named "s2n_drv_inv" (concl th))
                       asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP S2N_IMW_INV_CONFIG inv)));;

(* a constant offset from the image is not NULL *)
let S2N_IMW_WORD_NONNULL = prove
 (`!pc k. pc + k < 2 EXP 64 /\ 0 < k ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(pc + k) MOD 2 EXP 64 = pc + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* the low byte of a word that is 0 *)
let S2N_IMW_BYTE_OF_WORD0 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word 0
     ==> read (memory :> bytes8 a) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
              el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  SPEC_TAC(`read (memory :> bytes8 a) s:byte`,`b0:byte`) THEN
  SPEC_TAC(`read (memory :> bytes8 (word_add a (word 1))) s:byte`,`b1:byte`)
    THEN
  SPEC_TAC(`read (memory :> bytes8 (word_add a (word 2))) s:byte`,`b2:byte`)
    THEN
  SPEC_TAC(`read (memory :> bytes8 (word_add (word_add a (word 2)) (word 1)))
    s:byte`,`b3:byte`) THEN
  REPEAT GEN_TAC THEN BITBLAST_TAC);;

let S2N_IMW_WORD_NONNULL_ADD = prove
 (`!pc k. pc + k < 2 EXP 64 /\ 0 < k ==> ~(word_add (word pc) (word k):int64 =
   word 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  MATCH_MP_TAC S2N_IMW_WORD_NONNULL THEN ASM_REWRITE_TAC[]);;

(* the region of a window of a callee in the stack apart from a region that *)
(* is apart from the window of the pass: word_sub (word_sub sp a) b          *)
let S2N_IMW_WIN_APART_TAC =
  let pw = `(word_sub stackpointer (word(sk + 130960)):int64,sk + 130960)` in
  let cont_tac =
    REWRITE_TAC[S2N_IMW_SUBSUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    MATCH_MP_TAC S2N_IMW_G_CONTAINED_SUB THEN REPEAT CONJ_TAC THEN
    MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    S2N_IMW_ARITH_FROM [`sk + 130960 <= val(stackpointer:int64)`] in
  (MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING
    THEN
   EXISTS_TAC pw THEN CONJ_TAC THENL [cont_tac; NONOVERLAPPING_TAC]) ORELSE
  (MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
   EXISTS_TAC pw THEN CONJ_TAC THENL [cont_tac; NONOVERLAPPING_TAC]);;

(* a live block is not at NULL: it is apart from the page 0 (a fact of the  *)
(* allocator, in the modular form of the facts of S2N_IMW_APART_TAC)         *)
let S2N_IMW_NONNULL_MOD = prove
 (`!(x:int64) m. 0 < m /\ nonoverlapping_modulo (2 EXP 64) (val x,m) (0,4096)
                 ==> ~(x = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x = word 0:int64` THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[nonoverlapping_modulo] o
      check (fun th -> has_const_named "nonoverlapping_modulo" (concl th)))
        THEN
    ASM_REWRITE_TAC[VAL_WORD_0; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`0`; `0`]) THEN
    ASM_REWRITE_TAC[CONG_REFL; ADD_CLAUSES; ARITH_RULE `0 < 4096`];
    ASM_REWRITE_TAC[]]);;

(* the bytes outside the literal regions lits and the regions of the        *)
(* allocator are kept by the frame of the iteration                          *)
let S2N_IMW_MAYCHANGE_APPEND = prove
 (`!(l1:(int64#num)list) l2.
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND l1 l2)) =
     MAYCHANGE (MAP (\r. memory :> bytes r) l1) ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) l2)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; APPEND; MAYCHANGE; SEQ_ID] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[SEQ_ASSOC]);;

let S2N_IMW_FRAME_BYTES2 = prove
 (`!(lits:(int64#num)list) (rs:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) lits /\ ALL (nonoverlapping (a,k)) rs /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) lits) ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) rs)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (lits:(int64#num)list) rs`; `a:int64`; `k:num`;
                 `s:armstate`; `s':armstate`] S2N_IMW_FRAME_BYTES) THEN
  REWRITE_TAC[S2N_IMW_MAYCHANGE_APPEND; ALL_APPEND] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_FRAME_KEEP8_2 = prove
 (`!(lits:(int64#num)list) (rs:(int64#num)list) (a:int64) (s:armstate) s'.
     ALL (nonoverlapping (a,1)) (APPEND lits rs) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) lits) ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) rs)) s s'
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_APPEND] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP S2N_IMW_FRAME_BYTES2
      (CONJ (CONJUNCT1(CONJUNCT1 th))
            (CONJ (CONJUNCT2(CONJUNCT1 th)) (CONJUNCT2 th))))) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the frame fact for the literal regions lits and the regions of the        *)
(* allocator (the whole frame of the iteration)                              *)
let s2n_imw_frames2 lits =
  let f = `\r:int64#num. memory :> bytes r` in
  let mp t = mk_comb(mk_comb(
    `MAP:(int64#num->(armstate,num)component)->(int64#num)list->
         ((armstate,num)component)list`,f),t) in
  let mc = `MAYCHANGE:((armstate,num)component)list->armstate->armstate->bool`
    in
  let seq = `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
                  armstate->armstate->bool` in
  let regs =
    [`MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI:armstate->armstate->bool`;
              `MAYCHANGE [X18]:armstate->armstate->bool`;
              `MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                          X29; X30; SP]:armstate->armstate->bool`] in
  let rs = `regions:(int64#num)list` in
  let comps = rhs(concl(REWRITE_CONV[MAP] (mp lits))) in
  let fr1 = itlist (fun a b -> mk_comb(mk_comb(seq,a),b)) regs
    (mk_comb(mk_comb(seq,mk_comb(mc,mp lits)),mk_comb(mc,mp rs))) in
  let fr2 = itlist (fun a b -> mk_comb(mk_comb(seq,a),b)) regs
    (mk_comb(mk_comb(seq,mk_comb(mc,comps)),mk_comb(mc,mp rs))) in
  let eqth = prove(mk_eq(fr2,fr1),
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]) in
  fr1,fr2,eqth;;

let S2N_IMW_FRAME_FACT2 lits s0 s' =
  let fr1,fr2,eqth = s2n_imw_frames2 lits in
  W(fun (asl,g) ->
    let tr = snd(find (fun (_,th) ->
      maychange_term (concl th) && rand (concl th) = s' &&
      rand(rator(concl th)) = s0) asl) in
    SUBGOAL_THEN (mk_comb(mk_comb(fr1,s0),s')) ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [GSYM eqth] THEN
      (ALLOC_MONOTONE_MAYCHANGE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE fr2) ORELSE
       S2N_IMW_G_MONOTONE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE fr2));
      ALL_TAC]);;

let S2N_IMW_DROP_FRAME2 lits s' =
  let fr1,_,_ = s2n_imw_frames2 lits in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(f,_),s2) -> f = fr1 && s2 = s'
    | _ -> false)));;

(* from the blindness fact (labelled lbl) of a predicate about the state s0  *)
(* with the window lits ++ regions (the whole frame) to the predicate at s'  *)
let S2N_IMW_UNBLIND2_TAC lbl lits s0 s' =
  S2N_IMW_FRAME_FACT2 lits s0 s' THEN
  USE_THEN lbl (fun bl ->
    MP_TAC(SPEC s' (REWRITE_RULE[s2n_hsl_blind] bl)) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
      MATCH_MP_TAC S2N_IMW_FRAME_KEEP8_2 THEN EXISTS_TAC lits THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) th))) THEN
  S2N_IMW_DROP_FRAME2 lits s';;

(* the environment predicate of the invariant at the entry as an assumption *)
let S2N_IMW_ENV_ASSUME_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) -> has_const_named "s2n_drv_inv" (concl th))
                       asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    ASSUME_TAC(el 4 parts));;

(* the regions of the whole frame of the iteration (lits of the blindness    *)
(* lemma of the environment)                                                 *)
let S2N_IMW_WFULL =
  `[(word_sub stackpointer (word(sk + 130960)):int64),sk + 130960;
    (tlsb:int64),libs2n_tls_size; (blocked:int64),4; (ka:int64),kl;
    (io:int64),iol; (eloc:int64),4]`;;
