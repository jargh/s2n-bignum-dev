(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_client_hello_recv_spec.ml.                   *)
(*                                                                           *)
(* The first theorem goes backwards through the code, in tails, as the proof *)
(* of s2n_process_client_hello does. A tail is the theorem of the code from  *)
(* a label, at which paths meet, to the return of the function, for the      *)
(* state that the paths to the label leave. The tails and their labels are   *)
(* T_proc (0x52980, the call of s2n_process_client_hello and the epilogue),  *)
(* T_c0 (0x528c0, the test of the HelloRetryRequest handshake, the setting   *)
(* of the flag callback_invoked and the test of the configuration and of its *)
(* callback) and T_entry (the entry 0x528a0, with the error of a blocked     *)
(* callback). A tail is proved by its segments (the code from a label to the *)
(* next call or label, in a version that keeps the memory facts that the     *)
(* next tails need, with ENSURES_FRAME_INVARIANT) and the call of the next   *)
(* tail or of a callee through S2N_CONTRACT_SIM_TAC. The contents of the     *)
(* connection at the call of s2n_process_client_hello are carried as a       *)
(* number (c0, from c0e by the equation of the statement), with the lemmas   *)
(* of the contents after writes (s2n_prch_splice_gcc13_O2).                  *)
(*                                                                           *)
(* The theorem of s2n_process_client_hello is used through its spec: the     *)
(* tail P1 of its proof (its statement with the abbreviations replaced by    *)
(* the terms of their equations) is derived from the assumed theorem of the  *)
(* spec file, and its lists of facts are taken from the statement. The tools *)
(* of the proof of that function that this proof uses (the frame invariants, *)
(* the lemmas of the fields of a region and of the splices) are copied here  *)
(* with the prefix S2N_CHR_. The tails are for the contents c0 and cci as    *)
(* terms (the statements with c0 and cci replaced by their equations, which  *)
(* the last theorem substitutes).                                            *)
(*                                                                           *)
(* The second theorem is a direct proof along the path of the NULL           *)
(* configuration, with the callee s2n_handshake_type_check_tls13_flag and    *)
(* the error report.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_HELLO_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_hello_recv"; "plt_tls_get_addr"];;

let S2N_CHR_EX = S2N_CLIENT_HELLO_RECV_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Tools from the proof of s2n_process_client_hello_spec.ml: the frame       *)
(* invariants (the memory facts of a tail kept across a segment), the field  *)
(* lemmas for the contents of a region, and the contents of a region after   *)
(* writes (splices).                                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Tactics and lemmas for the proofs of the tails.                           *)
(* ------------------------------------------------------------------------- *)
(* Resolve guarded assumptions p ==> q whose antecedent conjuncts are all    *)
(* assumptions, adding q (repeat for nesting).                               *)
let S2N_CHR_UNGUARD_ONCE =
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

let S2N_CHR_UNGUARD = REPEAT S2N_CHR_UNGUARD_ONCE;;

(* Keep the pure facts as they are (for rewriting callee instances) and add  *)
(* the copies with the ALL lists expanded (drivers of NONOVERLAPPING_TAC).   *)
let S2N_CHR_EXPAND_COPIES =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let th' = REWRITE_RULE[ALL] th in
      if concl th' = concl th then failwith "same" else th') asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* split the conjunctions among the assumptions (keeping the pieces)         *)
let S2N_CHR_SPLIT_CONJS =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      if is_conj(concl th) then th else failwith "noconj") asl in
    MAP_EVERY (fun th -> FIRST_X_ASSUM(fun t -> if t = th then ALL_TAC else
      NO_TAC) THEN STRIP_ASSUME_TAC th) ths);;

(* the variables of a theorem, as the ilist of its application at the same   *)
(* names (the state placeholder s for returnaddress and stackpointer)        *)
let S2N_CHR_ILIST th = fst(strip_forall(concl th));;

(* for each assumption x = word 0 or ~(x = word 0), the val form, which      *)
(* resolves CBZ and CBNZ                                                     *)
let S2N_CHR_VALS =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    if is_eq c' && (let r = rand c' in is_comb r && is_const(rator r) &&
                    fst(dest_const(rator r)) = "word" && rand r = `0`) &&
       (let ty = type_of (lhand c') in
        match ty with Tyapp("word",_) -> true | _ -> false)
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_CHR_NZ_ADD = prove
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
(* Tools to take the statement of a callee apart.                            *)
(* ------------------------------------------------------------------------- *)
(* Helpers to take a callee statement apart                                  *)
let s2n_chr_stmt_parts stmt =
  let vars,body = strip_forall stmt in
  let pure,ens = dest_imp body in
  let _,[arm;pre;post;frame] = strip_comb ens in
  (vars,pure,pre,post,frame);;

(* the keep recipe: from the frame hypothesis to the equality of reads       *)
let S2N_CHR_KEEP_FRAME_TAC : tactic =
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

(* generator of the statement of the segment S_D and the tail D              *)
let s2n_chr_td_dedup l =
  let rec go seen = function
      [] -> []
    | x::t -> if mem x seen then go seen t else x :: go (x::seen) t in
  go [] l;;

let s2n_chr_td_s = `s:armstate`;;

let s2n_chr_ens_const = `ensures:(armstate->armstate->bool)->(armstate->
  bool)->(armstate->bool)->(armstate->armstate->bool)->bool`;;

(* generic keep lemmas for a frame: a read at a address that does not        *)
(* overlap the memory regions of the frame is kept                           *)
let s2n_chr_frame_regions (c:term) =
  let pat = `memory :> bytes(w:int64,n:num)` in
  let ts = find_terms (fun t -> can (term_match [] pat) t) c in
  map (fun t -> dest_pair(rand(rand t))) ts;;

let s2n_chr_mk_nonov a n (w,m) =
  mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,
            mk_pair(a,n)), mk_pair(w,m));;

let S2N_CHR_KEEP_TEMPLATES =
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

let s2n_chr_mk_keep_lemma frame kind =
  let (n,body) = assoc kind S2N_CHR_KEEP_TEMPLATES in
  let regs = s2n_chr_frame_regions frame in
  let a = `a:int64` in
  let nov = list_mk_conj (map (s2n_chr_mk_nonov a n) regs) in
  let body' = subst [frame,`FR:armstate->armstate->bool`] body in
  let stmt = mk_forall(a,mk_imp(nov,body')) in
  let stmt = if kind = "bytes" || kind = "bytelist" then mk_forall(n,stmt) else
    stmt in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_CHR_KEEP_FRAME_TAC);;

let s2n_chr_mk_keep_lemmas frame =
  map (fun (k,_) -> k, s2n_chr_mk_keep_lemma frame k)
    S2N_CHR_KEEP_TEMPLATES;;

(* from contained x z and nonoverlapping y z derive nonoverlapping x y       *)
let S2N_CHR_CONTAINED_DRIVERS =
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
let S2N_CHR_ABBREV_APPS =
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

let S2N_CHR_SCA_READ_FIELD = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_sca_field_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_CHR_SCA_VAL_BYTES = prove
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

let S2N_CHR_SCA_READ_WORDS = prove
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
  REWRITE_TAC[S2N_CHR_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_CHR_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* arithmetic facts about the 16-bit counts                                  *)
let S2N_CHR_VAL_ZX16_32 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_CHR_VAL_BOUND16 = prove
 (`!x:int16. val x < 65536`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the table of the cipher suites lies in the data of the library            *)
let S2N_CHR_TABLE_BOUNDS = prove
 (`!i. i < 36
       ==> libs2n_data <= SND(EL i s2n_all_cipher_suites_gcc13_O2) /\
           SND(EL i s2n_all_cipher_suites_gcc13_O2) + 104 <=
           libs2n_data + libs2n_data_size`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV);;

(* an atom of an empty region: read (bytes(a,0)) s' = v with the same atom   *)
(* at s among the assumptions (the value v is 0 there)                       *)
let S2N_CHR_ZERO_ATOM =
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

(* the generic tactic for the preservation of the facts J by a frame: after  *)
(* the preparation of the context, each atom of J(s') is kept                *)
let S2N_CHR_WIRE_SPLIT =
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [SUBST_ALL_TAC(ASSUME `wire:int64 = word 0`) THEN
    SUBGOAL_THEN `word_subword (csz:int32) (1,16):int16 = word 0` ASSUME_TAC
      THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(word_subword
       (csz:int32) (1,16):int16 = word 0) ==> ~(word 0:int64 = word 0)`)) THEN
      REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; LT]) THEN S2N_CHR_UNGUARD;
    S2N_CHR_UNGUARD];;

let S2N_CHR_KEPT_PREP =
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
  S2N_CHR_SPLIT_CONJS THEN
  REWRITE_TAC[S2N_CHR_VAL_ZX16_32] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_CHR_VAL_ZX16_32]) THEN
  ASSUME_TAC(ISPEC `word_subword (csz:int32) (1,16):int16`
    S2N_CHR_VAL_BOUND16) THEN
  ASSUME_TAC(ISPEC `ncs:int16` S2N_CHR_VAL_BOUND16) THEN
  S2N_CHR_WIRE_SPLIT THEN
  ASSUME_TAC S2N_CHR_TABLE_BOUNDS THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC;;

let S2N_CHR_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_CHR_PC_SIMP ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_SIMP_TAC ths THEN DISCH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Contents of regions after writes (splices), and facts about their parts.  *)
(* ------------------------------------------------------------------------- *)
let s2n_chr_valid_gcc13_O2 = new_recursive_definition list_RECURSION
 `(!k0 n. s2n_chr_valid_gcc13_O2 k0 n ([]:(num#num#num)list) <=> k0 <= n) /\
  (!k0 n w rest. s2n_chr_valid_gcc13_O2 k0 n (CONS (w:num#num#num) rest) <=>
     k0 <= FST w /\ s2n_chr_valid_gcc13_O2 (FST w + FST(SND w)) n rest)`;;

let s2n_chr_ok_gcc13_O2 = new_recursive_definition list_RECURSION
 `(!a c m k0 n. s2n_chr_ok_gcc13_O2 (a:int64) (c:num) (m:int64->byte) k0 n
       ([]:(num#num#num)list) <=>
     read (bytes(word_add a (word k0),n - k0)) m =
     (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (n - k0))) /\
  (!a c m k0 n w rest. s2n_chr_ok_gcc13_O2 (a:int64) (c:num) (m:int64->byte)
       k0 n (CONS (w:num#num#num) rest) <=>
     read (bytes(word_add a (word k0),FST w - k0)) m =
       (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (FST w - k0)) /\
     read (bytes(word_add a (word (FST w)),FST(SND w))) m =
       (SND(SND w)) MOD 2 EXP (8 * FST(SND w)) /\
     s2n_chr_ok_gcc13_O2 a c m (FST w + FST(SND w)) n rest)`;;

let S2N_CHR_VALID_LE = prove
 (`!ws k0 n. s2n_chr_valid_gcc13_O2 k0 n ws ==> k0 <= n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_chr_valid_gcc13_O2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`FST(h:num#num#num) + FST(SND h)`; `n:num`])
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_ARITH_TAC);;

let S2N_CHR_SPLICE_THM = prove
 (`!(ws:(num#num#num)list) (a:int64) (c:num) (m:int64->byte) k0 n.
     s2n_chr_valid_gcc13_O2 k0 n ws /\ s2n_chr_ok_gcc13_O2 a c m k0 n ws
     ==> read (bytes(word_add a (word k0),n - k0)) m =
         s2n_prch_splice_gcc13_O2 c k0 n ws`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_chr_valid_gcc13_O2; s2n_chr_ok_gcc13_O2;
              s2n_prch_splice_gcc13_O2] THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `c:num`; `m:int64->byte`; `k0:num`; `n:num`]
    THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `c:num`; `m:int64->byte`;
    `FST(h:num#num#num) + FST(SND h)`; `n:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_CHR_VALID_LE) THEN DISCH_TAC THEN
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

let S2N_CHR_SPLICE_STATE = prove
 (`!(ws:(num#num#num)list) (a:int64) (c:num) n (s:armstate).
     s2n_chr_valid_gcc13_O2 0 n ws /\
     s2n_chr_ok_gcc13_O2 a c (read memory s) 0 n ws
     ==> read (memory :> bytes(a,n)) s = s2n_prch_splice_gcc13_O2 c 0 n ws`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ws:(num#num#num)list`; `a:int64`; `c:num`;
                `read memory (s:armstate):int64->byte`; `0`; `n:num`]
         S2N_CHR_SPLICE_THM) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; SUB_0; READ_COMPONENT_COMPOSE]);;

(* normalization of the forms that the unfolding of valid and ok leaves      *)
let S2N_CHR_OK_NORM =
  REWRITE_TAC[s2n_chr_valid_gcc13_O2; s2n_chr_ok_gcc13_O2; FST; SND;
              GSYM READ_COMPONENT_COMPOSE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              WORD_ADD_0; SUB_0; DIV_1; EXP; MULT_CLAUSES; ADD_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV ORELSEC
    NUM_MULT_CONV));;

(* facts about the parts of a region from its contents                       *)
let S2N_CHR_NORM_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0;
               s2n_sca_field_gcc13_O2; DIV_1; EXP; MULT_CLAUSES; ADD_CLAUSES]
                 THENC
  DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV ORELSEC NUM_MULT_CONV);;

(* the fact read (bytes(a+k,m)) sv = (c DIV 2^(8k)) MOD 2^(8m), from the     *)
(* atom read (bytes(a,n)) sv = c among the assumptions                       *)
let S2N_CHR_REGION_FACT sv a n c k m =
  let atom = list_mk_comb(`read:(armstate,num)component->armstate->num`,
      [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                              (int64->byte,num)component->
                              (armstate,num)component`,`memory`),
               mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                       mk_pair(a, mk_small_numeral n))); sv]) in
  let atom = mk_eq(atom, c) in
  let th = ISPECL [a; mk_small_numeral n; c; mk_small_numeral k;
                   mk_small_numeral m; sv] S2N_CHR_SCA_READ_FIELD in
  let kmn = EQT_ELIM(NUM_REDUCE_CONV (rand(lhand(concl th)))) in
  let th' = MP th (CONJ (ASSUME atom) kmn) in
  let th'' = CONV_RULE S2N_CHR_NORM_CONV th' in
  SUBGOAL_THEN (concl th'') ASSUME_TAC THENL [ACCEPT_TAC th''; ALL_TAC];;

let S2N_CHR_VAL_MOD8 = prove
 (`!b:byte. val b MOD 2 EXP 8 = val b`,
  GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8]);;

let S2N_CHR_VB_GSYM = map GSYM (CONJUNCTS S2N_CHR_SCA_VAL_BYTES);;

(* ------------------------------------------------------------------------- *)
(* Tail I, from 0x516cc: the store of the curve and the processing of the    *)
(* extensions of the ClientHello.                                            *)
(* ------------------------------------------------------------------------- *)
(* fields of a region, in terms of s2n_elp_bytes                             *)
let S2N_CHR_SCA_ELP = prove
 (`!n k m. s2n_sca_field_gcc13_O2 n k m = s2n_elp_bytes_gcc13_O2 n k m`,
  REWRITE_TAC[s2n_sca_field_gcc13_O2; s2n_elp_bytes_gcc13_O2]);;

let S2N_CHR_FIELDS =
  let th = S2N_CHR_SCA_READ_WORDS in
  let [t8;t32;t64] = CONJUNCTS th in
  let f t = REWRITE_RULE[S2N_CHR_SCA_ELP] t in
  let t16 = prove
   (`!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 2 <= n
      ==> read (memory :> bytes16(word_add a (word k))) s =
          word(s2n_elp_bytes_gcc13_O2 N k 2)`,
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
    REWRITE_TAC[S2N_CHR_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM S2N_CHR_SCA_ELP] THEN
    MATCH_MP_TAC S2N_CHR_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  (f t8, t16, f t32, f t64);;

let (S2N_CHR_F8, S2N_CHR_F16, S2N_CHR_F32, S2N_CHR_F64) = S2N_CHR_FIELDS;;

let S2N_CHR_VAL_ADD_SMALL = prove
 (`!(a:int64) k. val a + k < 2 EXP 64 ==> val (word_add a (word k)) = val a +
   k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_CHR_TI_NZ_TAC =
  SUBGOAL_THEN `~(word_add (conn:int64) (word 2808) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CHR_NZ_ADD THEN
    MP_TAC(ASSUME `val (conn:int64) + 4280 <= 2 EXP 64`) THEN ARITH_TAC;
      ALL_TAC] THEN
  SUBGOAL_THEN `val (word_add (conn:int64) (word 2808)) = val conn + 2808`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CHR_VAL_ADD_SMALL THEN
    MP_TAC(ASSUME `val (conn:int64) + 4280 <= 2 EXP 64`) THEN ARITH_TAC;
      ALL_TAC];;

let s2n_chr_tp_mk_stmt_p vars pure pre post frame =
  let ens = list_mk_comb(s2n_chr_ens_const, [`arm:armstate->armstate->bool`;
    pre; post; frame]) in
  list_mk_forall(vars, mk_imp(list_mk_conj pure, ens));;

let S2N_CHR_TP_START = S2N_CHR_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_CHR_VALS THEN S2N_CHR_UNGUARD;;

let S2N_CHR_TP_FIN = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

(* a thinned version of the kept-atom tactic: the side goals of              *)
(* nonoverlapping are proved in a context with the facts of their regions    *)
let s2n_chr_tp_global_names = ["pc"; "stackpointer"; "tlsb"; "ea"; "el"; "ev";
  "tga"; "returnaddress"];;

let s2n_chr_tp_num_rel c =
  let c' = if is_neg c then rand c else c in
  is_comb c' && is_comb (rator c') &&
  (match rator(rator c') with
     Const(("<"|"<="|"="),_) -> type_of (rand (rator c')) = `:num`
   | _ -> false);;

(* the variables connected to vs by numeric facts (two rounds)               *)
let s2n_chr_tp_close vs asl =
  let nums = filter (fun (_,th) -> s2n_chr_tp_num_rel (concl th)) asl in
  let step vs =
    itlist (fun (_,th) acc ->
      let fvs = frees (concl th) in
      if exists (fun v -> mem v fvs) vs then union fvs acc else acc) nums vs in
  step (step vs);;

let S2N_CHR_TP_THIN : tactic = fun (asl,w) ->
  let vs = frees w in
  let spec = filter (fun v -> not(mem (fst(dest_var v))
    s2n_chr_tp_global_names)) vs in
  let clo = s2n_chr_tp_close vs asl in
  let relevant (_,th) =
    let c = concl th in
    let fvs = frees c in
    let is_nov = (match c with
                    Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ ->
                      false) in
    let is_cont = (match c with Comb(Comb(Const("contained",_),_),_) -> true |
      _ -> false) in
    if is_nov || is_cont then
      forall (fun v -> mem (fst(dest_var v)) s2n_chr_tp_global_names) fvs ||
      exists (fun v -> mem v fvs) spec
    else if s2n_chr_tp_num_rel c then exists (fun v -> mem v fvs) clo
    else false in
  (null_meta, [(filter relevant asl,w)], fun _ [th] -> th);;

(* a version of the instantiation of the quantified drivers that does not    *)
(* split disjunctions                                                        *)
let S2N_CHR_TP_INST_FRESH vars0 =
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
let S2N_CHR_TP_THIN_ATOM : tactic = fun (asl,w) ->
  let l = lhand w in
  let c = rand(rator l) in
  let e = (match rand c with
      Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
        -> a
    | Comb(Const("bytes",_), p) -> fst(dest_pair p)
    | Comb(Const("bytelist",_), p) -> fst(dest_pair p)
    | _ -> failwith "TP_THIN_ATOM") in
  let spec = filter (fun v -> not(mem (fst(dest_var v)) ("s'" :: "s" ::
    s2n_chr_tp_global_names))) (frees e) in
  let spec = if spec = [] then filter (fun v -> not(mem (fst(dest_var v)) ("s'"
    :: "s" :: ["stackpointer";"tlsb"]))) (frees e) else spec in
  let spec = s2n_chr_tp_close spec asl in
  let is_global v = mem (fst(dest_var v)) s2n_chr_tp_global_names in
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

let S2N_CHR_TP_ATOM_TAC2 keeps vars0 frame =
  FIRST [S2N_CHR_ZERO_ATOM;
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_CHR_TP_THIN_ATOM THEN S2N_CHR_UNGUARD THEN S2N_CHR_TP_INST_FRESH
    vars0 THEN
  S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD THEN
  S2N_CHR_ABBREV_APPS THEN S2N_CHR_CONTAINED_DRIVERS THEN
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
    MP_TAC th0 THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN S2N_CHR_TP_THIN THEN
      NONOVERLAPPING_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MP (SPECL [s;s'] th) fh)) THEN
    S2N_CHR_UNGUARD THEN
    ASM_REWRITE_TAC[]))]];;

(* S_P1AB' and S_P1C': the segments with the kept atoms                      *)
let S2N_CHR_TP_KEPT_TAC2 pre keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN pre THEN
  S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_CHR_KEPT_PREP THEN S2N_CHR_TP_ATOM_TAC2 keeps vars frame;;

let S2N_CHR_TP1_PRE = S2N_CHR_TI_NZ_TAC;;

(* ------------------------------------------------------------------------- *)
(* The tail P1 of s2n_process_client_hello, from the statement of its spec:  *)
(* the abbreviations wins1, ... of that statement are replaced by the terms  *)
(* that its equations give, and the lists of the facts are those of the      *)
(* statement (the variables, the pure facts, the facts of the precondition   *)
(* after the registers, the postcondition).                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_chr_abbrevs =
  ["wins1"; "pol"; "wins2"; "flg1"; "wins3"; "res_a"; "wins4"; "wins5";
   "wins6"; "wins7"; "vmin"; "ccx"; "vact"; "res_v"];;

let s2n_chr_pub =
  S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let (s2n_chr_pvars,s2n_chr_pbody) = strip_forall s2n_chr_pub;;

let (s2n_chr_pant,s2n_chr_pens) = dest_imp s2n_chr_pbody;;

let s2n_chr_pconjs = conjuncts s2n_chr_pant;;

let s2n_chr_isabbr c =
  is_eq c && is_var(lhs c) && mem (fst(dest_var(lhs c))) s2n_chr_abbrevs;;

let s2n_chr_abeqs = filter s2n_chr_isabbr s2n_chr_pconjs;;

(* the terms of the abbreviations, in the order of the list, each with the   *)
(* earlier abbreviations replaced                                            *)
let s2n_chr_sub_list =
  List.fold_left (fun acc nm ->
    let eq = find (fun c -> fst(dest_var(lhs c)) = nm) s2n_chr_abeqs in
    (vsubst acc (rhs eq),lhs eq) :: acc) [] s2n_chr_abbrevs;;

let s2n_chr_expand t = vsubst s2n_chr_sub_list t;;

let s2n_chr_tp1_pure =
  map s2n_chr_expand (filter (fun c -> not(s2n_chr_isabbr c)) s2n_chr_pconjs);;

let s2n_chr_tp1_vars =
  filter (fun v -> not(mem (fst(dest_var v)) s2n_chr_abbrevs)) s2n_chr_pvars;;

let s2n_chr_tp1_ens = s2n_chr_expand s2n_chr_pens;;

let (s2n_chr_tp1_pre,s2n_chr_tp1_post_T,s2n_chr_tp1_frame) =
  match strip_comb s2n_chr_tp1_ens with
    (_,[_;p;q;c]) -> (p,q,c)
  | _ -> failwith "s2n_chr_tp1_ens";;

(* the facts of the precondition after the 9 of the registers and the        *)
(* contents of the connection                                                *)
let s2n_chr_tp1_pre_atoms =
  snd(chop_list 9 (conjuncts (snd(dest_abs s2n_chr_tp1_pre))));;

let s2n_chr_tp1_cci_def =
  find (fun c -> is_eq c && lhs c = `cci:num`) s2n_chr_tp1_pure;;

let s2n_chr_tp1_ccx = rhs s2n_chr_tp1_cci_def;;

let s2n_chr_tp1_c162 =
  `read (memory :> bytes8 (word_add conn (word 162))) s = (sv0:byte)`;;

let S2N_CHR_TAIL_P1_STMT_FN =
  let t = list_mk_forall(s2n_chr_tp1_vars,
            mk_imp(list_mk_conj s2n_chr_tp1_pure,s2n_chr_tp1_ens)) in
  fun () -> t;;

let S2N_CHR_TAIL_P1 = prove(S2N_CHR_TAIL_P1_STMT_FN(),
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL (map (fun v -> try rev_assoc v s2n_chr_sub_list
                              with Failure _ -> v) s2n_chr_pvars)
               S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ===== s2n_client_hello_recv: statements of the tails and segments =====   *)
(* stackpointer of CHR = the stack pointer at its entry minus 96: its frame  *)
(* is (stackpointer + 64, 32) and the frame of s2n_process_client_hello,     *)
(* whose stackpointer is the same variable, is (stackpointer, 64) and below. *)
let s2n_chr_new_vars =
  [`c0e:num`; `fle:byte`; `actual0:byte`; `mode0:int32`; `cv0:byte`;
   `htype0:int32`];;

let s2n_chr_vars = s2n_chr_tp1_vars @ s2n_chr_new_vars;;

let s2n_chr_s = s2n_chr_td_s;;

(* the registers at the three labels                                         *)
let s2n_chr_regs_entry_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x528a0) /\
  read SP s = word_add stackpointer (word 96) /\
  read X30 s = returnaddress /\
  read X0 s = conn /\
  read X19 s = x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init /\
  read (memory :> bytes(conn,4280)) s = (c0e:num)`;;

let s2n_chr_regs_c0_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x528c0) /\
  read SP s = word_add stackpointer (word 64) /\
  read X19 s = conn /\ read X20 s = x20_init /\
  read X29 s = word_add stackpointer (word 64) /\
  read (memory :> bytes(conn,4280)) s = (c0e:num)`;;

let s2n_chr_regs_proc_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x52980) /\
  read SP s = word_add stackpointer (word 64) /\
  read X19 s = conn /\ read X20 s = x20_init /\
  read X29 s = word_add stackpointer (word 64) /\
  read (memory :> bytes(conn,4280)) s = (c0:num)`;;

(* the saved registers in the frame of the function                          *)
let s2n_chr_saved =
 [`read (memory :> bytes64 (word_add stackpointer (word 64))) s =
   (x29_init:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 72))) s =
   (returnaddress:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 80))) s =
   (x19_init:int64)`];;

(* the callback of the configuration is NULL                                 *)
let s2n_chr_cb_atom =
 `read (memory :> bytes64 (word_add (config:int64) (word 120))) s = word 0`;;

(* a HelloRetryRequest handshake                                             *)
let s2n_chr_hrr =
 `33 < val(s2n_connection_protocol_version_gcc13_O2 (actual0:byte)
            (mode0:int32) (cv0:byte) (sv0:byte)) /\
  ~(word_and (word 16:int32) (htype0:int32) = word 0)`;;

let s2n_chr_c0_eq =
  subst [s2n_chr_hrr,`HRR:bool`]
 `(c0:num) = (if bit 1 (fle:byte) \/ (HRR:bool) then (c0e:num)
              else s2n_prch_splice_gcc13_O2 c0e 0 4280
                    [(3586,1,val(word_or fle (word 2):byte))])`;;

let s2n_chr_fields =
 [`word (s2n_elp_bytes_gcc13_O2 (c0e:num) 3586 1) = (fle:byte)`;
  `word (s2n_elp_bytes_gcc13_O2 (c0e:num) 163 1) = (actual0:byte)`;
  `word (s2n_elp_bytes_gcc13_O2 (c0e:num) 92 4) = (mode0:int32)`;
  `word (s2n_elp_bytes_gcc13_O2 (c0e:num) 161 1) = (cv0:byte)`;
  `word (s2n_elp_bytes_gcc13_O2 (c0e:num) 2028 4) = (htype0:int32)`];;

let s2n_chr_pair_p = mk_pair(`word_sub (stackpointer:int64) (word 4880)`,
  `4944`);;

let s2n_chr_pair_c = mk_pair(`word_add (stackpointer:int64) (word 64)`, `32`);;

let s2n_chr_e2 =
  let has_wp t = can (find_term (fun u -> u = s2n_chr_pair_p)) t in
  let ps = filter has_wp s2n_chr_tp1_pure in
  map (subst [s2n_chr_pair_c, s2n_chr_pair_p]) ps;;

let s2n_chr_pure_extra = conjuncts
 `val (stackpointer:int64) + 96 <= 2 EXP 64 /\
  bit 4 (fle:byte) /\
  nonoverlapping (word_add (stackpointer:int64) (word 32),32)
                 (word pc,libs2n_size) /\
  (~(conn:int64 = word 0)
   ==> nonoverlapping (conn,s2n_connection_size)
                      (word_add stackpointer (word 32),32))`;;

let s2n_chr_post_proc =
  let (s,b) = dest_abs s2n_chr_tp1_post_T in
  mk_abs(s, subst [`word_add (stackpointer:int64) (word 96)`,
                   `word_add (stackpointer:int64) (word 64)`] b);;

let s2n_chr_c_main =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),4880);
             memory :> bytes(stackpointer,64);
             memory :> bytes(word_add stackpointer (word 64),32);
             memory :> bytes(conn,4280);
             memory :> bytes(sec,8);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_chr_atoms = s2n_chr_tp1_pre_atoms;;

let s2n_chr_mk_pre regs_text extra =
  mk_abs(s2n_chr_s, list_mk_conj (conjuncts regs_text @ extra));;

let s2n_chr_pre_proc = s2n_chr_mk_pre s2n_chr_regs_proc_text
  (s2n_chr_saved @ s2n_chr_atoms);;

let s2n_chr_async_post_text =
 `read PC s = returnaddress /\ read SP s = word_add stackpointer (word 96) /\
  read X30 s = returnaddress /\ read X19 s = x19_init /\
  read X20 s = x20_init /\ read X29 s = x29_init /\
  read X0 s = word 0xffffffff /\
  read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
  word S2N_ERR_ASYNC_BLOCKED`;;

let s2n_chr_fle_atom =
 `read (memory :> bytes8 (word_add (conn:int64) (word 3586))) s = (fle:byte)`;;

let s2n_chr_field_atoms =
 [`read (memory :> bytes8 (word_add (conn:int64) (word 163))) s =
   (actual0:byte)`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 92))) s =
    (mode0:int32)`;
  `read (memory :> bytes8 (word_add (conn:int64) (word 161))) s = (cv0:byte)`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s =
   (htype0:int32)`];;

let s2n_chr_conn_cfg_atom =
 `read (memory :> bytes64 (word_add (conn:int64) (word 8))) s =
   (config:int64)`;;

(* ---- S_E: the prologue and the tests of the flags byte ----               *)
let s2n_chr_se_psi = s2n_chr_mk_pre s2n_chr_regs_entry_text
  [s2n_chr_fle_atom];;

let s2n_chr_se_qsi =
  mk_abs(s2n_chr_s, list_mk_conj (
   [`read PC s = (if bit 1 (fle:byte) then word(pc + 0x52980)
                  else word(pc + 0x528c0))`;
    `read SP s = word_add stackpointer (word 64)`;
    `read X19 s = (conn:int64)`; `read X20 s = (x20_init:int64)`;
    `read X29 s = word_add stackpointer (word 64)`;
    `read (memory :> bytes(conn,4280)) s = (c0e:num)`] @ s2n_chr_saved));;

let s2n_chr_se_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X19; X29; SP] ,,
  MAYCHANGE [memory :> bytes(word_add stackpointer (word 64),32)]`;;

(* s2n_client_hello_recv: the async error segment                            *)
let s2n_chr_regs_entry_nc =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x528a0) /\
  read SP s = word_add stackpointer (word 96) /\
  read X30 s = returnaddress /\
  read X0 s = conn /\
  read X19 s = x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init`;;

let s2n_chr_tls_atoms =
  filter (fun t ->
    can (find_term (fun u -> u = `word(pc + got_tls_get_addr):int64`)) t ||
    can (find_term (fun u -> u = `word(pc +
      data_s_s2n_stack_traces_enabled):int64`)) t ||
    can (find_term (fun u -> u = `ea:int64`)) t &&
    can (find_term (fun u -> u = `ev:num`)) t) s2n_chr_atoms;;

let s2n_chr_asyn_psi = s2n_chr_mk_pre s2n_chr_regs_entry_nc
  (s2n_chr_fle_atom :: s2n_chr_tls_atoms);;

let s2n_chr_asyn_qsi = mk_abs(s2n_chr_s, s2n_chr_async_post_text);;

(* T_P1 with the saved registers of the function kept                        *)
let s2n_chr_px_new = [`sx29:int64`; `sra:int64`; `sx19:int64`];;

let s2n_chr_px_vars = s2n_chr_tp1_vars @ s2n_chr_px_new;;

let s2n_chr_saved_x =
 [`read (memory :> bytes64 (word_add stackpointer (word 64))) s =
   (sx29:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 72))) s = (sra:int64)`;
  `read (memory :> bytes64 (word_add stackpointer (word 80))) s =
    (sx19:int64)`];;

let s2n_chr_px_pure = s2n_chr_td_dedup (s2n_chr_tp1_pure @ s2n_chr_e2 @
  [`val (stackpointer:int64) + 96 <= 2 EXP 64`]);;

let (s2n_chr_p1v, s2n_chr_p1pure, s2n_chr_p1pre, s2n_chr_p1post,
  s2n_chr_p1frame) =
  s2n_chr_stmt_parts (S2N_CHR_TAIL_P1_STMT_FN());;

let s2n_chr_px_pre = let (s,b) = dest_abs s2n_chr_p1pre in
  mk_abs(s, mk_conj(b, list_mk_conj s2n_chr_saved_x));;

let s2n_chr_px_post = let (s,b) = dest_abs s2n_chr_p1post in
  mk_abs(s, mk_conj(b, list_mk_conj s2n_chr_saved_x));;

let S2N_CHR_P1X_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_px_vars s2n_chr_px_pure
    s2n_chr_px_pre s2n_chr_px_post s2n_chr_p1frame in fun () -> t;;

let S2N_CHR_P1X_KEEPS = s2n_chr_mk_keep_lemmas s2n_chr_p1frame;;

let s2n_chr_px_J_abs = mk_abs(s2n_chr_td_s, list_mk_conj s2n_chr_saved_x);;

let S2N_CHR_P1X = prove(S2N_CHR_P1X_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_chr_p1pre; s2n_chr_p1post; s2n_chr_p1frame; s2n_chr_px_J_abs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_CHR_TP_KEPT_TAC2 S2N_CHR_TP1_PRE S2N_CHR_P1X_KEEPS
      s2n_chr_px_vars s2n_chr_p1frame;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_chr_tp1_vars S2N_CHR_TAIL_P1) THEN
      ASM_REWRITE_TAC[])]);;

(* the segment S_proc0: mov x0,x19; bl s2n_process_client_hello              *)
let s2n_chr_pure_proc = s2n_chr_td_dedup (s2n_chr_tp1_pure @ s2n_chr_e2 @
  [`val (stackpointer:int64) + 96 <= 2 EXP 64`]);;

let s2n_chr_pure_pseg = filter (fun t -> t <> s2n_chr_tp1_cci_def)
  s2n_chr_pure_proc;;

let s2n_chr_proc0_psi = s2n_chr_mk_pre s2n_chr_regs_proc_text [];;

let s2n_chr_proc0_qsi = mk_abs(s2n_chr_s, list_mk_conj
 [`read PC s = word(pc + 0x51640)`;
  `read SP s = word_add stackpointer (word 64)`;
  `read X30 s = word(pc + 0x52988)`;
  `read X0 s = (conn:int64)`;
  `read X19 s = (conn:int64)`; `read X20 s = (x20_init:int64)`;
  `read X29 s = word_add stackpointer (word 64)`;
  `read (memory :> bytes(conn,4280)) s = (c0:num)`]);;

let s2n_chr_proc0_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
  MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_CHR_SEG_PROC0_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_tp1_vars s2n_chr_pure_pseg
    s2n_chr_proc0_psi s2n_chr_proc0_qsi s2n_chr_proc0_c in fun () -> t;;

let S2N_CHR_SEG_PROC0 = prove(S2N_CHR_SEG_PROC0_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD THEN
  S2N_CHR_TP_START THEN
  ARM_STEPS_TAC S2N_CHR_EX (1--2) THEN S2N_CHR_TP_FIN);;

let s2n_chr_proc0_J = s2n_chr_saved @ s2n_chr_atoms;;

let s2n_chr_proc0_pre' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs
  s2n_chr_proc0_psi),
  list_mk_conj s2n_chr_proc0_J));;

let s2n_chr_proc0_post' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs
  s2n_chr_proc0_qsi),
  list_mk_conj s2n_chr_proc0_J));;

let S2N_CHR_SEG_PROC0'_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_tp1_vars s2n_chr_pure_pseg
    s2n_chr_proc0_pre'
    s2n_chr_proc0_post' s2n_chr_proc0_c in fun () -> t;;

let S2N_CHR_PROC0_KEEPS = s2n_chr_mk_keep_lemmas s2n_chr_proc0_c;;

let s2n_chr_proc0_J_abs = mk_abs(s2n_chr_s, list_mk_conj s2n_chr_proc0_J);;

let S2N_CHR_SEG_PROC0' = prove(S2N_CHR_SEG_PROC0'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_chr_proc0_psi; s2n_chr_proc0_qsi; s2n_chr_proc0_c;
    s2n_chr_proc0_J_abs] ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_CHR_TP_KEPT_TAC2 S2N_CHR_TP1_PRE S2N_CHR_PROC0_KEEPS
      s2n_chr_tp1_vars s2n_chr_proc0_c;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_chr_tp1_vars S2N_CHR_SEG_PROC0) THEN
      ASM_REWRITE_TAC[])]);;

(* T_proc                                                                    *)
let S2N_CHR_PROC_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_tp1_vars s2n_chr_pure_proc
    s2n_chr_pre_proc
    s2n_chr_post_proc s2n_chr_c_main in fun () -> t;;

(* ===== the instances of the process pure facts and atoms at the contents   *)
(* c0 = C0 and cci = CCI, in terms of the entry contents c0e =====           *)
let s2n_chr_c0_tm =
  subst [s2n_chr_hrr,`HRR:bool`]
 `(if bit 1 (fle:byte) \/ (HRR:bool) then (c0e:num)
   else s2n_prch_splice_gcc13_O2 c0e 0 4280
         [(3586,1,val(word_or fle (word 2):byte))])`;;

let s2n_chr_cci_tm = vsubst [s2n_chr_c0_tm,`c0:num`] (rand
  s2n_chr_tp1_cci_def);;

let s2n_chr_sub t = vsubst [s2n_chr_c0_tm,`c0:num`; s2n_chr_cci_tm,`cci:num`]
  t;;

let s2n_chr_vars_i =
  filter (fun v -> v <> `c0:num` && v <> `cci:num`) s2n_chr_vars;;

let s2n_chr_pure_i =
  s2n_chr_td_dedup (map s2n_chr_sub
   (filter (fun t -> t <> s2n_chr_tp1_cci_def) s2n_chr_tp1_pure @
    s2n_chr_e2 @ s2n_chr_pure_extra @ s2n_chr_fields @
    [`contained (word_add (stackpointer:int64) (word 32),32)
               (word_sub stackpointer (word 4880),4944)`]));;

let s2n_chr_atoms_i = map s2n_chr_sub s2n_chr_atoms;;

let s2n_chr_post_proc_i =
  let (s,b) = dest_abs s2n_chr_post_proc in mk_abs(s, s2n_chr_sub b);;

let s2n_chr_pre_c0_i = s2n_chr_mk_pre s2n_chr_regs_c0_text
  (map s2n_chr_sub s2n_chr_saved @ s2n_chr_atoms_i @ [s2n_chr_cb_atom]);;

let s2n_chr_pre_entry_i = s2n_chr_mk_pre s2n_chr_regs_entry_text
  (s2n_chr_atoms_i @ [s2n_chr_cb_atom]);;

let s2n_chr_post_entry_i =
  let (s,b) = dest_abs s2n_chr_post_proc_i in
  mk_abs(s, mk_cond(`bit 2 (fle:byte)`, s2n_chr_async_post_text, b));;

let S2N_CHR_C0_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i
    (s2n_chr_pure_i @ [`~bit 1 (fle:byte)`]) s2n_chr_pre_c0_i
    s2n_chr_post_proc_i s2n_chr_c_main in fun () -> t;;

let S2N_CHR_ENTRY_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i s2n_chr_pure_i
    s2n_chr_pre_entry_i s2n_chr_post_entry_i s2n_chr_c_main in fun () -> t;;

(* T_P1 with the registers factored out of the leaves of the post            *)
let s2n_chr_regs_names = ["PC"; "SP"; "X30"; "X19"; "X20"; "X29"];;

let rec s2n_chr_strip xl t =
  if (let (h,_) = strip_comb t in is_const h && fst(dest_const h) =
    "s2n_prch_sc_post_gcc13_O2") then
    s2n_chr_strip xl (rhs(concl(REWRITE_CONV[s2n_prch_sc_post_gcc13_O2] t)))
  else if is_conj t then
    let (a,b) = dest_conj t in
    let a' = s2n_chr_strip xl a and b' = s2n_chr_strip xl b in
    if a' = `T` then b' else if b' = `T` then a' else mk_conj(a',b')
  else if is_cond t then
    let (c,(a,b)) = dest_cond t in mk_cond(c, s2n_chr_strip xl a, s2n_chr_strip
      xl b)
  else if is_exists t then
    let (v,b) = dest_exists t in mk_exists(v, s2n_chr_strip xl b)
  else (match t with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(r,_)),_)),v)
        when mem r s2n_chr_regs_names -> `T`
    | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("X0",_)),_)),v) ->
        mk_eq(xl,v)
    | _ -> t);;

let s2n_chr_regs6 =
 `read PC s = (returnaddress:int64) /\ read SP s = word_add stackpointer (word
   64) /\
  read X30 s = returnaddress /\ read X19 s = (x19_init:int64) /\
  read X20 s = (x20_init:int64) /\ read X29 s = (x29_init:int64)`;;

let s2n_chr_pz_nested =
  let (s,b) = dest_abs s2n_chr_p1post in s2n_chr_strip `read X0 s:int64` b;;

let s2n_chr_pz_post =
  mk_abs(s2n_chr_s, list_mk_conj [s2n_chr_regs6; s2n_chr_pz_nested] |> fun t ->
    mk_conj(t, list_mk_conj s2n_chr_saved_x));;

let S2N_CHR_P1Z_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_px_vars s2n_chr_px_pure
    s2n_chr_px_pre s2n_chr_pz_post s2n_chr_p1frame in fun () -> t;;

let s2n_chr_witness_tac =
  W(fun (asl,w) ->
    if not(is_exists w) then ALL_TAC else
    let cand = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("<",_),Var(_,_)),Comb(Const("val",_),Var("ncs",_))) ->
          true
      | _ -> false) asl in
    match cand with
      (_,th)::_ -> let j = lhand(concl th) in EXISTS_TAC j
    | [] -> failwith "witness");;

let s2n_chr_pz_imp_stmt =
  let (s1,b1) = dest_abs s2n_chr_px_post and (s2,b2) = dest_abs s2n_chr_pz_post
    in
  mk_forall(s1, mk_imp(b1, vsubst [s1,s2] b2));;

let S2N_CHR_PZ_IMP = prove(s2n_chr_pz_imp_stmt,
  X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_cond(concl th) then MP_TAC th else NO_TAC)
     THEN
    REWRITE_TAC[s2n_prch_sc_post_gcc13_O2] THEN
    REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN s2n_chr_witness_tac THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_CHR_P1Z = prove(S2N_CHR_P1Z_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC s2n_chr_px_post THEN CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ACCEPT_TAC (SPEC `s:armstate`
     S2N_CHR_PZ_IMP);
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_chr_px_vars S2N_CHR_P1X) THEN
        ASM_REWRITE_TAC[])]);;

(* ===== S_epi: the epilogue after the call, with the callee post as an      *)
(* invariant (memory facts and the facts about the value xr of X0) =====     *)
let s2n_chr_qzx_body =
  let (s,b) = dest_abs s2n_chr_p1post in s2n_chr_strip `xr:int64` b;;

let s2n_chr_regs_ret =
 `read PC s = word(pc + 0x52988) /\ read SP s = word_add stackpointer (word 64)
   /\
  read X30 s = word(pc + 0x52988) /\ read X19 s = (conn:int64) /\
  read X20 s = (x20_init:int64) /\ read X29 s = word_add stackpointer (word
    64)`;;

let s2n_chr_epi_vars = s2n_chr_tp1_vars @ [`xr:int64`];;

let s2n_chr_epi_pure = conjuncts
 `aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
  aligned 16 (stackpointer:int64) /\ val (stackpointer:int64) + 96 <= 2 EXP
    64`;;

(* the core: registers only                                                  *)
let s2n_chr_epc_psi = mk_abs(s2n_chr_s, list_mk_conj
  ([`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`] @
   conjuncts s2n_chr_regs_ret @ [`read X0 s = (xr:int64)`] @ s2n_chr_saved));;

let s2n_chr_regs_final =
 `read PC s = (returnaddress:int64) /\ read SP s = word_add stackpointer (word
   96) /\
  read X30 s = returnaddress /\ read X19 s = (x19_init:int64) /\
  read X20 s = (x20_init:int64) /\ read X29 s = (x29_init:int64)`;;

let s2n_chr_epc_qsi = mk_abs(s2n_chr_s, list_mk_conj
  (conjuncts s2n_chr_regs_final @
   [`read X0 s = word_zx (word_ishr (word_zx (xr:int64):int32) 31):int64`]));;

let s2n_chr_epi_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X19; X29; X30; SP]`;;

let S2N_CHR_EPC_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_epi_vars s2n_chr_epi_pure
    s2n_chr_epc_psi s2n_chr_epc_qsi s2n_chr_epi_c in fun () -> t;;

let S2N_CHR_EPC = prove(S2N_CHR_EPC_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_CHR_EX (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
    S2N_MONOTONE_MAYCHANGE_TAC; ALL_TAC]);;

(* the invariant Qzx, and the epilogue with it                               *)
let S2N_CHR_EPI_MEM = prove
 (subst [s2n_chr_epi_c,`FR:armstate->armstate->bool`]
   `!s s':armstate. FR s s' ==> read memory s' = read memory s`,
  S2N_CHR_KEEP_FRAME_TAC);;

let s2n_chr_qzx_abs = mk_abs(s2n_chr_s, s2n_chr_qzx_body);;

let s2n_chr_epi_pre' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs s2n_chr_epc_psi),
  s2n_chr_qzx_body));;

let s2n_chr_epi_mid = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs s2n_chr_epc_qsi),
  s2n_chr_qzx_body));;

let s2n_chr_epi_imp_stmt =
  let (s1,b1) = dest_abs s2n_chr_epi_mid and (s2,b2) = dest_abs
    s2n_chr_post_proc in
  mk_forall(s1, mk_imp(b1, vsubst [s1,s2] b2));;

let s2n_chr_epi_leaf =
  STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY s2n_chr_witness_tac THEN
  TRY(FIRST_X_ASSUM(fun th -> if is_cond(concl th) then MP_TAC th else NO_TAC)
    THEN
      REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN STRIP_TAC) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV];;

let S2N_CHR_EPI_IMP = prove(s2n_chr_epi_imp_stmt,
  X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_cond(concl th) then MP_TAC th else NO_TAC) THEN
  REWRITE_TAC[s2n_prch_sc_post_gcc13_O2] THEN
  REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  s2n_chr_epi_leaf);;

let S2N_CHR_EPI_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_epi_vars s2n_chr_epi_pure
    s2n_chr_epi_pre' s2n_chr_post_proc s2n_chr_epi_c in fun () -> t;;

let s2n_chr_epi_J_abs = s2n_chr_qzx_abs;;

let S2N_CHR_EPI = prove(S2N_CHR_EPI_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC s2n_chr_epi_mid THEN CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ACCEPT_TAC (SPEC `s:armstate`
     S2N_CHR_EPI_IMP);
    MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
      s2n_chr_epc_psi; s2n_chr_epc_qsi; s2n_chr_epi_c; s2n_chr_epi_J_abs]
      ENSURES_FRAME_INVARIANT)) THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`s:armstate`; `s':armstate`] S2N_CHR_EPI_MEM) THEN
        ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[s2n_prch_pieces_gcc13_O2;
                                  READ_COMPONENT_COMPOSE]) THEN
      REWRITE_TAC[s2n_prch_pieces_gcc13_O2; READ_COMPONENT_COMPOSE] THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(SPECL s2n_chr_epi_vars S2N_CHR_EPC) THEN
          ASM_REWRITE_TAC[])]]);;

(* the tail T_proc: from the label 0x52980                                   *)
let s2n_chr_exists_sn =
  SUBGOAL_THEN `?i. i < 256 /\ EL i (sn:byte list) = word 0` ASSUME_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; EL; HD] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let s2n_chr_cci_proc = s2n_chr_tp1_ccx;;

let s2n_chr_ilist_seg =
  map (fun v -> if v = `cci:num` then s2n_chr_cci_proc else v)
    (S2N_CHR_ILIST S2N_CHR_SEG_PROC0');;

let s2n_chr_ilist_pz =
  map (fun v ->
    match fst(dest_var v) with
      "returnaddress" -> `read X30 s:int64`
    | "x19_init" -> `read X19 s:int64`
    | "x20_init" -> `read X20 s:int64`
    | "x29_init" -> `read X29 s:int64`
    | "sx29" -> `x29_init:int64`
    | "sra" -> `returnaddress:int64`
    | "sx19" -> `x19_init:int64`
    | "cci" -> s2n_chr_cci_proc
    | _ -> v) (S2N_CHR_ILIST S2N_CHR_P1Z);;

let s2n_chr_ilist_epi =
  map (fun v ->
    match fst(dest_var v) with
      "xr" -> `read X0 s:int64`
    | "cci" -> s2n_chr_cci_proc
    | _ -> v) (S2N_CHR_ILIST S2N_CHR_EPI);;

let S2N_CHR_TAIL_PROC = prove(S2N_CHR_PROC_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if concl th = s2n_chr_tp1_cci_def then SUBST_ALL_TAC
    th
                          else NO_TAC) THEN
  S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD THEN S2N_CHR_TP_START THEN
  s2n_chr_exists_sn THEN
  S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_SEG_PROC0' s2n_chr_ilist_seg 1 THEN
  S2N_CHR_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_P1Z s2n_chr_ilist_pz 2 THEN
  S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_EPI s2n_chr_ilist_epi 3 THEN
  S2N_CHR_TP_FIN);;

let s2n_chr_c162_i = s2n_chr_sub s2n_chr_tp1_c162;;

let s2n_chr_check_thm =
  S2N_HANDSHAKE_TYPE_CHECK_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_chr_c0a_psi = s2n_chr_mk_pre s2n_chr_regs_c0_text
  (s2n_chr_field_atoms @ [s2n_chr_c162_i]);;

let s2n_chr_c0a_qsi = mk_abs(s2n_chr_s, list_mk_conj
 [subst [s2n_chr_hrr,`HRR:bool`]
   `read PC s = (if (HRR:bool) then word(pc + 0x52980) else word(pc +
     0x528d0))`;
  `read SP s = word_add stackpointer (word 64)`;
  `read X19 s = (conn:int64)`; `read X20 s = (x20_init:int64)`;
  `read X29 s = word_add stackpointer (word 64)`;
  `read (memory :> bytes(conn,4280)) s = (c0e:num)`]);;

let s2n_chr_c0a_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
  MAYCHANGE [memory :> bytes(word_add stackpointer (word 32),32)]`;;

let s2n_chr_pure_iseg = s2n_chr_pure_i;;

let S2N_CHR_SEG_C0A_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i s2n_chr_pure_iseg s2n_chr_c0a_psi
    s2n_chr_c0a_qsi s2n_chr_c0a_c in fun () -> t;;

let s2n_chr_c0a_ilist =
 [`conn:int64`; `word 16:int32`; `actual0:byte`; `mode0:int32`; `cv0:byte`;
  `sv0:byte`; `htype0:int32`; `pc:num`; `read X30 s:int64`; `read SP
    s:int64`];;

let S2N_CHR_SEG_C0A = prove(S2N_CHR_SEG_C0A_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD THEN
    S2N_CHR_TP_START THEN
  ARM_STEPS_TAC S2N_CHR_EX (1--3) THEN
  SUBGOAL_THEN `read W1 s3 = (word 16:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_CHR_EX, s2n_chr_check_thm)
   s2n_chr_c0a_ilist 4 THEN
  ASM_CASES_TAC s2n_chr_hrr THEN ARM_STEPS_TAC S2N_CHR_EX [5] THEN
    S2N_CHR_TP_FIN);;

let s2n_chr_c0a_J = s2n_chr_saved @ s2n_chr_atoms_i @ [s2n_chr_cb_atom];;

let s2n_chr_c0a_pre' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs s2n_chr_c0a_psi),
  list_mk_conj s2n_chr_c0a_J));;

let s2n_chr_c0a_post' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs
  s2n_chr_c0a_qsi),
  list_mk_conj s2n_chr_c0a_J));;

let S2N_CHR_SEG_C0A'_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i s2n_chr_pure_iseg
    s2n_chr_c0a_pre'
    s2n_chr_c0a_post' s2n_chr_c0a_c in fun () -> t;;

let S2N_CHR_C0A_KEEPS = s2n_chr_mk_keep_lemmas s2n_chr_c0a_c;;

let s2n_chr_c0a_J_abs = mk_abs(s2n_chr_s, list_mk_conj s2n_chr_c0a_J);;

let S2N_CHR_SEG_C0A' = prove(S2N_CHR_SEG_C0A'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_chr_c0a_psi; s2n_chr_c0a_qsi; s2n_chr_c0a_c; s2n_chr_c0a_J_abs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_CHR_TP_KEPT_TAC2 S2N_CHR_TP1_PRE S2N_CHR_C0A_KEEPS
      s2n_chr_vars_i s2n_chr_c0a_c;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_chr_vars_i S2N_CHR_SEG_C0A) THEN
        ASM_REWRITE_TAC[])]);;

let s2n_chr_splice_tm =
 `s2n_prch_splice_gcc13_O2 (c0e:num) 0 4280
   [(3586,1,val(word_or (fle:byte) (word 2):byte))]`;;

(* S_c0b: ldr x1,[x19,8]; ldrb; orr 2; strb [x19,3586]; cbz x1; ldr          *)
(* x2,[x1,120]; cbz x2                                                       *)
let s2n_chr_contained_conn =
 `contained (word_add (conn:int64) (word 3586),1) (conn,s2n_connection_size)`;;

let s2n_chr_pure_b = s2n_chr_pure_i @ [s2n_chr_contained_conn];;

let s2n_chr_c0b_regs =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x528d0) /\
  read SP s = word_add stackpointer (word 64) /\
  read X19 s = conn /\ read X20 s = x20_init /\
  read X29 s = word_add stackpointer (word 64) /\
  read (memory :> bytes(conn,4280)) s = (c0e:num)`;;

let s2n_chr_c0b_psi = s2n_chr_mk_pre s2n_chr_c0b_regs
  [s2n_chr_fle_atom; s2n_chr_conn_cfg_atom; s2n_chr_cb_atom];;

let s2n_chr_c0b_qsi = mk_abs(s2n_chr_s, list_mk_conj
 [`read PC s = word(pc + 0x52980)`;
  `read SP s = word_add stackpointer (word 64)`;
  `read X19 s = (conn:int64)`; `read X20 s = (x20_init:int64)`;
  `read X29 s = word_add stackpointer (word 64)`;
  mk_eq(`read (memory :> bytes(conn,4280)) s`, s2n_chr_splice_tm)]);;

let s2n_chr_c0b_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(word_add conn (word 3586),1)]`;;

let S2N_CHR_SEG_C0B_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i s2n_chr_pure_b s2n_chr_c0b_psi
    s2n_chr_c0b_qsi s2n_chr_c0b_c in fun () -> t;;

let S2N_CHR_ZX_OR2 = prove
 (`!fle:byte. word_zx (word_zx (word_zx (word_or (word_zx (word_zx
     (word_zx fle:int32):int64):int32) (word 2:int32)):int64):int32):byte =
   word_or fle (word 2)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let s2n_chr_c0b_side =
  FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC S2N_CHR_VB_GSYM THEN
         ASM_REWRITE_TAC[S2N_CHR_VAL_MOD8; S2N_CHR_ZX_OR2] THEN NO_TAC];;

let S2N_CHR_SEG_C0B = prove(S2N_CHR_SEG_C0B_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD THEN
    S2N_CHR_TP_START THEN
  S2N_CHR_REGION_FACT `s0:armstate` `conn:int64` 4280 `c0e:num` 0 3586 THEN
  S2N_CHR_REGION_FACT `s0:armstate` `conn:int64` 4280 `c0e:num` 3587 693 THEN
  ARM_STEPS_TAC S2N_CHR_EX (1--7) THEN S2N_FINAL_TAC THEN
  MATCH_MP_TAC S2N_CHR_SPLICE_STATE THEN S2N_CHR_OK_NORM THEN REPEAT CONJ_TAC
    THEN
  s2n_chr_c0b_side);;

let s2n_chr_c0b_J = s2n_chr_saved @ s2n_chr_atoms_i;;

let s2n_chr_c0b_pre' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs s2n_chr_c0b_psi),
  list_mk_conj s2n_chr_c0b_J));;

let s2n_chr_c0b_post' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs
  s2n_chr_c0b_qsi),
  list_mk_conj s2n_chr_c0b_J));;

let S2N_CHR_SEG_C0B'_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i s2n_chr_pure_b s2n_chr_c0b_pre'
    s2n_chr_c0b_post' s2n_chr_c0b_c in fun () -> t;;

let S2N_CHR_C0B_KEEPS = s2n_chr_mk_keep_lemmas s2n_chr_c0b_c;;

let s2n_chr_c0b_J_abs = mk_abs(s2n_chr_s, list_mk_conj s2n_chr_c0b_J);;

let S2N_CHR_SEG_C0B' = prove(S2N_CHR_SEG_C0B'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_chr_c0b_psi; s2n_chr_c0b_qsi; s2n_chr_c0b_c; s2n_chr_c0b_J_abs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_CHR_TP_KEPT_TAC2 S2N_CHR_TP1_PRE S2N_CHR_C0B_KEEPS
      s2n_chr_vars_i s2n_chr_c0b_c;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_chr_vars_i S2N_CHR_SEG_C0B) THEN
        ASM_REWRITE_TAC[])]);;

(* ===== S_E: stp; mov x29; ldrb; tbnz 2; str x19; mov x19,x0; tbz 4; tbnz 1 *)
(* =====                                                                     *)
let s2n_chr_pure_e = s2n_chr_pure_i @ [`~bit 2 (fle:byte)`];;

let S2N_CHR_SEG_E_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i s2n_chr_pure_e s2n_chr_se_psi
    s2n_chr_se_qsi s2n_chr_se_c in fun () -> t;;

let S2N_CHR_BITS = [S2N_CHR_ZX_ZX; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
  DIMINDEX_64; ARITH];;

let S2N_CHR_SEG_E = prove(S2N_CHR_SEG_E_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD THEN
  S2N_CHR_TP_START THEN
  ARM_STEPS_TAC S2N_CHR_EX (1--4) THEN S2N_CHR_PC_SIMP S2N_CHR_BITS THEN
  ARM_STEPS_TAC S2N_CHR_EX (5--7) THEN S2N_CHR_PC_SIMP S2N_CHR_BITS THEN
  ARM_STEPS_TAC S2N_CHR_EX [8] THEN
  ASM_CASES_TAC `bit 1 (fle:byte)` THEN S2N_CHR_PC_SIMP S2N_CHR_BITS THEN
  S2N_CHR_TP_FIN);;

let s2n_chr_se_J = s2n_chr_atoms_i @ [s2n_chr_cb_atom];;

let s2n_chr_se_pre' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs s2n_chr_se_psi),
  list_mk_conj s2n_chr_se_J));;

let s2n_chr_se_post' = mk_abs(s2n_chr_s, mk_conj(snd(dest_abs s2n_chr_se_qsi),
  list_mk_conj s2n_chr_se_J));;

let S2N_CHR_SEG_E'_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i s2n_chr_pure_e s2n_chr_se_pre'
    s2n_chr_se_post' s2n_chr_se_c in fun () -> t;;

let S2N_CHR_E_KEEPS = s2n_chr_mk_keep_lemmas s2n_chr_se_c;;

let s2n_chr_se_J_abs = mk_abs(s2n_chr_s, list_mk_conj s2n_chr_se_J);;

let S2N_CHR_SEG_E' = prove(S2N_CHR_SEG_E'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_chr_se_psi; s2n_chr_se_qsi; s2n_chr_se_c; s2n_chr_se_J_abs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_CHR_TP_KEPT_TAC2 S2N_CHR_TP1_PRE S2N_CHR_E_KEEPS
      s2n_chr_vars_i s2n_chr_se_c;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_chr_vars_i S2N_CHR_SEG_E) THEN
        ASM_REWRITE_TAC[])]);;

(* ===== SEG_ASYNC: the whole path of the entry with callback_async_blocked  *)
(* set: the error report S2N_ERR_ASYNC_BLOCKED and the return =====          *)
let S2N_CHR_SUBS =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_CALCULATE_STACKTRACE_TAC S2N_CHR_EX
      [`pc:num`; `read X30 s`] k)];;

let S2N_CHR_RUN = S2N_RUN_TAC (S2N_CHR_EX, S2N_CHR_SUBS);;

let s2n_chr_asyn_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_add stackpointer (word 64),32);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_chr_pure_a = s2n_chr_pure_i @ [`bit 2 (fle:byte)`];;

let S2N_CHR_SEG_ASYNC_STMT_FN =
  let t = s2n_chr_tp_mk_stmt_p s2n_chr_vars_i s2n_chr_pure_a
    s2n_chr_asyn_psi s2n_chr_asyn_qsi s2n_chr_asyn_c in fun () -> t;;

let S2N_CHR_CONTRACTS =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun u -> u = `tls_get_addr_contract`)) (concl th) &&
       not(is_forall(concl th)) && not(is_imp(concl th))
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

let S2N_CHR_SEG_ASYNC = prove(S2N_CHR_SEG_ASYNC_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD THEN
  S2N_CHR_TP_START THEN S2N_CHR_CONTRACTS THEN
  ARM_STEPS_TAC S2N_CHR_EX (1--4) THEN S2N_CHR_PC_SIMP S2N_CHR_BITS THEN
  S2N_CHR_RUN THEN S2N_CHR_TP_FIN);;

(* T_c0: the tail from the label 0x528c0                                     *)
let S2N_CHR_CONTAINED_CONN = prove
 (`!conn:int64. contained (word_add conn (word 3586),1) (conn,4280)`,
  GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add (conn:int64) (word 3586)) conn =
                word 3586` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the case of the HelloRetryRequest test, rewritten in the assumptions and  *)
(* the goal (the contents of the connection at the call are then a term      *)
(* without a conditional)                                                    *)
let S2N_CHR_HRR_TRUE =
  FIRST_X_ASSUM(fun th ->
    if concl th = s2n_chr_hrr then
      let ths = CONJUNCTS th in
      RULE_ASSUM_TAC(REWRITE_RULE ths) THEN REWRITE_TAC ths THEN
      MAP_EVERY ASSUME_TAC ths
    else NO_TAC);;

let S2N_CHR_HRR_FALSE =
  FIRST_X_ASSUM(fun th ->
    if concl th = mk_neg s2n_chr_hrr then
      FIRST_X_ASSUM(fun nb ->
        if concl nb = `~bit 1 (fle:byte)` then
          let ths = [EQF_INTRO th; EQF_INTRO nb] in
          RULE_ASSUM_TAC(REWRITE_RULE ths) THEN REWRITE_TAC ths THEN
          MAP_EVERY ASSUME_TAC [th; nb]
        else NO_TAC)
    else NO_TAC);;

let S2N_CHR_FIELD_TAC bytesn ft k vname vty =
  let tm = parse_term (Printf.sprintf
    "read (memory :> %s (word_add (conn:int64) (word %d))) s0 = (%s:%s)"
    bytesn k vname vty) in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; mk_small_numeral k;
                  `s0:armstate`] ft) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_CHR_FIELDS_TAC =
  S2N_CHR_FIELD_TAC "bytes8" S2N_CHR_F8 163 "actual0" "byte" THEN
  S2N_CHR_FIELD_TAC "bytes32" S2N_CHR_F32 92 "mode0" "int32" THEN
  S2N_CHR_FIELD_TAC "bytes8" S2N_CHR_F8 161 "cv0" "byte" THEN
  S2N_CHR_FIELD_TAC "bytes32" S2N_CHR_F32 2028 "htype0" "int32";;

let s2n_chr_ilist_c0a' = S2N_CHR_ILIST S2N_CHR_SEG_C0A';;

let s2n_chr_ilist_c0b' = S2N_CHR_ILIST S2N_CHR_SEG_C0B';;

(* the ilist of TAIL_PROC for contents c0                                    *)
let s2n_chr_ilist_tproc c0t =
  let cci = vsubst [c0t,`c0:num`] (rand s2n_chr_tp1_cci_def) in
  map (fun v -> if v = `c0:num` then c0t else if v = `cci:num` then cci
                else v) (S2N_CHR_ILIST S2N_CHR_TAIL_PROC);;

let s2n_chr_c0_start =
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_CHR_EXPAND_COPIES THEN S2N_CHR_UNGUARD;;

let S2N_CHR_FLE_TAC sname =
  let sv = mk_var(sname,`:armstate`) in
  let tm = subst [sv,`s0:armstate`] `read (memory :> bytes8 (word_add
    (conn:int64) (word 3586))) s0 = (fle:byte)` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `3586`; sv] S2N_CHR_F8) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let s2n_chr_splice_c0 =
 `s2n_prch_splice_gcc13_O2 (c0e:num) 0 4280
   [(3586,1,val(word_or (fle:byte) (word 2):byte))]`;;

let S2N_CHR_TAIL_C0 = prove(S2N_CHR_C0_STMT_FN(),
  s2n_chr_c0_start THEN
  ASM_CASES_TAC s2n_chr_hrr THENL
   [S2N_CHR_HRR_TRUE THEN S2N_CHR_TP_START THEN s2n_chr_exists_sn THEN
    S2N_CHR_FIELDS_TAC THEN
    S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_SEG_C0A' s2n_chr_ilist_c0a' 1 THEN
    S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_TAIL_PROC
      (s2n_chr_ilist_tproc `c0e:num`) 2 THEN
    S2N_CHR_TP_FIN;
    S2N_CHR_HRR_FALSE THEN S2N_CHR_TP_START THEN s2n_chr_exists_sn THEN
    S2N_CHR_FIELDS_TAC THEN
    ASSUME_TAC (SPEC `conn:int64` S2N_CHR_CONTAINED_CONN) THEN
    S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_SEG_C0A' s2n_chr_ilist_c0a' 1 THEN
    S2N_CHR_FLE_TAC "s1" THEN
    S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_SEG_C0B' s2n_chr_ilist_c0b' 2 THEN
    S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_TAIL_PROC
      (s2n_chr_ilist_tproc s2n_chr_splice_c0) 3 THEN
    S2N_CHR_TP_FIN]);;

(* T_entry: the whole function from the entry                                *)
let S2N_CHR_BIT_TRUE tm =
  FIRST_X_ASSUM(fun th ->
    if concl th = tm then
      RULE_ASSUM_TAC(REWRITE_RULE [EQT_INTRO th]) THEN
      REWRITE_TAC [EQT_INTRO th] THEN ASSUME_TAC th
    else NO_TAC);;

let S2N_CHR_BIT_FALSE tm =
  FIRST_X_ASSUM(fun th ->
    if concl th = mk_neg tm then
      RULE_ASSUM_TAC(REWRITE_RULE [EQF_INTRO th]) THEN
      REWRITE_TAC [EQF_INTRO th] THEN ASSUME_TAC th
    else NO_TAC);;

let s2n_chr_ilist_e' = S2N_CHR_ILIST S2N_CHR_SEG_E';;

let s2n_chr_ilist_async = S2N_CHR_ILIST S2N_CHR_SEG_ASYNC;;

let s2n_chr_ilist_c0 = S2N_CHR_ILIST S2N_CHR_TAIL_C0;;

let s2n_chr_b1 = `bit 1 (fle:byte)`;;

let s2n_chr_b2 = `bit 2 (fle:byte)`;;

let S2N_CHR_TAIL_ENTRY = prove(S2N_CHR_ENTRY_STMT_FN(),
  s2n_chr_c0_start THEN
  ASM_CASES_TAC s2n_chr_b2 THENL
   [S2N_CHR_BIT_TRUE s2n_chr_b2 THEN S2N_CHR_TP_START THEN
    s2n_chr_exists_sn THEN S2N_CHR_FLE_TAC "s0" THEN
    S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_SEG_ASYNC s2n_chr_ilist_async 1
      THEN
    S2N_CHR_TP_FIN;
    S2N_CHR_BIT_FALSE s2n_chr_b2 THEN ASM_CASES_TAC s2n_chr_b1 THENL
     [S2N_CHR_BIT_TRUE s2n_chr_b1 THEN S2N_CHR_TP_START THEN
      s2n_chr_exists_sn THEN S2N_CHR_FLE_TAC "s0" THEN
      S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_SEG_E' s2n_chr_ilist_e' 1 THEN
      S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_TAIL_PROC
        (s2n_chr_ilist_tproc `c0e:num`) 2 THEN
      S2N_CHR_TP_FIN;
      S2N_CHR_BIT_FALSE s2n_chr_b1 THEN S2N_CHR_TP_START THEN
      s2n_chr_exists_sn THEN S2N_CHR_FLE_TAC "s0" THEN
      S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_SEG_E' s2n_chr_ilist_e' 1 THEN
      S2N_CONTRACT_SIM_TAC S2N_CHR_EX S2N_CHR_TAIL_C0 s2n_chr_ilist_c0 2 THEN
      S2N_CHR_TP_FIN]]);;

(* the theorems of the spec file                                             *)
let s2n_chr_final_abbrevs =
  ["res_v"; "vact"; "ccx"; "vmin"; "wins14"; "wins13"; "wins12"; "wins11";
   "wins10"; "wins9"; "wins8"; "pol"; "res_a"; "wins7"; "flg1"; "wins6";
   "wins5"; "wins4"; "wins3"; "wins2"; "wins1"];;

let S2N_CHR_CONTAINED_SP = prove
 (`!sp:int64. contained (word_add sp (word 32),32) (word_sub sp (word
   4880),4944)`,
  GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add (sp:int64) (word 32)) (word_sub sp (word
    4880)) =
                word 4912` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let vs = fst(strip_forall(concl S2N_CHR_TAIL_ENTRY)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MAP_EVERY (fun nm ->
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && is_var(lhs c) && fst(dest_var(lhs c)) = nm
      then SUBST_ALL_TAC th else NO_TAC)) s2n_chr_final_abbrevs THEN
  FIRST_X_ASSUM(fun th -> if concl th = s2n_chr_tp1_cci_def
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = s2n_chr_c0_eq
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  MP_TAC(SPECL vs S2N_CHR_TAIL_ENTRY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC S2N_CHR_CONTAINED_SP];
    DISCH_THEN ACCEPT_TAC]);;

let s2n_chr_null_ilist =
 [`conn:int64`; `word 16:int32`; `actual0:byte`; `mode0:int32`; `cv0:byte`;
  `sv0:byte`; `htype0:int32`; `pc:num`; `read X30 s:int64`; `read SP
    s:int64`];;

let S2N_CLIENT_HELLO_RECV_NULL_CONFIG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_HELLO_RECV_NULL_CONFIG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_CHR_CONTRACTS THEN
  ARM_STEPS_TAC S2N_CHR_EX (1--4) THEN S2N_CHR_PC_SIMP S2N_CHR_BITS THEN
  ARM_STEPS_TAC S2N_CHR_EX (5--7) THEN S2N_CHR_PC_SIMP S2N_CHR_BITS THEN
  ARM_STEPS_TAC S2N_CHR_EX [8] THEN S2N_CHR_PC_SIMP S2N_CHR_BITS THEN
  ARM_STEPS_TAC S2N_CHR_EX (9--11) THEN
  SUBGOAL_THEN `read W1 s11 = (word 16:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_add stackpointer (word 64):int64)`
    ASSUME_TAC THENL
   [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_CHR_EX, s2n_chr_check_thm)
   s2n_chr_null_ilist 12 THEN
  ARM_STEPS_TAC S2N_CHR_EX [13] THEN
  S2N_CHR_PC_SIMP [WORD_ZX_0; BIT_WORD_0; WORD_ZX_TRIVIAL; DIMINDEX_32;
                    DIMINDEX_64; ARITH] THEN
  ARM_STEPS_TAC S2N_CHR_EX (14--18) THEN
  S2N_ERROR_REPORT_TAC
    (S2N_CHR_EX, S2N_CALCULATE_STACKTRACE_TAC S2N_CHR_EX) 19 THEN
  ARM_STEPS_TAC S2N_CHR_EX (47--51) THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[S2N_CHR_ZX_OR2]);;
