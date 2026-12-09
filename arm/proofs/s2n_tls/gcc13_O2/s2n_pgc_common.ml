(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics and lemmas shared by the proofs of the tails C, D and E (and A1)  *)
(* of s2n_pg_tails_spec.ml: the facts that a call of a callee with a smaller *)
(* stack window adds and drops, the arithmetic of the test of a 32-bit       *)
(* count, the taking apart of statements, and the keeping of the memory      *)
(* facts of a tail across a segment (a segment theorem is proved for the     *)
(* few facts that its code reads and writes, and the frame invariant         *)
(* theorem ENSURES_FRAME_INVARIANT keeps all the others, each fact being     *)
(* kept because its region is apart from the regions of the frame).          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;

(* ------------------------------------------------------------------------- *)
(* Drop the assumptions about the window of a callee (those added by         *)
(* S2N_PGT_SUBWIN_TAC k), but not the frame facts of a call.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_PGC_DROP_WIN k =
  let w = mk_comb(mk_comb(`word_sub:int64->int64->int64`,`stackpointer:int64`),
                  mk_comb(`word:num->int64`,mk_small_numeral k)) in
  W(fun (asl,_) ->
    MAP_EVERY (fun (_,th) ->
      if can (find_term (fun u -> u = w)) (concl th) &&
         not(maychange_term (concl th))
      then FIRST_X_ASSUM(fun t -> if t = th then ALL_TAC else NO_TAC)
      else ALL_TAC) asl);;

(* Expand the ALL lists of the assumptions that mention the window k, and   *)
(* keep their expansions as facts (the original facts are kept).            *)

let S2N_PGC_EXPAND_WIN k =
  let w = mk_comb(mk_comb(`word_sub:int64->int64->int64`,`stackpointer:int64`),
                  mk_comb(`word:num->int64`,mk_small_numeral k)) in
  W(fun (asl,_) ->
    let ths = mapfilter (fun (_,th) ->
      if can (find_term (fun u -> u = w)) (concl th) &&
         not(maychange_term (concl th))
      then
        let th' = REWRITE_RULE[ALL] th in
        if concl th' = concl th then failwith "same" else th'
      else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* ------------------------------------------------------------------------- *)
(* The test of a positive 32-bit count (cmp w0,#0; b.gt) in terms of val.    *)
(* ------------------------------------------------------------------------- *)

let S2N_PGC_BGT32 = prove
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

(* ------------------------------------------------------------------------- *)
(* Taking statements apart.                                                  *)
(* ------------------------------------------------------------------------- *)


let s2n_pgc_stmt_parts stmt =
  let vars,body = strip_forall stmt in
  let pure,ens = dest_imp body in
  let _,[arm;pre;post;frame] = strip_comb ens in
  (vars,pure,pre,post,frame);;

let s2n_pgc_pre_conjuncts pre =
  (* pre = \s. c1 /\ c2 ... *)
  let s,b = dest_abs pre in
  (s,conjuncts b);;

let s2n_pgc_show_stmt stmt =
  let vars,pure,pre,post,frame = s2n_pgc_stmt_parts stmt in
  let s,pcs = s2n_pgc_pre_conjuncts pre in
  Printf.printf "vars=%d pure_conjs=%d pre_conjs=%d\n%!"
    (length vars) (length(conjuncts pure)) (length pcs);;


let s2n_pgc_ens_parts w = match strip_comb w with (_,[_;p;q;c]) -> (p,q,c)
  | _ -> failwith "ens_parts";;

let s2n_pgc_stmt3_parts t =
  let vars,body = strip_forall t in
  let pure,ens = dest_imp body in
  vars,pure,ens;;

(* ------------------------------------------------------------------------- *)
(* Keeping the memory facts of a tail across a segment.                      *)
(* ------------------------------------------------------------------------- *)

(* the keep recipe: from the frame hypothesis to the equality of reads       *)
let S2N_PGC_KEEP_FRAME_TAC : tactic =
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
let s2n_pgc_frame_regions (c:term) =
  let pat = `memory :> bytes(w:int64,n:num)` in
  let ts = find_terms (fun t -> can (term_match [] pat) t) c in
  map (fun t -> dest_pair(rand(rand t))) ts;;

let s2n_pgc_mk_nonov a n (w,m) =
  mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,
            mk_pair(a,n)), mk_pair(w,m));;

let S2N_PGC_KEEP_TEMPLATES =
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

let s2n_pgc_mk_keep_lemma frame kind =
  let (n,body) = assoc kind S2N_PGC_KEEP_TEMPLATES in
  let regs = s2n_pgc_frame_regions frame in
  let a = `a:int64` in
  let nov = list_mk_conj (map (s2n_pgc_mk_nonov a n) regs) in
  let body' = subst [frame,`FR:armstate->armstate->bool`] body in
  let stmt = mk_forall(a,mk_imp(nov,body')) in
  let stmt = if kind = "bytes" || kind = "bytelist" then mk_forall(n,stmt) else
    stmt in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_PGC_KEEP_FRAME_TAC);;

let s2n_pgc_mk_keep_lemmas frame =
  map (fun (k,_) -> k, s2n_pgc_mk_keep_lemma frame k)
    S2N_PGC_KEEP_TEMPLATES;;

(* instantiate the quantified drivers (over numbers) at the fresh numeric    *)
(* variables of the goal, when their guards hold                             *)
let S2N_PGC_INST_FRESH vars0 =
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
let S2N_PGC_CONTAINED_DRIVERS =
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

(* a region of the image or of the writable data (S2N_CHV2_STATIC pc r) that *)
(* is apart from the image and from the data, which are apart from a region  *)
(* w of the frame, is apart from w                                           *)
let S2N_PGC_STATIC_FACTS frame : tactic = fun (asl,w as g) ->
  let regs = s2n_pgc_frame_regions frame in
  let is_static th = match concl th with
      Comb(Comb(Const("S2N_CHV2_STATIC",_),_),_) -> true | _ -> false in
  let statics = filter is_static (map snd asl) in
  let nov_c = `nonoverlapping:int64#num->int64#num->bool` in
  let one sth (wr,m) =
    let r = rand(concl sth) in
    let target = mk_comb(mk_comb(nov_c,r),mk_pair(wr,m)) in
    SUBGOAL_THEN target ASSUME_TAC THENL
     [MP_TAC sth THEN REWRITE_TAC[S2N_CHV2_STATIC; EX; OR_CLAUSES] THEN
      STRIP_TAC THEN
      (fun (asl',w') ->
        let cth = snd(find (fun (_,t) -> match concl t with
            Comb(Comb(Const("contained",_),x),_) -> x = r
          | _ -> false) asl') in
        let z = rand(concl cth) in
        let nth_tm = mk_comb(mk_comb(nov_c,mk_pair(wr,m)),z) in
        (SUBGOAL_THEN nth_tm (fun nth ->
           ACCEPT_TAC(MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cth nth))) THEN
         NONOVERLAPPING_TAC) (asl',w'));
      ALL_TAC] in
  MAP_EVERY (fun sth -> MAP_EVERY (one sth) regs) statics g;;

(* abbreviate the applications of function variables (a_sch i) in the        *)
(* address of the read of the goal, so that NONOVERLAPPING_TAC sees variable *)
(* bases                                                                     *)
let S2N_PGC_ABBREV_APPS =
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
let S2N_PGC_ATOM_TAC keeps vars0 frame =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_PGT_UNGUARD THEN S2N_PGC_INST_FRESH vars0 THEN
  S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  S2N_PGC_ABBREV_APPS THEN S2N_PGC_CONTAINED_DRIVERS THEN
  S2N_PGC_STATIC_FACTS frame THEN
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
    S2N_PGT_UNGUARD THEN S2N_PGC_INST_FRESH vars0 THEN S2N_PGT_UNGUARD THEN
    ASM_REWRITE_TAC[]))];;


(* ------------------------------------------------------------------------- *)
(* Facts about the cipher suite structures and 16-bit counts.                *)
(* ------------------------------------------------------------------------- *)

let S2N_PGC_SCA_READ_FIELD = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_sca_field_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_PGC_SCA_VAL_BYTES = prove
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

let S2N_PGC_SCA_READ_WORDS = prove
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
  REWRITE_TAC[S2N_PGC_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_PGC_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the fields at offset 0                                                    *)
let S2N_PGC_SCA_READ_WORDS0 =
  let mk th = GEN_ALL(REWRITE_RULE[WORD_ADD_0; ADD_CLAUSES]
                (INST [`0`,`k:num`] (SPEC_ALL th))) in
  end_itlist CONJ (map mk (CONJUNCTS S2N_PGC_SCA_READ_WORDS));;

let S2N_PGC_SCA_BYTE_MOD = prove
 (`!n. word(n MOD 256):byte = word n`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_PGC_SCA_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word(val w DIV 256); word(val w)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[S2N_PGC_SCA_BYTE_MOD]);;

let S2N_PGC_SCA_MOD16 = GEN `x:num`
  (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
    (SPECL [`x:num`; `256`; `256`] MOD_MULT_MOD));;

let S2N_PGC_SCA_B01 = prove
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

let S2N_PGC_SCA_READ_IANA = prove
 (`!(a:int64) n N s.
     read (memory :> bytes(a,n)) s = N /\ 26 <= n
     ==> read (memory :> bytelist(word_add a (word 24),2)) s =
         tls_u16(s2n_sca_iana_gcc13_O2 N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `24`; `2`; `s:armstate`]
         S2N_PGC_SCA_READ_FIELD) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[S2N_PGC_SCA_TLS_U16; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH; ARITH] THEN ASM_REWRITE_TAC[num_of_bytelist] THEN
  REWRITE_TAC[s2n_sca_iana_gcc13_O2; s2n_sca_field_gcc13_O2] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_16] THEN
  ABBREV_TAC `x = N DIV 2 EXP (8 * 24)` THEN
  SUBGOAL_THEN `N DIV 2 EXP (8 * 25) = x DIV 256` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[DIV_DIV] THEN
    AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MP_TAC(SPEC `x:num` S2N_PGC_SCA_MOD16) THEN
  MP_TAC(SPECL [`x MOD 256`; `(x DIV 256) MOD 256`] S2N_PGC_SCA_B01) THEN
  ANTS_TAC THENL [CONJ_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ARITH_TAC);;

(* the low byte of a 32-bit read                                             *)
let S2N_PGC_BYTE0_OF_32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s =
     word_subword (read (memory :> bytes32 a) s) (0,8)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_8] THEN
  REWRITE_TAC[S2N_PGC_SCA_VAL_BYTES; DIV_1; EXP; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBST1_TAC(ARITH_RULE `256 = 2 EXP (8 * 1)`) THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

(* arithmetic facts about the 16-bit counts                                  *)
let S2N_PGC_VAL_ZX16_32 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_PGC_VAL_BOUND16 = prove
 (`!x:int16. val x < 65536`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PGC_BYTES0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

(* the table of the cipher suites lies in the data of the library            *)
let S2N_PGC_TABLE_BOUNDS = prove
 (`!i. i < 36
       ==> libs2n_data <= SND(EL i s2n_all_cipher_suites_gcc13_O2) /\
           SND(EL i s2n_all_cipher_suites_gcc13_O2) + 104 <=
           libs2n_data + libs2n_data_size`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV);;
