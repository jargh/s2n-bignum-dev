(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics and lemmas for the proofs of the tails F, G, G' and H of          *)
(* s2n_pg_tails_spec.ml (s2n_pg_tails_b.ml): the generic ones of the proof   *)
(* of the committed tails in s2n_process_client_hello_proof.ml (guarded      *)
(* assumptions, the preservation of the memory atoms by a frame, facts about *)
(* the fields of the regions read), with the prefix S2N_PGB_.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_in_frame.ml";;

(* the code of the function and the stub of __tls_get_addr that it calls *)

let S2N_PGB_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_process_client_hello"; "plt_tls_get_addr"];;

(* Resolve guarded assumptions p ==> q whose antecedent conjuncts are all    *)
(* assumptions, adding q (repeat for nesting).                               *)
let S2N_PGB_UNGUARD_ONCE =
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

let S2N_PGB_UNGUARD = REPEAT S2N_PGB_UNGUARD_ONCE;;

(* Keep the pure facts as they are (for rewriting callee instances) and add  *)
(* the copies with the ALL lists expanded (drivers of NONOVERLAPPING_TAC).   *)
let S2N_PGB_EXPAND_COPIES =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let th' = REWRITE_RULE[ALL] th in
      if concl th' = concl th then failwith "same" else th') asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* split the conjunctions among the assumptions (keeping the pieces)         *)
let S2N_PGB_SPLIT_CONJS =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      if is_conj(concl th) then th else failwith "noconj") asl in
    MAP_EVERY (fun th -> FIRST_X_ASSUM(fun t -> if t = th then ALL_TAC else
      NO_TAC) THEN STRIP_ASSUME_TAC th) ths);;

(* for each assumption !t. t < 4 ==> P t add P ct, from ct < 4               *)
let S2N_PGB_INST_LT4 ct =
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
let S2N_PGB_REWRITE_MENTIONING name ths =
  W(fun (asl,w) ->
    let mentions t = can (find_term (fun u -> is_const u && fst(dest_const u) =
      name)) t in
    MAP_EVERY (fun (_,th) ->
      if mentions (concl th) then
        FIRST_X_ASSUM(fun t -> if t = th then ASSUME_TAC(REWRITE_RULE ths th)
          else NO_TAC)
      else ALL_TAC) asl);;

let S2N_PGB_WORD_PC_NZ = prove
 (`!pc k. pc + k < 2 EXP 64 /\ 0 < k ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(pc + k) MOD 2 EXP 64 = pc + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* name the value of a read at a state: adds the assumption rt = v           *)
let S2N_PGB_NAME_READ v rt =
  SUBGOAL_THEN (mk_exists(v,mk_eq(rt,v))) (X_CHOOSE_TAC v) THENL
   [EXISTS_TAC rt THEN REFL_TAC; ALL_TAC];;

(* the variables of a theorem, as the ilist of its application at the same   *)
(* names (the state placeholder s for returnaddress and stackpointer)        *)
let S2N_PGB_ILIST th = fst(strip_forall(concl th));;

(* for each assumption x = word 0 or ~(x = word 0), the val form, which      *)
(* resolves CBZ and CBNZ                                                     *)
let S2N_PGB_VALS =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    if is_eq c' && (let r = rand c' in is_comb r && is_const(rator r) &&
                    fst(dest_const(rator r)) = "word" && rand r = `0`) &&
       (let ty = type_of (lhand c') in
        match ty with Tyapp("word",_) -> true | _ -> false)
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_PGB_NZ_ADD = prove
 (`!(a:int64) k. 0 < val a + k /\ val a + k < 2 EXP 64
                 ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add a (word k):int64 = word(val a + k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(val(a:int64) + k) MOD 2 EXP 64 = val a + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* the keep recipe: from the frame hypothesis to the equality of reads       *)
let S2N_PGB_KEEP_FRAME_TAC : tactic =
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
let s2n_pgb_frame_regions (c:term) =
  let pat = `memory :> bytes(w:int64,n:num)` in
  let ts = find_terms (fun t -> can (term_match [] pat) t) c in
  map (fun t -> dest_pair(rand(rand t))) ts;;

let s2n_pgb_mk_nonov a n (w,m) =
  mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,
            mk_pair(a,n)), mk_pair(w,m));;

let S2N_PGB_KEEP_TEMPLATES =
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

let s2n_pgb_mk_keep_lemma frame kind =
  let (n,body) = assoc kind S2N_PGB_KEEP_TEMPLATES in
  let regs = s2n_pgb_frame_regions frame in
  let a = `a:int64` in
  let nov = list_mk_conj (map (s2n_pgb_mk_nonov a n) regs) in
  let body' = subst [frame,`FR:armstate->armstate->bool`] body in
  let stmt = mk_forall(a,mk_imp(nov,body')) in
  let stmt = if kind = "bytes" || kind = "bytelist" then mk_forall(n,stmt) else
    stmt in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_PGB_KEEP_FRAME_TAC);;

let s2n_pgb_mk_keep_lemmas frame =
  map (fun (k,_) -> k, s2n_pgb_mk_keep_lemma frame k)
    S2N_PGB_KEEP_TEMPLATES;;

(* instantiate the quantified drivers (over numbers) at the fresh numeric    *)
(* variables of the goal, when their guards hold                             *)
let S2N_PGB_INST_FRESH vars0 =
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
let S2N_PGB_CONTAINED_DRIVERS =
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
let S2N_PGB_ABBREV_APPS =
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

(* a region of the code or the data of the image (S2N_CHV2_STATIC) is apart  *)
(* from every region that is apart from both                                 *)
let S2N_PGB_NOV_SYM = prove
 (`!(x:int64#num) y. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM] THEN REPEAT STRIP_TAC THEN
  REFL_TAC);;

let S2N_PGB_STATIC_NOV = prove
 (`!pc (r:int64#num) (x:int64#num).
     S2N_CHV2_STATIC pc r /\
     nonoverlapping x (word pc,846976) /\
     nonoverlapping x (word (pc + 1016080),205832)
     ==> nonoverlapping r x`,
  REWRITE_TAC[S2N_CHV2_STATIC; EX] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word pc:int64),846976` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_PGB_NOV_SYM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word (pc + 1016080):int64),205832` THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_PGB_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_PGB_STATIC_NOV_TAC =
  MATCH_MP_TAC S2N_PGB_STATIC_NOV THEN EXISTS_TAC `pc:num` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC; NONOVERLAPPING_TAC];;

(* an atom read c s' = v of a conjunct of J: the read at s' is the read at s *)
let S2N_PGB_ATOM_TAC keeps vars0 frame =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_PGB_UNGUARD THEN S2N_PGB_INST_FRESH vars0 THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  S2N_PGB_ABBREV_APPS THEN S2N_PGB_CONTAINED_DRIVERS THEN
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
    MP_TAC th0 THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN
      FIRST [NONOVERLAPPING_TAC; S2N_PGB_STATIC_NOV_TAC];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MP (SPECL [s;s'] th) fh)) THEN
    S2N_PGB_UNGUARD THEN S2N_PGB_INST_FRESH vars0 THEN S2N_PGB_UNGUARD THEN
    ASM_REWRITE_TAC[]))];;

let S2N_PGB_SCA_READ_FIELD = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_sca_field_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_PGB_SCA_VAL_BYTES = prove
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

let S2N_PGB_SCA_READ_WORDS = prove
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
  REWRITE_TAC[S2N_PGB_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_PGB_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* the fields at offset 0                                                    *)
let S2N_PGB_SCA_READ_WORDS0 =
  let mk th = GEN_ALL(REWRITE_RULE[WORD_ADD_0; ADD_CLAUSES]
                (INST [`0`,`k:num`] (SPEC_ALL th))) in
  end_itlist CONJ (map mk (CONJUNCTS S2N_PGB_SCA_READ_WORDS));;

let S2N_PGB_SCA_BYTE_MOD = prove
 (`!n. word(n MOD 256):byte = word n`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_PGB_SCA_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word(val w DIV 256); word(val w)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[S2N_PGB_SCA_BYTE_MOD]);;

let S2N_PGB_SCA_MOD16 = GEN `x:num`
  (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
    (SPECL [`x:num`; `256`; `256`] MOD_MULT_MOD));;

let S2N_PGB_SCA_B01 = prove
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

let S2N_PGB_SCA_READ_IANA = prove
 (`!(a:int64) n N s.
     read (memory :> bytes(a,n)) s = N /\ 26 <= n
     ==> read (memory :> bytelist(word_add a (word 24),2)) s =
         tls_u16(s2n_sca_iana_gcc13_O2 N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `24`; `2`; `s:armstate`]
         S2N_PGB_SCA_READ_FIELD) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[S2N_PGB_SCA_TLS_U16; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH; ARITH] THEN ASM_REWRITE_TAC[num_of_bytelist] THEN
  REWRITE_TAC[s2n_sca_iana_gcc13_O2; s2n_sca_field_gcc13_O2] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_16] THEN
  ABBREV_TAC `x = N DIV 2 EXP (8 * 24)` THEN
  SUBGOAL_THEN `N DIV 2 EXP (8 * 25) = x DIV 256` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[DIV_DIV] THEN
    AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MP_TAC(SPEC `x:num` S2N_PGB_SCA_MOD16) THEN
  MP_TAC(SPECL [`x MOD 256`; `(x DIV 256) MOD 256`] S2N_PGB_SCA_B01) THEN
  ANTS_TAC THENL [CONJ_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ARITH_TAC);;

(* the low byte of a 32-bit read                                             *)
let S2N_PGB_BYTE0_OF_32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s =
     word_subword (read (memory :> bytes32 a) s) (0,8)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_8] THEN
  REWRITE_TAC[S2N_PGB_SCA_VAL_BYTES; DIV_1; EXP; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBST1_TAC(ARITH_RULE `256 = 2 EXP (8 * 1)`) THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

(* arithmetic facts about the 16-bit counts                                  *)
let S2N_PGB_VAL_ZX16_32 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_PGB_VAL_BOUND16 = prove
 (`!x:int16. val x < 65536`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PGB_BYTES0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

(* the table of the cipher suites lies in the data of the library            *)
let S2N_PGB_TABLE_BOUNDS = prove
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
let S2N_PGB_ZERO_ATOM =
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

let S2N_PGB_ATOM_TAC keeps vars0 frame =
  FIRST [S2N_PGB_ZERO_ATOM; S2N_PGB_ATOM_TAC keeps vars0 frame];;

(* the generic tactic for the preservation of the facts J by a frame: after  *)
(* the preparation of the context, each atom of J(s') is kept                *)
let S2N_PGB_WIRE_SPLIT =
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [SUBST_ALL_TAC(ASSUME `wire:int64 = word 0`) THEN
    SUBGOAL_THEN `word_subword (csz:int32) (1,16):int16 = word 0` ASSUME_TAC
      THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(word_subword
       (csz:int32) (1,16):int16 = word 0) ==> ~(word 0:int64 = word 0)`)) THEN
      REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; LT]) THEN S2N_PGB_UNGUARD;
    S2N_PGB_UNGUARD];;

let S2N_PGB_KEPT_PREP =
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
  S2N_PGB_SPLIT_CONJS THEN
  REWRITE_TAC[S2N_PGB_VAL_ZX16_32] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_PGB_VAL_ZX16_32]) THEN
  ASSUME_TAC(ISPEC `word_subword (csz:int32) (1,16):int16`
    S2N_PGB_VAL_BOUND16) THEN
  ASSUME_TAC(ISPEC `ncs:int16` S2N_PGB_VAL_BOUND16) THEN
  S2N_PGB_WIRE_SPLIT THEN
  ASSUME_TAC S2N_PGB_TABLE_BOUNDS THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC;;

(* the tactic that proves !s s'. J s /\ C s s' ==> J s' from the pure facts  *)
(* in one conjunction among the assumptions                                  *)
let S2N_PGB_KEPT_TAC keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_PGB_KEPT_PREP THEN
  S2N_PGB_ATOM_TAC keeps vars frame;;

let S2N_PGB_KEPT_TAC' pre keeps vars frame =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN pre THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_PGB_KEPT_PREP THEN
  S2N_PGB_ATOM_TAC keeps vars frame;;

(* flatten a conjunction of pre facts: remove guards that are known, split   *)
(* conjunctions                                                              *)
let rec s2n_pgb_flatten_pre known c =
  if is_conj c then
    let a,b = dest_conj c in s2n_pgb_flatten_pre known a @
      s2n_pgb_flatten_pre known b
  else if is_imp c then
    let p,q = dest_imp c in
    if forall (fun x -> mem x known) (conjuncts p) then s2n_pgb_flatten_pre
      known q
    else [c]
  else [c];;

(* generator of the statement of the segment S_D and the tail D              *)
let s2n_pgb_td_dedup l =
  let rec go seen = function
      [] -> []
    | x::t -> if mem x seen then go seen t else x :: go (x::seen) t in
  go [] l;;


(* the constant of ensures, the state variable, and the register atoms *)

let s2n_pgb_ens_const =
 `ensures:(armstate->armstate->bool)->(armstate->bool)->(armstate->bool)->
          (armstate->armstate->bool)->bool`;;

let s2n_pgb_s = `s:armstate`;;

let s2n_pgb_is_reg t = (match t with
    Comb(Comb(Comb(Const("aligned_bytes_loaded",_),_),_),_) -> true
  | _ -> false) ||
  (is_eq t && (match lhs t with
      Comb(Comb(Const("read",_),Const(("PC"|"SP"|"X19"|"X20"|"X30"),_)),_) ->
        true
    | _ -> false));;

(* the parts of a tail statement: variables, pure conjuncts, atoms of the    *)
(* precondition, conjuncts of the postcondition, frame                       *)

let s2n_pgb_ens_parts w =
  match strip_comb w with
    (_,[_;p;q;c]) -> (p,q,c)
  | _ -> failwith "s2n_pgb_ens_parts";;

let s2n_pgb_stmt_parts stmt =
  let vars,body = strip_forall stmt in
  let pure,ens = dest_imp body in
  let (p,q,c) = s2n_pgb_ens_parts ens in
  let (_,pb) = dest_abs p and (_,qb) = dest_abs q in
  (vars, conjuncts pure, conjuncts pb, conjuncts qb, c);;

(* ------------------------------------------------------------------------- *)
(* A list of regions apart from a window is apart from each sub-window of    *)
(* it (the callees have their own stack windows inside the window of the     *)
(* function), and the window below the frame contains that of 4880 bytes.    *)
(* ------------------------------------------------------------------------- *)

let S2N_PGB_NOV_SYM = prove
 (`!(x:int64#num) y. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM] THEN REPEAT STRIP_TAC THEN
  REFL_TAC);;

let S2N_PGB_CONTAINED_NOV = prove
 (`!(x:int64#num) y z. contained x z /\ nonoverlapping z y
                       ==> nonoverlapping x y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `z:int64#num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_PGB_NOV_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_PGB_ALL_SUBWINDOW = prove
 (`!(l:(int64#num)list) (w:int64#num) (s:int64#num).
     ALL (nonoverlapping w) l /\ contained s w
     ==> ALL (nonoverlapping s) l`,
  GEN_TAC THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_PGB_CONTAINED_NOV THEN EXISTS_TAC `w:int64#num` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_PGB_SUBWINDOW_4880 = prove
 (`!sp:int64. contained (word_sub sp (word 4880),4880)
                        (word_sub sp (word 65760),65760)`,
  GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word 4880)) (word_sub sp (word 65760))
                = word 60880:int64` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Fields of a region read as one number: the facts about the parts.         *)
(* ------------------------------------------------------------------------- *)

(* fields of a region, in terms of s2n_elp_bytes                             *)
let S2N_PGB_SCA_ELP = prove
 (`!n k m. s2n_sca_field_gcc13_O2 n k m = s2n_elp_bytes_gcc13_O2 n k m`,
  REWRITE_TAC[s2n_sca_field_gcc13_O2; s2n_elp_bytes_gcc13_O2]);;

let S2N_PGB_FIELDS =
  let th = S2N_PGB_SCA_READ_WORDS in
  let [t8;t32;t64] = CONJUNCTS th in
  let f t = REWRITE_RULE[S2N_PGB_SCA_ELP] t in
  let t16 = prove
   (`!(a:int64) n N k s.
      read (memory :> bytes(a,n)) s = N /\ k + 2 <= n
      ==> read (memory :> bytes16(word_add a (word k))) s =
          word(s2n_elp_bytes_gcc13_O2 N k 2)`,
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
    REWRITE_TAC[S2N_PGB_SCA_VAL_BYTES] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM S2N_PGB_SCA_ELP] THEN
    MATCH_MP_TAC S2N_PGB_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  (f t8, t16, f t32, f t64);;

let (S2N_PGB_F8, S2N_PGB_F16, S2N_PGB_F32, S2N_PGB_F64) = S2N_PGB_FIELDS;;

let S2N_PGB_FR = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 N k m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM S2N_PGB_SCA_ELP] THEN
  MATCH_MP_TAC S2N_PGB_SCA_READ_FIELD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

(* the byte list of a region                                                 *)
let S2N_PGB_FL = prove
 (`!(a:int64) n N k m s (l:byte list).
     read (memory :> bytes(a,n)) s = N /\ k + m <= n /\
     LENGTH l = m /\ num_of_bytelist l = s2n_elp_bytes_gcc13_O2 N k m
     ==> read (memory :> bytelist(word_add a (word k),m)) s = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `N:num`; `k:num`; `m:num`; `s:armstate`]
         S2N_PGB_FR) THEN ASM_REWRITE_TAC[]);;

let S2N_PGB_VAL_ADD_SMALL = prove
 (`!(a:int64) k. val a + k < 2 EXP 64 ==> val (word_add a (word k)) = val a +
   k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* Comparisons of bytes (HI of CMP), the PC after a branch on an assumption, *)
(* and the contract of __tls_get_addr as an assumption.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PGB_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_PGB_VAL_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_PGB_BHI =
  [S2N_PGB_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
    ARITH;
   S2N_WORD_HI_LEMMA; S2N_PGB_VAL_ZX8];;

let S2N_PGB_PC_SIMP ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_SIMP_TAC ths THEN DISCH_TAC);;

let S2N_PGB_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;


let S2N_PGB_CONTRACTS =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun u -> u = `tls_get_addr_contract`)) (concl th) &&
       not(is_forall(concl th)) && not(is_imp(concl th))
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Contents of regions after writes (splices), and facts about their parts.  *)
(* ------------------------------------------------------------------------- *)

let s2n_pgb_valid_gcc13_O2 = new_recursive_definition list_RECURSION
 `(!k0 n. s2n_pgb_valid_gcc13_O2 k0 n ([]:(num#num#num)list) <=> k0 <= n) /\
  (!k0 n w rest. s2n_pgb_valid_gcc13_O2 k0 n (CONS (w:num#num#num) rest) <=>
     k0 <= FST w /\ s2n_pgb_valid_gcc13_O2 (FST w + FST(SND w)) n rest)`;;

let s2n_pgb_ok_gcc13_O2 = new_recursive_definition list_RECURSION
 `(!a c m k0 n. s2n_pgb_ok_gcc13_O2 (a:int64) (c:num) (m:int64->byte) k0 n
       ([]:(num#num#num)list) <=>
     read (bytes(word_add a (word k0),n - k0)) m =
     (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (n - k0))) /\
  (!a c m k0 n w rest. s2n_pgb_ok_gcc13_O2 (a:int64) (c:num) (m:int64->byte)
       k0 n (CONS (w:num#num#num) rest) <=>
     read (bytes(word_add a (word k0),FST w - k0)) m =
       (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (FST w - k0)) /\
     read (bytes(word_add a (word (FST w)),FST(SND w))) m =
       (SND(SND w)) MOD 2 EXP (8 * FST(SND w)) /\
     s2n_pgb_ok_gcc13_O2 a c m (FST w + FST(SND w)) n rest)`;;

let S2N_PGB_VALID_LE = prove
 (`!ws k0 n. s2n_pgb_valid_gcc13_O2 k0 n ws ==> k0 <= n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_pgb_valid_gcc13_O2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`FST(h:num#num#num) + FST(SND h)`; `n:num`])
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_ARITH_TAC);;

let S2N_PGB_SPLICE_THM = prove
 (`!(ws:(num#num#num)list) (a:int64) (c:num) (m:int64->byte) k0 n.
     s2n_pgb_valid_gcc13_O2 k0 n ws /\ s2n_pgb_ok_gcc13_O2 a c m k0 n ws
     ==> read (bytes(word_add a (word k0),n - k0)) m =
         s2n_prch_splice_gcc13_O2 c k0 n ws`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_pgb_valid_gcc13_O2; s2n_pgb_ok_gcc13_O2;
              s2n_prch_splice_gcc13_O2] THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `c:num`; `m:int64->byte`; `k0:num`; `n:num`]
    THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `c:num`; `m:int64->byte`;
    `FST(h:num#num#num) + FST(SND h)`; `n:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_PGB_VALID_LE) THEN DISCH_TAC THEN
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

let S2N_PGB_SPLICE_STATE = prove
 (`!(ws:(num#num#num)list) (a:int64) (c:num) n (s:armstate).
     s2n_pgb_valid_gcc13_O2 0 n ws /\
     s2n_pgb_ok_gcc13_O2 a c (read memory s) 0 n ws
     ==> read (memory :> bytes(a,n)) s = s2n_prch_splice_gcc13_O2 c 0 n ws`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ws:(num#num#num)list`; `a:int64`; `c:num`;
                `read memory (s:armstate):int64->byte`; `0`; `n:num`]
         S2N_PGB_SPLICE_THM) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; SUB_0; READ_COMPONENT_COMPOSE]);;

(* normalization of the forms that the unfolding of valid and ok leaves      *)
let S2N_PGB_OK_NORM =
  REWRITE_TAC[s2n_pgb_valid_gcc13_O2; s2n_pgb_ok_gcc13_O2; FST; SND;
              GSYM READ_COMPONENT_COMPOSE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              WORD_ADD_0; SUB_0; DIV_1; EXP; MULT_CLAUSES; ADD_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV ORELSEC
    NUM_MULT_CONV));;

(* facts about the parts of a region from its contents                       *)
let S2N_PGB_NORM_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0;
               s2n_sca_field_gcc13_O2; DIV_1; EXP; MULT_CLAUSES; ADD_CLAUSES]
                 THENC
  DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV ORELSEC NUM_MULT_CONV);;

(* the fact read (bytes(a+k,m)) sv = (c DIV 2^(8k)) MOD 2^(8m), from the     *)
(* atom read (bytes(a,n)) sv = c among the assumptions                       *)
let S2N_PGB_REGION_FACT sv a n c k m =
  let atom = list_mk_comb(`read:(armstate,num)component->armstate->num`,
      [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                              (int64->byte,num)component->
                              (armstate,num)component`,`memory`),
               mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                       mk_pair(a, mk_small_numeral n))); sv]) in
  let atom = mk_eq(atom, c) in
  let th = ISPECL [a; mk_small_numeral n; c; mk_small_numeral k;
                   mk_small_numeral m; sv] S2N_PGB_SCA_READ_FIELD in
  let kmn = EQT_ELIM(NUM_REDUCE_CONV (rand(lhand(concl th)))) in
  let th' = MP th (CONJ (ASSUME atom) kmn) in
  let th'' = CONV_RULE S2N_PGB_NORM_CONV th' in
  SUBGOAL_THEN (concl th'') ASSUME_TAC THENL [ACCEPT_TAC th''; ALL_TAC];;

let S2N_PGB_VAL_MOD8 = prove
 (`!b:byte. val b MOD 2 EXP 8 = val b`,
  GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8]);;


(* ------------------------------------------------------------------------- *)
(* Facts about 16-byte regions as two words, and moduli.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PGB_VAL_MOD64 = prove
 (`!x:int64. val x MOD 2 EXP 64 = val x`,
  GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64]);;

let S2N_PGB_VAL_MOD32 = prove
 (`!x:int32. val x MOD 2 EXP 32 = val x`,
  GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32]);;

let S2N_PGB_GK_MOD = prove
 (`!(g:int64) (k:int64). (val g + 2 EXP 64 * val k) MOD 2 EXP 128 = val g + 2
   EXP 64 * val k`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `g:int64` VAL_BOUND) THEN MP_TAC(ISPEC `k:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

let S2N_PGB_BYTES16_EQ = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes(a,16)) s =
     val(read (memory :> bytes64 a) s) +
     2 EXP 64 * val(read (memory :> bytes64 (word_add a (word 8))) s)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `16 = 8 + 8` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; S2N_PGB_SCA_VAL_BYTES] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PGB_VB_GSYM = map GSYM (CONJUNCTS S2N_PGB_SCA_VAL_BYTES);;

let S2N_PGB_BYTES16_EQ_N = CONV_RULE(DEPTH_CONV NUM_RED_CONV)
  S2N_PGB_BYTES16_EQ;;

let S2N_PGB_GK_MOD_N = CONV_RULE(DEPTH_CONV NUM_RED_CONV) S2N_PGB_GK_MOD;;

let S2N_PGB_GK_MOD3 = prove
 (`!(g:int64) (k:int64).
     (val g + 18446744073709551616 * val k) MOD 2 EXP 128 =
     val g + 18446744073709551616 * val k`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `g:int64` VAL_BOUND) THEN MP_TAC(ISPEC `k:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* a number read from memory is below the power of 2 of its length *)

let S2N_PGB_READ_MOD = prove
 (`!(a:int64) n (s:armstate) v.
     read (memory :> bytes(a,n)) s = v ==> v MOD 2 EXP (8 * n) = v`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD_LEN]);;

(* the text of a goal, for the report of an unsolved case *)

let s2n_pgb_goal_text w =
  let s = String.concat " " (map String.trim
    (String.split_on_char '\n' (string_of_term w))) in
  if String.length s > 900 then String.sub s 0 900 else s;;

(* the end of a path whose post has existential witnesses for AWS-LC's      *)
(* region (the contents m1 that the callees leave); the clause of the        *)
(* digest contexts, for the contents that the path keeps (mdr mk = mdr m),   *)
(* is closed when it has become that a conjunct implies it                   *)

let S2N_PGB_FIN = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY((REWRITE_TAC[UNWIND_THM1] THEN ASM_REWRITE_TAC[] THEN
       TRY(REPEAT GEN_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2))) THEN
      NO_TAC);;

(* two witnesses for the contents of AWS-LC's region: identify them         *)

let S2N_PGB_UNIFY_KA =
  W(fun (asl,w) ->
    let is_ka th =
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),sv)),r) ->
          c = `memory :> bytes(ka:int64,kl:num)` && is_var r
      | _ -> false in
    let ths = filter is_ka (map snd asl) in
    let key th = rand(lhand(concl th)) in
    let rec go = function
        [] -> ALL_TAC
      | th::rest ->
          (match filter (fun t2 -> key t2 = key th &&
                                   rand(concl t2) <> rand(concl th)) rest with
             t2::_ ->
               SUBST_ALL_TAC(TRANS (SYM th) t2) THEN
               go (filter (fun t -> t <> t2) rest)
           | [] -> go rest) in
    go ths);;

(* the window of 144 bytes of the key share selection *)

let S2N_PGB_SUBWINDOW_144 = prove
 (`!sp:int64. contained (word_sub sp (word 144),144)
                        (word_sub sp (word 65760),65760)`,
  GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word 144)) (word_sub sp (word 65760))
                = word 65616:int64` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The start of the proofs: the conjunctions of the pure facts are split     *)
(* into assumptions (the guarded and the quantified facts stay as they are,  *)
(* and an existential is not destructed, which a callee's precondition may   *)
(* need as it is); a ghost that the pure facts define by an equation         *)
(* v = t is replaced by its value t.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PGB_STRIP_PURE =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let s2n_pgb_subst_var vname =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_var(lhs c) && fst(dest_var(lhs c)) = vname
    then SUBST_ALL_TAC th else NO_TAC);;

(* a region at a small offset inside a region (its base apart from wrapping) *)

let S2N_PGB_CONTAINED_OFFSET = prove
 (`!(c:int64) k m n.
     k + m <= n /\ n < 2 EXP 64
     ==> contained (word_add c (word k),m) (c,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add c (word k)) c = word k:int64`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;
