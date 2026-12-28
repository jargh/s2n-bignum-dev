(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics for the proof of p384_jscalarmulbase_alt: a focused symbolic step *)
(* for long straight-line code (COMB4_STEP_TAC); a driver (COMB4_REGION_TAC) *)
(* that steps an interleaving of field-operation bodies (G: general-purpose  *)
(* registers, N: NEON) from per-region data and replaces the facts of each   *)
(* finished body by one node fact &v = p384_comb_<op> ..; the modes of the G *)
(* kinds, whose templates are proved on small kernels; the start and close   *)
(* of a region proof; the NEON product and dot-product modes (radix 2^28     *)
(* limbs).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/p384_comb4_spec.ml";;
needs "arm/proofs/utils/p384_comb4_math.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* progress output of the tactics below: off (set the flag to true to        *)
(* follow a long run)                                                        *)
let p384_comb4_verbose = ref false;;

let p384_comb4_print s =
  if !p384_comb4_verbose then (Format.print_string s; Format.print_flush());;

(* ========================================================================= *)
(* The focused step COMB4_STEP_TAC execth n: the symbolic execution of       *)
(* instruction n of a region (from state s<n-1> to state s<n>; execth is the *)
(* execution theorem of the code). It is used for every instruction of the   *)
(* straight-line regions of p384_jscalarmulbase_alt, both in the scalar      *)
(* ("G") field operations and in the NEON ("N") ones.                        *)
(*                                                                           *)
(* The standard step (as in ARM_STEPS_TAC) costs time proportional to the    *)
(* number of assumptions: it rewrites with all of them and transports every  *)
(* state fact to the new state. With the hundreds of live facts of a long    *)
(* region this dominates, so here the same step (with a memoized MAYCHANGE   *)
(* update) runs on a goal with only:                                         *)
(*                                                                           *)
(*   - the PC, SP and flag facts and the facts of the registers occurring    *)
(*     in the decoded instruction (W<n> counts as X<n>, D/S/H/B<n> as Q<n>); *)
(*   - the memory facts overlapping the range the instruction loads (from    *)
(*     the decoded instruction: LDR/LDP with an immediate offset; any other  *)
(*     load keeps every memory fact);                                        *)
(*   - the other state facts (code, MAYCHANGE), the nonoverlapping and       *)
(*     aligned facts, and the mul/umulh pairing abbreviations.               *)
(*                                                                           *)
(* The other state facts are transported to the new state afterwards: memory *)
(* facts by one generic frame theorem per step when nothing is stored, else  *)
(* by cached orthogonality lemmas per (fact, store) pair; register facts by  *)
(* cached lemmas read R (write c y t) = read R t; odd cases by               *)
(* STATE_UPDATE_RULE. Facts not mentioning the state are put back unchanged. *)
(* The transported facts enter the new goal as ASSUMEd theorems, one by one, *)
(* and their proofs are used (PROVE_HYP) in the justification only for the   *)
(* hypotheses that the rest of the proof actually used. (Assuming them as    *)
(* one conjunction would be slower: rewriting with a theorem computes the    *)
(* free variables of its hypotheses.)                                        *)
(*                                                                           *)
(* If a load leaves a loaded register without a fact (a load range that      *)
(* missed a fact), the step is redone with every memory fact kept.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Term constants (a backquote inside a function body is parsed on every     *)
(* call, so all of them are hoisted).                                        *)
(* ------------------------------------------------------------------------- *)

let comb4_read_gen = `read`;;
let comb4_read_poly = `read:(A,B)component->A->B`;;
let comb4_write_poly = `write:(A,B)component->B->A->A`;;
let comb4_mem_tm = `memory:(armstate,int64->byte)component`;;
let comb4_rdmem_tm =
  `read:(armstate,int64->byte)component->armstate->int64->byte`;;
let comb4_n0 = `0` and comb4_n8 = `8` and comb4_n16 = `16`;;
let comb4_val64_tm = `val:int64->num`;;
let comb4_word_tm =
  `word:num->int64` and comb4_wadd_tm = `word_add:int64->int64->int64`;;
let comb4_tv = `comb4_t:armstate`;;
let comb4_ty64 = `:(armstate,int64)component`
and comb4_ty128 = `:(armstate,int128)component`
and comb4_ty32 = `:(armstate,int32)component`;;
let comb4_always_regs = [`PC`; `SP`; `NF`; `ZF`; `CF`; `VF`];;

(* ------------------------------------------------------------------------- *)
(* Addresses and memory facts.                                               *)
(* ------------------------------------------------------------------------- *)

(* address terms: word_add b (word k) -> (b, k) *)
let rec comb4_dest_addr t =
  match t with
    Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),k)) when is_numeral k
      ->
      let b', k' = comb4_dest_addr b in b', (k' + dest_small_numeral k)
  | _ -> t, 0;;

let comb4_mk_addr (b, k) =
  if k = 0 then b else
  mk_comb(mk_comb(comb4_wadd_tm, b),
          mk_comb(comb4_word_tm, mk_small_numeral k));;

(* memory facts: read (memory :> bytesN A) s = t *)
let comb4_dest_memfact c =
  match c with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
      Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const(sz,_),a))),s)),t)
        ->
        Some (sz, a, s, t)
  | _ -> None;;

(* small numeral expressions such as 8 * 6 *)
let rec comb4_eval_num t =
  if is_numeral t then dest_small_numeral t else
  match t with
    Comb(Comb(Const("*",_),x),y) -> comb4_eval_num x * comb4_eval_num y
  | Comb(Comb(Const("+",_),x),y) -> comb4_eval_num x + comb4_eval_num y
  | _ -> dest_small_numeral(rhs(concl(NUM_REDUCE_CONV t)));;

(* the range of a memory fact: Some (base, offset, bytes, state) *)
let comb4_memfact_range c =
  match comb4_dest_memfact c with
    Some (sz, a, s, _) ->
      (try
         let a, n =
           if sz = "bytes" then let x, y = dest_pair a in
             x, comb4_eval_num y else
           a, (match sz with
                 "bytes64" -> 8 | "bytes128" -> 16 | "bytes32" -> 4
               | "bytes16" -> 2 | "bytes8" -> 1 | _ -> failwith "") in
         let b, k = comb4_dest_addr a in Some (b, k, n, s)
       with Failure _ -> None)
  | None -> None;;

(* non-state facts the step needs (code/stack nonoverlapping, SP alignment) *)
let comb4_nonstate_keep c =
  can (find_term (fun t -> match t with
      Const(("nonoverlapping_modulo" | "nonoverlapping" | "aligned"),_) -> true
    | _ -> false)) c;;

(* the mul/umulh pairing abbreviations word_zx (...) = mulhi_sN / mullo_sN   *)
(* of the step: ASSEMBLER_SIMPLIFY_TAC must see them so that the second      *)
(* instruction of a pair gets the first one's name                           *)
let comb4_is_mulabbrev c =
  match c with
    Comb(Comb(Const("=",_),_),Var(n,_)) ->
      String.length n > 6 &&
      (let p = String.sub n 0 6 in p = "mulhi_" || p = "mullo_")
  | _ -> false;;

let rec comb4_getwrites tm =
  match tm with
    Comb(Comb(Comb(Const("write",_),c),_),t) -> c :: comb4_getwrites t
  | _ -> [];;

let comb4_is_memcomp c =
  can (find_term (fun t -> match t with Const("memory",_) -> true | _ ->
                  false)) c;;

(* ------------------------------------------------------------------------- *)
(* The decoded instruction, its registers and its load range.                *)
(* ------------------------------------------------------------------------- *)

let comb4_instr_at (execth: thm * thm option array) ofs =
  match (snd execth).(ofs) with
    Some th -> rand(snd(dest_imp(snd(strip_forall(concl th)))))
  | None -> failwith "comb4_instr_at";;

(* the code offset of state s: read PC s = word (pc + n) or word pc *)
let comb4_pc_ofs asl s =
  let th = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("PC",_)),s')),_)
        ->
        s' = s
    | _ -> false) asl) in
  match rand(rhs(concl th)) with
    Comb(Comb(Const("+",_),_),n) -> dest_small_numeral n
  | _ -> 0;;

let comb4_is_comp_ty ty =
  match ty with
    Tyapp("component",[Tyapp("armstate",[]); _]) -> true
  | _ -> false;;

(* "X12" -> Some ('X', 12) *)
let comb4_regnum n =
  if String.length n < 2 then None else
  try Some (n.[0], int_of_string (String.sub n 1 (String.length n - 1)))
  with Failure _ -> None;;

(* the registers a register component stands for: W<n> also X<n>,            *)
(* D/S/H/B<n> also Q<n>                                                      *)
let comb4_reg_aliases c =
  match c with
    Const(n,_) ->
      (try match comb4_regnum n with
             Some ('W', k) -> [c; mk_const("X" ^ string_of_int k, [])]
           | Some (('D'|'S'|'H'|'B'), k) ->
             [c; mk_const("Q" ^ string_of_int k, [])]
           | _ -> [c]
       with Failure _ -> [c])
  | _ -> [c];;

(* the register components occurring in an instruction term *)
let comb4_ins_regs ins =
  let cs = find_terms (fun t -> match t with
      Const(_,ty) -> comb4_is_comp_ty ty | _ -> false) ins in
  setify (flat (map comb4_reg_aliases cs));;

(* Some R for a fact read R s = v with R a constant component *)
let comb4_regfact_comp c =
  match c with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),(Const(_,ty) as r)),_)),_)
      when comb4_is_comp_ty ty -> Some r
  | _ -> None;;

(* the value of register r in state s *)
let comb4_reg_value asl s r =
  rhs(concl(snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),r'),s')),_) ->
        r' = r && s' = s
    | _ -> false) asl)));;

let comb4_reg_bytes r =
  let ty = type_of r in
  if ty = comb4_ty64 then 8 else if ty = comb4_ty128 then 16
  else if ty = comb4_ty32 then 4 else failwith "comb4_reg_bytes";;

let comb4_imm_ofs t =
  match t with
    Comb(Const("iword",_),Comb(Const("int_of_num",_),n)) ->
      dest_small_numeral n
  | Comb(Const("iword",_),Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n))) ->
      - (dest_small_numeral n)
  | Comb(Const("word",_),n) when is_numeral n -> dest_small_numeral n
  | _ -> failwith "comb4_imm_ofs";;

type comb4_rng = Comb4_all | Comb4_none | Comb4_rng of term * int * int;;

(* the memory an instruction may load (base, offset, bytes), and the         *)
(* registers it loads                                                        *)
let comb4_load_range asl s ins =
  match strip_comb ins with
    Const("arm_LDR",_), [r; base; Comb(Const("Immediate_Offset",_),off)] ->
      (try let b, k = comb4_dest_addr (comb4_reg_value asl s base) in
           Comb4_rng (b, k + comb4_imm_ofs off, comb4_reg_bytes r), [r]
       with Failure _ -> Comb4_all, [])
  | Const("arm_LDP",_), [r1; r2; base;
                         Comb(Const("Immediate_Offset",_),off)] ->
      (try let b, k = comb4_dest_addr (comb4_reg_value asl s base) in
           Comb4_rng (b, k + comb4_imm_ofs off, 2 * comb4_reg_bytes r1), [r1;
               r2]
       with Failure _ -> Comb4_all, [])
  | Const(n,_), _ when String.length n >= 6 && String.sub n 0 6 = "arm_LD" ->
      Comb4_all, []
  | _ -> Comb4_none, [];;

(* ------------------------------------------------------------------------- *)
(* Memory transport without stores: from uth: write ... s = s' writing no    *)
(* memory component, |- !d. read (memory :> d) s' = read (memory :> d) s     *)
(* ------------------------------------------------------------------------- *)

let comb4_mem_frame =
  let rd = comb4_rdmem_tm and mem = comb4_mem_tm
  and d = `comb4_d:(int64->byte,A)component` in
  fun uth ->
    let utm, s' = dest_eq (concl uth) in
    let s = repeat rand utm in
    let th1 = AP_TERM (mk_comb(rd, mem)) (SYM uth) in
    let mth = TRANS th1
      (COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV ([],[]) (rand(concl th1))) in
    let lth = ISPECL [mem; d; s'] READ_COMPONENT_COMPOSE
    and rth = ISPECL [mem; d; s] READ_COMPONENT_COMPOSE in
    GEN d (TRANS lth
           (TRANS (AP_TERM (mk_icomb(comb4_read_gen, d)) mth) (SYM rth)));;

(* ------------------------------------------------------------------------- *)
(* Stores: read memory s' = write E1 y1 (... (read memory s)) once per step, *)
(* then per fact the orthogonality of its component with each Ei by cheap    *)
(* lemma instances (same base: numeric offsets; different bases: a           *)
(* nonoverlapping fact), cached.                                             *)
(* ------------------------------------------------------------------------- *)

let COMB4_READ_MEMORY_WRITE_SUB = prove
 (`!(d:(int64->byte,A)component) y (s:armstate).
     read memory (write (memory :> d) y s) = write d y (read memory s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC(LAND_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REFL_TAC);;

let COMB4_READ_WRITE_ORTH = prove
 (`!(c:(A,B)component) (d:(A,C)component) y s.
     orthogonal_components c d ==> read c (write d y s) = read c s`,
  SIMP_TAC[orthogonal_components]);;

let COMB4_ORTH_LIFTS = CONJUNCTS(prove
 (`(!(a:int64) (c:(int64->byte,A)component).
       orthogonal_components (bytes(a,8)) c
       ==> orthogonal_components (bytes64 a) c) /\
   (!(a:int64) (d:(int64->byte,A)component).
       orthogonal_components d (bytes(a,8))
       ==> orthogonal_components d (bytes64 a)) /\
   (!(a:int64) (c:(int64->byte,A)component).
       orthogonal_components (bytes(a,16)) c
       ==> orthogonal_components (bytes128 a) c) /\
   (!(a:int64) (d:(int64->byte,A)component).
       orthogonal_components d (bytes(a,16))
       ==> orthogonal_components d (bytes128 a))`,
  REWRITE_TAC[bytes128; bytes64; COMPONENT_COMPOSE_ASSOC] THEN
  REWRITE_TAC[ORTHOGONAL_COMPONENTS_SUB_LEFT;
              ORTHOGONAL_COMPONENTS_SUB_RIGHT]));;

let COMB4_ORTH_LT = prove
 (`!(b:int64) k1 n1 k2 n2.
     k1 + n1 <= k2 /\ k2 + n2 < 65536
     ==> orthogonal_components (bytes(word_add b (word k1),n1))
                               (bytes(word_add b (word k2),n2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; VAL_WORD_ADD; VAL_WORD;
              DIMINDEX_64] THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_MOD2] THEN
  SUBGOAL_THEN `k1 MOD 2 EXP 64 = k1 /\ k2 MOD 2 EXP 64 = k2`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_SIMPLE_BOTH THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let COMB4_ORTH_GT = prove
 (`!(b:int64) k1 n1 k2 n2.
     k2 + n2 <= k1 /\ k1 + n1 < 65536
     ==> orthogonal_components (bytes(word_add b (word k1),n1))
                               (bytes(word_add b (word k2),n2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; VAL_WORD_ADD; VAL_WORD;
              DIMINDEX_64] THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_MOD2] THEN
  SUBGOAL_THEN `k1 MOD 2 EXP 64 = k1 /\ k2 MOD 2 EXP 64 = k2`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_SIMPLE_BOTH THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let COMB4_ORTH_BYTES2 = prove
 (`!(b1:int64) (b2:int64) m1 m2 k1 n1 k2 n2.
     nonoverlapping_modulo (2 EXP 64) (val b1,m1) (val b2,m2) /\
     k1 + n1 <= m1 /\ k2 + n2 <= m2 /\ k1 < 65536 /\ k2 < 65536
     ==> orthogonal_components (bytes(word_add b1 (word k1),n1))
                               (bytes(word_add b2 (word k2),n2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; VAL_WORD_ADD; VAL_WORD;
              DIMINDEX_64] THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_MOD2] THEN
  SUBGOAL_THEN `k1 MOD 2 EXP 64 = k1 /\ k2 MOD 2 EXP 64 = k2`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`val(b1:int64)`; `m1:num`; `val(b2:int64)`;
                        `m2:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ASM_ARITH_TAC);;

(* the same with a nonoverlapping fact whose addresses are b_i or            *)
(* word_add b_i (word o_i) (e.g. the NEON pool: (tables + 49152, 112))       *)
let COMB4_ORTH_BYTES2O = prove
 (`!(a1:int64) (a2:int64) (b1:int64) (b2:int64) o1 o2 m1 m2 k1 n1 k2 n2.
     nonoverlapping_modulo (2 EXP 64) (val a1,m1) (val a2,m2) /\
     a1 = word_add b1 (word o1) /\ a2 = word_add b2 (word o2) /\
     o1 <= k1 /\ k1 + n1 <= o1 + m1 /\ o2 <= k2 /\ k2 + n2 <= o2 + m2 /\
     k1 < 65536 /\ k2 < 65536
     ==> orthogonal_components (bytes(word_add b1 (word k1),n1))
                               (bytes(word_add b2 (word k2),n2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC
    (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `word_add b1 (word k1):int64 =
    word_add (word_add b1 (word o1)) (word (k1 - o1)) /\
    word_add b2 (word k2):int64 =
      word_add (word_add b2 (word o2)) (word (k2 - o2))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC COMB4_ORTH_BYTES2 THEN
    MAP_EVERY EXISTS_TAC [`m1:num`; `m2:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* the lemma bodies with their variables, for INST (much cheaper than SPECL) *)
let comb4_orth_lt =
  SPEC_ALL COMB4_ORTH_LT and comb4_orth_gt = SPEC_ALL COMB4_ORTH_GT
and comb4_orth_b2 = SPEC_ALL COMB4_ORTH_BYTES2
and comb4_orth_b2o = SPEC_ALL COMB4_ORTH_BYTES2O;;
let [comb4v_b; comb4v_k1; comb4v_n1; comb4v_k2; comb4v_n2] =
  [`b:int64`; `k1:num`; `n1:num`; `k2:num`; `n2:num`];;
let [comb4v_b1; comb4v_b2; comb4v_m1; comb4v_m2] =
  [`b1:int64`; `b2:int64`; `m1:num`; `m2:num`];;
let [comb4v_a1; comb4v_a2; comb4v_o1; comb4v_o2] =
  [`a1:int64`; `a2:int64`; `o1:num`; `o2:num`];;

(* a memory sub-component: (kind, address, size term, size) *)
let comb4_dest_memcomp d =
  match d with
    Comb(Const("bytes64",_),a) -> "64", a, comb4_n8, 8
  | Comb(Const("bytes128",_),a) -> "128", a, comb4_n16, 16
  | Comb(Const("bytes",_),p) ->
      let a, n = dest_pair p in "b", a, n, comb4_eval_num n
  | _ -> failwith "comb4_dest_memcomp";;

let comb4_nonov_facts = ref ([] : thm list);;

(* the nonoverlapping facts for bases (b1, b2), either way round, as         *)
(* (fact, a1, o1, m1, a2, o2, m2): the fact is nonoverlapping (a1,m1)        *)
(* (a2,m2) with a_i = b_i (o_i = 0) or a_i = word_add b_i (word o_i)         *)
let comb4_nonov_cands b1 b2 =
  let dest c = match c with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),
            Comb(Comb(Const(",",_),Comb(Const("val",_),x)),m)),
           Comb(Comb(Const(",",_),Comb(Const("val",_),y)),n)) -> x, m, y, n
    | _ -> failwith "" in
  let ok b a =
    let b', off = comb4_dest_addr a in b' = b && comb4_mk_addr (b', off) = a in
  let get th = let x, m, y, n = dest(concl th) in
    th, x, snd(comb4_dest_addr x), m, y, snd(comb4_dest_addr y), n in
  let fwd = filter (fun th -> try let x,_,y,_ = dest(concl th) in
                    ok b1 x && ok b2 y
                              with Failure _ -> false) !comb4_nonov_facts
  and bwd = filter (fun th -> try let x,_,y,_ = dest(concl th) in
                    ok b2 x && ok b1 y
                              with Failure _ -> false) !comb4_nonov_facts in
  map get fwd @ map (get o ONCE_REWRITE_RULE[NONOVERLAPPING_MODULO_SYM]) bwd;;

(* the signature of the nonoverlapping facts the cache below was made with *)
let comb4_nonov_sig = ref ([] : term list);;

(* cache of orthogonality theorems (they do not mention the state) *)
let comb4_orth_cache = (Hashtbl.create 20000 : (string, thm) Hashtbl.t);;

let comb4_orth_key d e =
  let kd, ad, nd, _ =
    comb4_dest_memcomp d and ke, ae, ne, _ = comb4_dest_memcomp e in
  let (bd, kd0) = comb4_dest_addr ad and (be, ke0) = comb4_dest_addr ae in
  let nm t = if is_var t then fst(dest_var t) else string_of_term t in
  let rec sz t =
    if is_numeral t then string_of_int(dest_small_numeral t) else
    match t with
      Comb(Comb(Const("*",_),x),y) -> sz x ^ "*" ^ sz y
    | _ -> string_of_term t in
  String.concat "|" [kd; nm bd; string_of_int kd0; sz nd;
                     ke; nm be; string_of_int ke0; sz ne];;

(* orthogonal_components D E for memory sub-components *)
let comb4_orth_rule_raw d e =
  let kd, ad, ndt, nd =
    comb4_dest_memcomp d and ke, ae, net, ne = comb4_dest_memcomp e in
  let (bd, kd0) = comb4_dest_addr ad and (be, ke0) = comb4_dest_addr ae in
  if comb4_mk_addr (bd, kd0) <> ad || comb4_mk_addr (be, ke0) <> ae then
    failwith "comb4_orth_rule: address form" else
  let nk = mk_small_numeral in
  let base =
    if bd = be then
      let lem = if kd0 + nd <= ke0 then comb4_orth_lt
                else if ke0 + ne <= kd0 then comb4_orth_gt
                else failwith "comb4_orth_rule: overlap" in
      let th = INST [bd, comb4v_b; nk kd0, comb4v_k1; ndt, comb4v_n1;
                     nk ke0, comb4v_k2; net, comb4v_n2] lem in
      MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))))
    else
      let one (nth, a1, o1, m1, a2, o2, m2) =
        if o1 = 0 && o2 = 0 then
          let th = INST [bd, comb4v_b1; be, comb4v_b2; m1, comb4v_m1;
                         m2, comb4v_m2;
                         nk kd0, comb4v_k1; ndt, comb4v_n1; nk ke0, comb4v_k2;
                           net, comb4v_n2]
                        comb4_orth_b2 in
          let side = rand(lhand(concl th)) in
          MP th (CONJ nth (EQT_ELIM(NUM_REDUCE_CONV side)))
        else
          let th = INST [a1, comb4v_a1; a2, comb4v_a2; bd, comb4v_b1;
                         be, comb4v_b2;
                         nk o1, comb4v_o1; nk o2, comb4v_o2; m1, comb4v_m1;
                           m2, comb4v_m2;
                         nk kd0, comb4v_k1; ndt, comb4v_n1; nk ke0, comb4v_k2;
                           net, comb4v_n2]
                        comb4_orth_b2o in
          let eq b a off =
            if off = 0 then SYM(ISPEC b (CONJUNCT1 WORD_ADD_0)) else REFL a in
          let arith = rand(rand(rand(lhand(concl th)))) in
          MP th (CONJ nth (CONJ (eq bd a1 o1)
                   (CONJ (eq be a2 o2) (EQT_ELIM(NUM_REDUCE_CONV arith))))) in
      tryfind one (comb4_nonov_cands bd be) in
  let base = if kd0 = 0 || ke0 = 0 then
      CONV_RULE (ONCE_DEPTH_CONV (REWR_CONV (CONJUNCT1 WORD_ADD_0))) base
    else base in
  let th1 = match kd with
      "64" -> MATCH_MP (el 0 COMB4_ORTH_LIFTS) base
    | "128" -> MATCH_MP (el 2 COMB4_ORTH_LIFTS) base
    | _ -> base in
  match ke with
    "64" -> MATCH_MP (el 1 COMB4_ORTH_LIFTS) th1
  | "128" -> MATCH_MP (el 3 COMB4_ORTH_LIFTS) th1
  | _ -> th1;;

let comb4_orth_rule d e =
  let key = comb4_orth_key d e in
  try Hashtbl.find comb4_orth_cache key with Not_found ->
    let th = comb4_orth_rule_raw d e in
    Hashtbl.add comb4_orth_cache key th; th;;

(* uth: write c1 y1 (... s) = s'  |->
     read memory s' = write E1 y1 (... (read memory s)) *)
let comb4_mem_store_frame =
  let rd = comb4_rdmem_tm and mem = comb4_mem_tm in
  let rec walk tm =
    match tm with
      Comb(Comb(Const("read",_),_),Comb(Comb(Comb(Const("write",_),c),y),t)) ->
        (match c with
           Comb(Comb(Const(":>",_),Const("memory",_)),d) ->
             let th = ISPECL [d; y; t] COMB4_READ_MEMORY_WRITE_SUB in
             CONV_RULE (RAND_CONV (RAND_CONV walk)) th
         | _ ->
             let th = COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV tm in
             CONV_RULE (RAND_CONV walk) th)
    | _ -> REFL tm in
  fun uth ->
    let th0 = AP_TERM (mk_comb(rd, mem)) (SYM uth) in
    TRANS th0 (walk (rand(concl th0)));;

(* transport th: read (memory :> D) s = t over the store frame mth *)
let comb4_row_conv = PART_MATCH (lhand o rand) COMB4_READ_WRITE_ORTH;;

let comb4_store_transport mth th =
  let c = concl th in
  let dd = rand(lhand(lhand c)) and s = rand(lhand c) in
  let s' = rand(lhand(concl mth)) in
  let l1 = ISPECL [comb4_mem_tm; dd; s'] READ_COMPONENT_COMPOSE in
  let l2 = AP_TERM (mk_icomb(comb4_read_gen, dd)) mth in
  let rec peel tm =
    match tm with
      Comb(Comb(Const("read",_),_),Comb(Comb(Comb(Const("write",_),e),_),_)) ->
        let th1 = MP (comb4_row_conv tm) (comb4_orth_rule dd e) in
        TRANS th1 (peel (rand(concl th1)))
    | _ -> REFL tm in
  let l3 = peel (rand(concl l2)) in
  let l4 = SYM(ISPECL [comb4_mem_tm; dd; s] READ_COMPONENT_COMPOSE) in
  TRANS l1 (TRANS l2 (TRANS l3 (TRANS l4 th)));;

(* ------------------------------------------------------------------------- *)
(* Register transport: |- read R (write c y t) = read R t, cached by         *)
(* register and written component (memory writes by sub-component kind).     *)
(* ------------------------------------------------------------------------- *)

let comb4_rw_cache = (Hashtbl.create 4096 : (string, thm) Hashtbl.t);;

let comb4_rw_lemma r c =
  let rn = fst(dest_const r) in
  let key, cg, inst = match c with
      Comb(Comb(Const(":>",_),Const("memory",_)),d) ->
        let dv = mk_var("comb4_d", type_of d) in
        let kind = match d with
            Comb(Const(k,_),_) -> k
          | _ -> string_of_type (type_of d) in
        rn ^ "|memory|" ^ kind, mk_comb(rator c, dv), [d, dv]
    | Const(n,_) -> rn ^ "|" ^ n, c, []
    | _ -> failwith "comb4_rw_lemma: component" in
  let gth =
    try Hashtbl.find comb4_rw_cache key with Not_found ->
      let ty = hd(tl(snd(dest_type(type_of cg)))) in
      let y = mk_var("comb4_y", ty) in
      let lhs = mk_icomb(mk_icomb(comb4_read_poly, r),
                  mk_icomb(mk_icomb(mk_icomb(comb4_write_poly, cg), y),
                           comb4_tv)) in
      let th = COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV lhs in
      if rhs(concl th) <> mk_icomb(mk_icomb(comb4_read_poly, r), comb4_tv)
      then failwith ("comb4_rw_lemma: " ^ key) else
      (Hashtbl.add comb4_rw_cache key th; th) in
  INST inst gth;;

(* |- read R s' = read R s from uth: write c1 y1 (... s) = s' *)
let comb4_reg_frame r uth =
  let l = mk_icomb(comb4_read_poly, r) in
  let th0 = SYM(AP_TERM l uth) in
  let rec peel tm =
    match tm with
      Comb(Comb(Const("read",_),_),Comb(Comb(Comb(Const("write",_),c),y),t)) ->
        let th1 =
          try let gth = comb4_rw_lemma r c in
              INST [y, mk_var("comb4_y", type_of y); t, comb4_tv] gth
          with Failure _ -> COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV tm in
        if rand(concl th1) <> mk_comb(rator tm, t) then failwith
          "comb4_reg_frame" else
        TRANS th1 (peel (rand(concl th1)))
    | _ -> REFL tm in
  TRANS th0 (peel (rand(concl th0)));;

(* ------------------------------------------------------------------------- *)
(* MAYCHANGE update. The MAYCHANGE assumption is kept equal to the frame F   *)
(* of the goal's postcondition (COMB4_COMPACT_MAYCHANGE_TAC makes it so at   *)
(* the start of a region): a write to a component of F is absorbed by a      *)
(* cached |- F ,, MAYCHANGE [c] = F, a write to a component only contained   *)
(* in F (a store into a bytes(...) region of F) by a cached                  *)
(* |- MAYCHANGE [c] subsumed F and |- F ,, F = F, all computed once per      *)
(* frame (and component). So the assumption stays F and no compaction is     *)
(* needed. Writes outside F, or any write while the assumption is not F,     *)
(* take the generic path (absorb if literally present, else append).         *)
(* ------------------------------------------------------------------------- *)

let COMB4_SUBSUMED_STEP = prove
 (`!(R:A->A->bool) C s0 s1.
     R ,, R = R /\ C subsumed R /\ (R ,, C) s0 s1 ==> R s0 s1`,
  REWRITE_TAC[FUN_EQ_THM; seq; subsumed] THEN MESON_TAC[]);;

let comb4_absorb_cache = (Hashtbl.create 4096 : (term, thm) Hashtbl.t);;

(* the frame the per-component table is for, its idempotence theorem, and    *)
(* per component c: absorbed (|- F ,, MAYCHANGE [c] = F), subsumed           *)
(* (|- MAYCHANGE [c] subsumed F) or neither                                  *)
type comb4_mc = Comb4_mceq of thm | Comb4_mcsub of thm | Comb4_mcnone;;
let comb4_seq_tm = `(,,):(A->A->bool)->(A->A->bool)->(A->A->bool)`;;
let comb4_subsumed_tm = `(subsumed):(A->A->bool)->(A->A->bool)->bool`;;
let comb4_true_tm = `T`;;
let comb4_mc_frame = ref comb4_true_tm;;
let comb4_mc_frame_on = ref true;;     (* false: always the generic path *)
let comb4_mc_idem = ref TRUTH;;
let comb4_mc_tbl = (Hashtbl.create 1024 : (term, comb4_mc) Hashtbl.t);;
(* counts: absorbed, subsumed, generic path, new subsumption proofs *)
let comb4_mc_stats = [|0; 0; 0; 0|];;

(* the frame of a goal eventually arm (\s'. ... /\ F s0 s' /\ ...) sn *)
let comb4_goal_frame w =
  try let post = rand(rator w) in
      let _, bod = dest_abs post in
      Some(rator(rator(find maychange_term (conjuncts bod))))
  with Failure _ -> None;;

let comb4_mc_set_frame f =
  if f == !comb4_mc_frame || f = !comb4_mc_frame then () else begin
    let ff = mk_icomb(mk_icomb(comb4_seq_tm, f), f) in
    comb4_mc_idem := prove(mk_eq(ff, f), MAYCHANGE_IDEMPOT_TAC);
    Hashtbl.clear comb4_mc_tbl;
    comb4_mc_frame := f
  end;;

let COMB4_MAYCHANGE_UPDATE_RULE =
  let JUSTADD_CONV =
    GEN_REWRITE_CONV I [MAYCHANGE_LID] ORELSEC
    GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM SEQ_ASSOC] in
  let ABSORB_RAW tm =
    match tm with
      Comb(Comb(Const(",,",_) as cop,ltm),rtm) ->
          let lth = MAYCHANGE_CANON_CONV ltm
          and rth = MAYCHANGE_CANON_CONV rtm in
          let tm' = mk_comb(mk_comb(cop,rand(concl lth)),rand(concl rth)) in
          let n,eth = ASSIGNS_MOVE_BACK_CONV ASSIGNS_IDEMPOT_CONV tm' in
          if n <> 1 then JUSTADD_CONV tm else
          let th' = MK_COMB(AP_TERM cop lth,rth) in
          TRANS (TRANS th' eth) (SYM lth)
    | _ -> failwith "COMB4_MAYCHANGE_UPDATE_RULE" in
  let ABSORB tm =
    try Hashtbl.find comb4_absorb_cache tm with Not_found ->
      let th = ABSORB_RAW tm in Hashtbl.add comb4_absorb_cache tm th; th in
  (* rel = F ,, MAYCHANGE [c] for the current frame F *)
  let entry rel =
    let c = rand rel in
    try Hashtbl.find comb4_mc_tbl c with Not_found ->
      let e =
        try let th = ABSORB_RAW rel in
            if rand(concl th) = lhand rel then Comb4_mceq th else failwith
              "add"
        with Failure _ ->
        try comb4_mc_stats.(3) <- comb4_mc_stats.(3) + 1;
            Comb4_mcsub(prove(mk_icomb(mk_icomb(comb4_subsumed_tm, c), lhand
                                       rel),
                          SUBSUMED_MAYCHANGE_TAC))
        with Failure _ -> Comb4_mcnone in
      Hashtbl.add comb4_mc_tbl c e; e in
  let OLD th2 = CONV_RULE(RATOR_CONV(RATOR_CONV ABSORB)) th2 in
  let rec BASIC tm th =
    match tm with
      Comb(Comb(Comb(Const("write",_),c),y),s) ->
         let th1 = BASIC s th in
         let th2 = ISPECL [c;y] (MATCH_MP MAYCHANGE_WRITE th1) in
         let rel = rator(rator(concl th2)) in
         let r = lhand rel in
         if r == !comb4_mc_frame || r = !comb4_mc_frame then
           (match entry rel with
              Comb4_mceq eth ->
                comb4_mc_stats.(0) <- comb4_mc_stats.(0) + 1;
                let s0 = rand(rator(concl th2)) and s1 = rand(concl th2) in
                EQ_MP (AP_THM (AP_THM eth s0) s1) th2
            | Comb4_mcsub sth ->
                comb4_mc_stats.(1) <- comb4_mc_stats.(1) + 1;
                let s0 = rand(rator(concl th2)) and s1 = rand(concl th2) in
                MP (ISPECL [r; rand rel; s0; s1] COMB4_SUBSUMED_STEP)
                   (CONJ !comb4_mc_idem (CONJ sth th2))
            | Comb4_mcnone -> comb4_mc_stats.(2) <- comb4_mc_stats.(2) + 1;
              OLD th2)
         else OLD th2
    | _ -> th in
  fun uth th ->
    let th' = BASIC (lhand(concl uth)) th in
    EQ_MP (AP_TERM (rator(concl th')) uth) th';;

let COMB4_MAYCHANGE_STATE_UPDATE_TAC =
  DISCH_THEN(fun uth ->
    MP_TAC uth THEN
    FIRST_X_ASSUM(ASSUME_TAC o COMB4_MAYCHANGE_UPDATE_RULE uth o
           check(maychange_term o concl)));;

(* the standard step (GEN_STEP_TAC with ARM_BASIC_STEP_TAC, without          *)
(* printing) with the memoized MAYCHANGE update; the state update theorem is *)
(* saved in comb4_last_uth                                                   *)
let comb4_last_uth = ref TRUTH;;

let COMB4_RAW_STEP_TAC (mc_length_th, decode_ths) sname : tactic =
  ARM_BASIC_STEP_TAC decode_ths sname None THEN
  NONSELFMODIFYING_STATE_UPDATE_TAC
    (MATCH_MP aligned_bytes_loaded_update mc_length_th) THEN
  ASSUMPTION_STATE_UPDATE_TAC THEN
  COMB4_MAYCHANGE_STATE_UPDATE_TAC THEN
  DISCH_THEN(fun th ->
    comb4_last_uth := th;
    let thl = STATE_UPDATE_NEW_RULE th in
    if thl = [] then ALL_TAC else
    MP_TAC(end_itlist CONJ thl) THEN
    ASSEMBLER_SIMPLIFY_TAC THEN STRIP_TAC) THEN
  DISCARD_OLDSTATE_TAC sname THEN CLARIFY_TAC;;

(* ------------------------------------------------------------------------- *)
(* The focused step.                                                         *)
(* ------------------------------------------------------------------------- *)

(* a cheap structural hash of terms *)
let rec comb4_fhash t =
  match t with
    Var(n,_) -> Hashtbl.hash n
  | Const(n,_) -> Hashtbl.hash n + 7
  | Comb(f,x) -> (comb4_fhash f * 31 + comb4_fhash x) land 0x3FFFFFFF
  | Abs(_,b) -> (comb4_fhash b * 17 + 5) land 0x3FFFFFFF;;

(* statistics: steps, kept, hidden, transported by the slow path, redone *)
let comb4_step_stats = ref (0, 0, 0, 0, 0);;

let COMB4_STEP_TAC execth n : tactic = fun ((asl, w) as gl) ->
  (if !comb4_mc_frame_on then
     match comb4_goal_frame w with Some f -> comb4_mc_set_frame f | None -> ()
   else comb4_mc_frame := comb4_true_tm);
  let s = rand w in
  let sname = "s" ^ string_of_int n in
  let ins = comb4_instr_at execth (comb4_pc_ofs asl s) in
  let regs = comb4_always_regs @ comb4_ins_regs ins in
  let rng0, loaded = comb4_load_range asl s ins in
  let attempt rng =
    let keep (_, th) =
      let c = concl th in
      match comb4_memfact_range c with
        Some (b, k, sz, s') when s' = s ->
          (match rng with
             Comb4_all -> true
           | Comb4_none -> false
           | Comb4_rng (b0, k0, sz0) -> b = b0 && k < k0 + sz0 && k0 < k + sz)
      | _ ->
        (match comb4_regfact_comp c with
           Some r -> mem r regs
         | None -> vfree_in s c || comb4_nonstate_keep c || comb4_is_mulabbrev
           c) in
    let kept, hidden = partition keep asl in
    let m, gls, j = COMB4_RAW_STEP_TAC execth sname (kept, w) in
    kept, hidden, m, gls, j in
  let loads_ok gls =
    match gls with
      [asl1, _] ->
        forall (fun r ->
            let rs = comb4_reg_aliases r in
            exists (fun (_, th) -> match comb4_regfact_comp (concl th) with
                        Some r' -> mem r' rs | None -> false) asl1) loaded
    | _ -> true in
  let (kept, hidden, m, gls, j), redo =
    let res = attempt rng0 in
    let _, _, _, gls0, _ = res in
    match rng0 with
      Comb4_rng _ when not (loads_ok gls0) -> attempt Comb4_all, 1
    | _ -> res, 0 in
  match gls with
    [asl1, w1] ->
      let uth = !comb4_last_uth in
      let writes = comb4_getwrites (lhand(concl uth)) in
      let memw = exists comb4_is_memcomp writes in
      let fr = if memw then None else Some (comb4_mem_frame uth) in
      (* the frame instantiated per value type (int64, int128, num) *)
      let frtys = ref [] in
      let frame_at d =
        match fr with
          None -> failwith "frame_at"
        | Some gth ->
            let ty = hd(tl(snd(dest_type(type_of d)))) in
            let gty = try assoc ty !frtys with Failure _ ->
              let g = INST_TYPE [ty, aty] gth in
                (frtys := (ty, g) :: !frtys; g) in
            SPEC d gty in
      let sfr = if memw then
        (try Some (comb4_mem_store_frame uth) with Failure _ -> None)
                else None in
      let nf = filter (fun th ->
                       comb4_nonstate_keep (concl th)) (map snd kept) in
      let sg = map concl nf in
      if not (List.length sg = List.length !comb4_nonov_sig &&
              List.for_all2 (fun a b ->
                             a == b || a = b) sg !comb4_nonov_sig) then
        (Hashtbl.clear comb4_orth_cache; comb4_nonov_sig := sg);
      comb4_nonov_facts := nf;
      let ctx = lazy
        (let thn = filter (fun th ->
                           not (vfree_in s (concl th))) (map snd kept) in
         NONOVERLAPPING_DRIVERS thn, FILTER_CANONIZE_ASSUMPTIONS thn) in
      let slow = ref 0 in
      let transport th =
        let c = concl th in
        match comb4_regfact_comp c with
          Some r ->
            if mem r writes then failwith "written" else
            (try TRANS (comb4_reg_frame r uth) th with Failure _ ->
               (incr slow; STATE_UPDATE_RULE (Lazy.force ctx) uth th))
        | None ->
          match fr, comb4_dest_memfact c with
            Some _, Some _ -> TRANS (frame_at (rand(lhand(lhand c)))) th
          | _ ->
             (match sfr with
                Some mth -> (try comb4_store_transport mth th with Failure _ ->
                               (incr slow;
                                STATE_UPDATE_RULE (Lazy.force ctx) uth th))
              | None -> (incr slow;
                         STATE_UPDATE_RULE (Lazy.force ctx) uth th)) in
      (* the hidden facts in order: Some (l, th) unchanged, None moved (the  *)
      (* facts that cannot be transported are dropped by mapfilter)          *)
      let moved = ref [] in
      let slots = mapfilter (fun (l, th) ->
          if not (vfree_in s (concl th)) then Some (l, th) else
          let th' = transport th in
          moved := (l, th') :: !moved; None) hidden in
      let moved = rev !moved in
      let nm = length moved in
      let newths = map (fun (_, p) -> ASSUME(concl p)) moved in
      let rec fill sl ms ths =
        match sl with
          [] -> []
        | Some x :: r -> x :: fill r ms ths
        | None :: r -> (match ms, ths with
                          (l, _) :: ms', th :: ths' ->
                            (l, th) :: fill r ms' ths'
                        | _ -> failwith "COMB4_STEP_TAC: fill") in
      let hidden1 = fill slots moved newths in
      let (a1, a2, a3, a4, a5) = !comb4_step_stats in
      comb4_step_stats :=
        (a1 + 1, a2 + length kept, a3 + length hidden, a4 + !slow,
                        a5 + redo);
      (* PROVE_HYP only for the moved facts among the hypotheses (a hash     *)
      (* filter first when the products are big)                             *)
      let just i ths =
        match ths with
          [th] ->
            let hs = hyp th in
            let th' =
              if nm * length hs < 4000 then itlist
                (PROVE_HYP o snd) moved th else
              let tbl = Hashtbl.create (2 * length hs + 1) in
              List.iter (fun h -> Hashtbl.replace tbl (comb4_fhash h) ()) hs;
              itlist (fun (_, p) th ->
                  if Hashtbl.mem tbl
                    (comb4_fhash (concl p)) then PROVE_HYP p th else th)
                moved th in
            j i [th']
        | _ -> failwith "COMB4_STEP_TAC: justification" in
      m, [asl1 @ hidden1, w1], just
  | _ -> failwith "COMB4_STEP_TAC: step gave not one subgoal";;

(* ========================================================================= *)
(* The region driver: symbolic execution of a straight-line region of        *)
(* p384_jscalarmulbase_alt (thousands of instructions) as a sequence of      *)
(* nodes, each node the code of one field operation mod p_384, the           *)
(* instructions of different nodes interleaved by the scheduler.             *)
(*                                                                           *)
(* A node is a G node (scalar code: sub, add, half, nadd, mul, sqr, red12,   *)
(* red13, gdot) or an N node (NEON code computing the products of a pair of  *)
(* lanes into a product buffer). The region data (comb4_region,              *)
(* generated from the annotated assembly) gives the node and the node's      *)
(* local instruction index of every global step; per node its operation,     *)
(* its operands (srcs) and results (dsts) with their memory locations,       *)
(* its instructions, and the memory words that are dead after its            *)
(* completion; and the region's inputs and outputs.                          *)
(*                                                                           *)
(* Between nodes, a live field element v at address A (48 bytes) is held in  *)
(* the form                                                                  *)
(*                                                                           *)
(*     read (memory :> bytes64 A_k) s = w_k   (k = 0..5, A_k = A + 8 * k)    *)
(*     bignum_of_wordlist [w_0; ...; w_5] = v      (the value equation)      *)
(*     v < p_384   (v <= p_384 for nadd results)  (the bound)                *)
(*     &v = p384_comb_<op> (&a) (&b) ...           (the node fact)           *)
(*                                                                           *)
(* with variables w_k and v (the node fact for G results only). A region     *)
(* input stays one fact read (memory :> bytes(A,8 * 6)) s = v until the      *)
(* first node that reads it starts (lazy digitization); product buffers are  *)
(* bytes64 facts of the buffer words with one equation                       *)
(* bignum_of_wordlist [p_0; ...] = a * b (+ c * d).                          *)
(*                                                                           *)
(* Each kind of node registers a stepping mode (how to step its local        *)
(* instruction i, which is global step n) and a hook (run after local        *)
(* instruction i; before the first instruction with i = -1, to capture the   *)
(* inputs; the hook of the last instruction is the completion, which leaves  *)
(* the facts above for the results). COMB4_REGION_TAC steps global steps     *)
(* a..b with the registered modes and hooks, digitizes the region inputs     *)
(* lazily, and after each completion drops the memory facts and value        *)
(* equations of the dead words and packs the live slots of the node that are *)
(* not needed soon (see Packing).                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Region data.                                                              *)
(* ------------------------------------------------------------------------- *)

type comb4_node = {
  comb4n_region : string;
  comb4n_idx : int;
  comb4n_kind : string;
  comb4n_opc : string;
  comb4n_lane : string;
  comb4n_dsts : string list;
  comb4n_srcs : string list;
  comb4n_locs : (string * (string * int)) list;
  comb4n_steps : int array;
  comb4n_insns : string array };;

type comb4_region = {
  comb4r_name : string;
  comb4r_pc : int;
  comb4r_n : int;
  comb4r_nodes : comb4_node array;
  comb4r_index : (int * int) list;  (* node idx -> position in comb4r_nodes *)
  comb4r_step : (int * int) array;     (* step n at n-1 -> (node idx, local) *)
  comb4r_kill : (int * (string * int * int * int) list) list;
  comb4r_inputs : (string * (string * int)) list;
  comb4r_outputs : (string * (string * int)) list };;

let comb4_mk_region name pc n nodes steps kills inputs outputs =
  let mk (idx, kind, opc, lane, dsts, srcs, locs, st, ins) =
    { comb4n_region = name; comb4n_idx = idx; comb4n_kind = kind;
      comb4n_opc = opc;
      comb4n_lane = lane; comb4n_dsts = dsts; comb4n_srcs = srcs;
        comb4n_locs = locs;
      comb4n_steps = Array.of_list st; comb4n_insns = Array.of_list ins } in
  let nds = Array.of_list (map mk nodes) in
  let index =
    map (fun i -> nds.(i).comb4n_idx, i) (0--(Array.length nds - 1)) in
  let stp = Array.make n (-1, -1) in
  Array.iter (fun nd ->
      Array.iteri (fun i s ->
                   stp.(s - 1) <- (nd.comb4n_idx, i)) nd.comb4n_steps) nds;
  if length steps <> n then failwith "comb4_mk_region: step count" else
  { comb4r_name = name; comb4r_pc = pc; comb4r_n = n; comb4r_nodes = nds;
    comb4r_index = index;
    comb4r_step = stp; comb4r_kill = kills; comb4r_inputs = inputs;
    comb4r_outputs = outputs };;

let comb4_node (r:comb4_region) k = r.comb4r_nodes.(assoc k r.comb4r_index);;

let comb4_loc (nd:comb4_node) nm = assoc nm nd.comb4n_locs;;

let comb4_mnemonic s =
  try String.sub s 0 (String.index s ' ') with Not_found -> s;;

(* operand registers of an instruction text, e.g. "adds x1, x1, x2" *)
let comb4_operands s =
  let s = try let i = String.index s ' ' in
              String.sub s (i + 1) (String.length s - i - 1)
          with Not_found -> "" in
  map (fun x -> String.trim x) (String.split_on_char ',' s);;

let comb4_sp_tm = `SP`;;

let comb4_xreg_tm r =
  let r = String.lowercase_ascii r in
  if r = "sp" then Some comb4_sp_tm else
  if String.length r >= 2 && r.[0] = 'x' then
    (try let k = int_of_string (String.sub r 1 (String.length r - 1)) in
         Some (mk_const("X" ^ string_of_int k, []))
     with Failure _ -> None)
  else None;;

(* ------------------------------------------------------------------------- *)
(* Term utilities.                                                           *)
(* ------------------------------------------------------------------------- *)

let comb4_has_read tm =
  can (find_term (fun t -> match t with Const("read",_) -> true | _ ->
                  false)) tm;;

let FILTER_ASSUM_TAC p : tactic =
  fun (asl,w) -> ALL_TAC (filter (p o snd) asl, w);;

let comb4_state ((asl,w):goal) = rand w;;

(* comb4_dest_addr, comb4_mk_addr and comb4_dest_memfact are defined with
   the step *)

let comb4_read64_tm = `read:((armstate,int64)component)->armstate->int64`;;

let comb4_regval ((asl,w) as gl:goal) reg =
  let s = comb4_state gl in
  let r = match comb4_xreg_tm reg with Some r -> r
          | None -> failwith ("comb4_regval: " ^ reg) in
  let pat = mk_comb(mk_comb(comb4_read64_tm, r), s) in
  rhs(concl(snd(find (fun (_,th) -> let c = concl th in
                      is_eq c && lhs c = pat) asl)));;

(* (base register, offset) -> (base term, offset) in the current state *)
let comb4_addr gl (reg, off) =
  let b, k = comb4_dest_addr (comb4_regval gl reg) in (b, (k + off));;

(* all bytes64 facts of the current state, by (base, offset) *)
let comb4_mem64_table ((asl,w) as gl:goal) =
  let s = comb4_state gl in
  mapfilter (fun (_,th) ->
      match comb4_dest_memfact (concl th) with
        Some ("bytes64", a, s', t) when s' = s -> comb4_dest_addr a, (t, th)
      | _ -> failwith "") asl;;

let comb4_mem_words gl (b, k) n =
  let tab = comb4_mem64_table gl in
  map (fun j -> try fst(assoc (b, k + 8 * j) tab)
                with Failure _ -> failwith
                  (Printf.sprintf "comb4_mem_words: no bytes64 fact at %s + %d"
                     (string_of_term b) (k + 8 * j))) (0--(n-1));;

let comb4_mem_words_stride gl (b, k) n sd =
  let tab = comb4_mem64_table gl in
  map (fun j -> try fst(assoc (b, k + sd * j) tab)
                with Failure _ -> failwith
                  (Printf.sprintf "comb4_mem_words: no bytes64 fact at %s + %d"
                     (string_of_term b) (k + sd * j))) (0--(n-1));;

let comb4_bow_tm = `bignum_of_wordlist`;;

let comb4_is_value_eq c =
  is_eq c &&
  (match lhs c with Comb(Const("bignum_of_wordlist",_),_) -> true | _ ->
   false);;

(* the value equation bignum_of_wordlist ws = v *)
let comb4_int64_ty = `:int64`;;

let comb4_value ((asl,w):goal) ws =
  let l = mk_comb(comb4_bow_tm, mk_list(ws, comb4_int64_ty)) in
  let th = snd(find (fun (_,th) -> let c = concl th in
                     is_eq c && lhs c = l) asl) in
  rand(concl th), th;;

let comb4_lt_tm = `(<):num->num->bool` and comb4_le_tm = `(<=):num->num->bool`
and comb4_p384_tm = `p_384`;;

let comb4_bound ((asl,w):goal) v =
  let p1 = mk_binop comb4_lt_tm v comb4_p384_tm
  and p2 = mk_binop comb4_le_tm v comb4_p384_tm in
  try snd(find (fun (_,th) -> concl th = p1 || concl th = p2) asl)
  with Failure _ ->
    try EQT_ELIM((REWRITE_CONV[p384_comb_h2; p_384] THENC NUM_REDUCE_CONV) p1)
    with Failure _ ->
      failwith ("comb4_bound: no bound for " ^ string_of_term v);;

(* ------------------------------------------------------------------------- *)
(* bytes128 <-> bytes64.                                                     *)
(* ------------------------------------------------------------------------- *)

(* add read (memory :> bytes128 A) s = word_join w1 w0 from bytes64 facts *)
let comb4_read128_tm = `read:((armstate,int128)component)->armstate->int128`
and comb4_compose128_tm = `(:>):(armstate,(int64->byte))component->
                               ((int64->byte),int128)component->
                               (armstate,int128)component`
and comb4_memory_tm = `memory`
and comb4_bytes128_tm = `bytes128`;;

let COMB4_MERGE128_TAC a : tactic = fun ((asl,w) as gl) ->
  let s = comb4_state gl in
  let rd = mk_comb(mk_comb(comb4_read128_tm,
              mk_comb(mk_comb(comb4_compose128_tm, comb4_memory_tm),
                      mk_comb(comb4_bytes128_tm, a))), s) in
  let th = READ_MEMORY_MERGE_CONV 1 rd in
  let b, k = comb4_dest_addr a in
  let tab = comb4_mem64_table gl in
  let _, th0 = assoc (b, k) tab and _, th1 = assoc (b, k + 8) tab in
  let th' = CONV_RULE(RAND_CONV(BINOP_CONV(TRY_CONV(GEN_REWRITE_CONV I [th0;
      th1])))) th in
  ASSUME_TAC th' gl;;

let COMB4_DROP128_TAC a : tactic = fun ((asl,w) as gl) ->
  let s = comb4_state gl and ka = comb4_dest_addr a in
  FILTER_ASSUM_TAC (fun th -> match comb4_dest_memfact (concl th) with
      Some ("bytes128", a', s', _) -> not (s' = s && comb4_dest_addr a' = ka)
    | _ -> true) gl;;

(* replace read (memory :> bytes128 A) s = x by the two bytes64 facts *)
let COMB4_SPLIT128_TAC a : tactic = fun ((asl,w) as gl) ->
  let s = comb4_state gl and ka = comb4_dest_addr a in
  let ok th = match comb4_dest_memfact (concl th) with
      Some ("bytes128", a', s', _) -> s' = s && comb4_dest_addr a' = ka
    | _ -> false in
  let th = snd(find (ok o snd) asl) in
  let th' = CONV_RULE(READ_MEMORY_SPLIT_CONV 1) th in
  (FILTER_ASSUM_TAC (not o ok) THEN
   MAP_EVERY ASSUME_TAC (CONJUNCTS th')) gl;;

(* ------------------------------------------------------------------------- *)
(* MAYCHANGE compaction.                                                     *)
(* ------------------------------------------------------------------------- *)

let COMB4_MONO_PTH = prove
 (`!(R:A->A->bool) R' s s'. R s s' ==> R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

(* A no-op when the assumption is already the frame (the normal case with    *)
(* the frame-aware update of COMB4_MAYCHANGE_UPDATE_RULE);                   *)
(* needed at the start of a region (COMB4_REGION_TAC compacts at its first   *)
(* step) and after appended writes. (Not MONOTONE_MAYCHANGE_TAC: at a region *)
(* start the assumption is MAYCHANGE [] s0 s0, and its higher-order match    *)
(* then gives a frame \s0 s0. ... that ETA_AX cannot reduce.)                *)
let COMB4_COMPACT_MAYCHANGE_TAC : tactic = fun (asl,w as gl) ->
  let mth = snd(find (maychange_term o concl o snd) asl) in
  let r0 = rator(rator(concl mth)) in
  let post = rand(rator w) in
  let _, bod = dest_abs post in
  let fr = find maychange_term (conjuncts bod) in
  let f = rator(rator fr) in
  if r0 = f then ALL_TAC gl else
  let sth = prove(mk_icomb(mk_icomb(comb4_subsumed_tm, r0), f),
                  SUBSUMED_MAYCHANGE_TAC) in
  let th = MATCH_MP (MATCH_MP COMB4_MONO_PTH mth) sth in
  (FILTER_ASSUM_TAC (fun th' -> concl th' <> concl mth) THEN
   ASSUME_TAC th) gl;;

let comb4_compact_every = ref 100;;

(* ------------------------------------------------------------------------- *)
(* Kinds: stepping modes and hooks.                                          *)
(* ------------------------------------------------------------------------- *)

let comb4_execth = ref (TRUTH, ([||]:thm option array));;

let comb4_modes =
  ref ([] : (string * (comb4_node -> int -> int -> tactic)) list);;
let comb4_hooks = ref ([] : (string * (comb4_node -> int -> tactic)) list);;

let comb4_set_mode opc f =
  comb4_modes := (opc, f) :: filter (fun (o',_) -> o' <> opc) !comb4_modes;;
let comb4_set_hook opc f =
  comb4_hooks := (opc, f) :: filter (fun (o',_) -> o' <> opc) !comb4_hooks;;

(* the step of every instruction: COMB4_STEP_TAC, or ARM_STEPS_TAC when      *)
(* comb4_use_fstep is false (the same theorems, but much slower on big       *)
(* goals)                                                                    *)
let comb4_use_fstep = ref true;;

let COMB4_PLAIN_STEP_TAC n : tactic = fun gl ->
  if !comb4_use_fstep then COMB4_STEP_TAC !comb4_execth n gl
  else ARM_STEPS_TAC !comb4_execth [n] gl;;

let comb4_all_regs =
  map (fun k -> mk_const("X" ^ string_of_int k, [])) (0--30) @ [`SP`];;

(* step n accumulating into the given destination registers only *)
let COMB4_ACC_STEP_TAC dests n : tactic = fun gl ->
  let excls = filter (fun c -> not (mem c dests)) comb4_all_regs in
  ARM_XACCSTEPS_TAC !comb4_execth excls [n] [n] gl;;

let comb4_dests_of_insn s =
  match comb4_operands s with
    d :: _ -> (match comb4_xreg_tm d with Some r -> [r] | None -> [])
  | [] -> [];;

let comb4_get_mode (nd:comb4_node) =
  try assoc nd.comb4n_opc !comb4_modes
  with Failure _ -> (fun _ _ n -> COMB4_PLAIN_STEP_TAC n);;

let comb4_get_hook (nd:comb4_node) =
  try assoc nd.comb4n_opc !comb4_hooks with Failure _ -> (fun _ _ -> ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Dead facts.                                                               *)
(* ------------------------------------------------------------------------- *)

let COMB4_KILL_TAC (r:comb4_region) k : tactic = fun ((asl,w) as gl) ->
  let ws = try assoc k r.comb4r_kill with Failure _ -> [] in
  if ws = [] then ALL_TAC gl else
  let s = comb4_state gl in
  let addrs = itlist (fun (base, off, nw, sd) acc ->
      try let b, k0 = comb4_addr gl (base, off) in
          map (fun j -> b, (k0 + sd * j)) (0--(nw-1)) @ acc
      with Failure _ -> acc) ws [] in
  let dead th = match comb4_dest_memfact (concl th) with
      Some (_, a, s', _) -> s' = s && mem (comb4_dest_addr a) addrs
    | None -> false in
  let deadths = filter (dead o snd) asl in
  let deadwords = itlist (fun (_,th) acc ->
      match comb4_dest_memfact (concl th) with
        Some (_, _, _, t) when is_var t -> t :: acc
      | _ -> acc) deadths [] in
  let deadeq th = let c = concl th in
    comb4_is_value_eq c &&
    exists (fun t -> mem t deadwords) (dest_list(rand(lhs c))) in
  FILTER_ASSUM_TAC (fun th -> not (dead th) && not (deadeq th)) gl;;

(* ------------------------------------------------------------------------- *)
(* Packing. After a completion, a 6-word slot of the node (a dst or src, not *)
(* a product buffer) goes back to the one fact                               *)
(*                                                                           *)
(*     read (memory :> bytes(A,8 * 6)) s = v                                 *)
(*                                                                           *)
(* (its word facts and value equation dropped) if its next access in the     *)
(* region is a read by a node that starts more than !comb4_pack_gap steps    *)
(* later, or if it is a region output that no later node reads or writes;    *)
(* the lazy digitization brings the words back when the next reader starts.  *)
(* Fewer word facts make the steps and above all the justification cheaper   *)
(* (its PROVE_HYPs per step grow with the live word facts). Slots that are   *)
(* not region outputs and are not read again are left alone (their facts are *)
(* killed, or the tactics after the region use them).                        *)
(* ------------------------------------------------------------------------- *)

(* packing on or off; the least number of steps from a completion to the     *)
(* next read for which a slot is packed; the number of packs (statistic)     *)
let comb4_pack_live = ref true;;
let comb4_pack_gap = ref 40;;
let comb4_pack_count = ref 0;;

let comb4_is_buf_name s =
  String.length s > 3 &&
  (String.sub s 0 3 = "PB_" || String.sub s 0 3 = "CB_");;

(* the bytes covered by the value of name nm (conservative for buffers) *)
let comb4_name_len nm =
  if String.length nm > 3 && String.sub nm 0 3 = "CB_" then 432
  else if String.length nm > 3 && String.sub nm 0 3 = "PB_" then 208
  else 48;;

(* the next access to the 48 bytes at (b, k) after step n: None = busy (a    *)
(* node started at or before n and not completed touches them, or an         *)
(* address cannot be resolved); Some None = never again; Some (Some (t,      *)
(* rd)) = first by the node starting at step t, a read if rd                 *)
let comb4_next_access gl (r:comb4_region) n (b, k) =
  let touch nd nm =
    let b', k' = comb4_addr gl (comb4_loc nd nm) in
    b' = b && k' < k + 48 && k < k' + comb4_name_len nm in
  try
    let best = ref None in
    Array.iter (fun nd ->
        let len = Array.length nd.comb4n_steps in
        let f = nd.comb4n_steps.(0) and l = nd.comb4n_steps.(len - 1) in
        if l > n then
          let rd = exists (touch nd) nd.comb4n_srcs
          and wr = exists (touch nd) nd.comb4n_dsts in
          if rd || wr then
            if f <= n then failwith "busy" else
            match !best with
              Some (t, _) when t < f -> ()
            | _ -> best := Some (f, rd))
      r.comb4r_nodes;
    Some !best
  with Failure _ -> None;;

(* is the slot at a a region output? (addresses in the current state) *)
let comb4_is_output gl (r:comb4_region) a =
  exists (fun (_, loc) -> try comb4_addr gl loc = a with Failure _ -> false)
    r.comb4r_outputs;;

let comb4_bytes48_pat = `read (memory :> bytes(a,8 * 6)) s`;;
let comb4_bytes48_va = `a:int64` and comb4_bytes48_vs = `s:armstate`;;

(* pack the slot at (b, k) of the current state (fails unless it has the     *)
(* six bytes64 facts with variable words and their value equation)           *)
let COMB4_PACK_SLOT_TAC (b, k) : tactic = fun ((asl, w) as gl) ->
  let s = comb4_state gl in
  let tab = comb4_mem64_table gl in
  let wths = map (fun j -> assoc (b, k + 8 * j) tab) (0--5) in
  let ws = map fst wths and ths = map snd wths in
  if not (forall is_var ws) then failwith "COMB4_PACK_SLOT_TAC: words" else
  let v, veq = comb4_value gl ws in
  let tm = vsubst [comb4_mk_addr (b, k), comb4_bytes48_va; s, comb4_bytes48_vs]
             comb4_bytes48_pat in
  let th1 = BIGNUM_LEXPAND_CONV tm in
  let th2 = TRANS (CONV_RULE (RAND_CONV (PURE_REWRITE_CONV ths)) th1) veq in
  if not (rand(concl th2) = v) then failwith "COMB4_PACK_SLOT_TAC: value" else
  let drop = map concl (veq :: ths) in
  incr comb4_pack_count;
  (FILTER_ASSUM_TAC (fun th -> not (mem (concl th) drop)) THEN
   ASSUME_TAC th2) gl;;

let COMB4_PACK_TAC (r:comb4_region) k n : tactic = fun gl ->
  if not !comb4_pack_live then ALL_TAC gl else
  let nd = comb4_node r k in
  let names =
    filter (not o comb4_is_buf_name) (nd.comb4n_dsts @ nd.comb4n_srcs) in
  let addrs =
    setify (mapfilter (fun nm -> comb4_addr gl (comb4_loc nd nm)) names) in
  let ok a = match comb4_next_access gl r n a with
      Some None -> comb4_is_output gl r a
    | Some (Some (t, true)) -> t > n + !comb4_pack_gap
    | _ -> false in
  EVERY (map (fun a -> TRY (COMB4_PACK_SLOT_TAC a)) (filter ok addrs)) gl;;

(* ------------------------------------------------------------------------- *)
(* The driver.                                                               *)
(* ------------------------------------------------------------------------- *)

(* the start time of every step, newest first, recorded only when
   comb4_trace is set (for profiling; off by default) *)
let comb4_trace = ref false;;
let comb4_time_log = ref ([] : (int * float) list);;

(* per-step times from the log of start times (newest first) *)
let comb4_step_times () =
  let l = rev !comb4_time_log in
  let rec go l = match l with
      (n, t) :: ((_, t') :: _ as r) -> (n, t' -. t) :: go r
    | _ -> [] in
  go l;;

(* ------------------------------------------------------------------------- *)
(* Lazy digitization: a region input slot stays one fact                     *)
(* read (memory :> bytes(A,8 * 6)) s = v until the first node that reads it  *)
(* starts; then it becomes the word facts (words v_0..v_5 and the value      *)
(* equation), by BIGNUM_LDIGITIZE_TAC. The same for a packed slot.           *)
(* ------------------------------------------------------------------------- *)

let comb4_lazy_digitize = ref true;;

(* the word prefix p0, or, if one of the words p0 ^ "0" .. p0 ^ "5" is       *)
(* still free in the goal (a packed slot digitized again while some of its   *)
(* old words are in use), p0 ^ "r<j>_" for a new j                           *)
let comb4_redig_count = ref 0;;

let comb4_fresh_prefix ((asl,w):goal) p0 =
  let used p = exists (fun i ->
      let v = mk_var(p ^ string_of_int i, comb4_int64_ty) in
      vfree_in v w || exists (fun (_,th) -> vfree_in v (concl th)) asl)
    (0--5) in
  let rec go p =
    if not (used p) then p else
    (incr comb4_redig_count;
     go (p0 ^ "r" ^ string_of_int !comb4_redig_count ^ "_")) in
  go p0;;

(* one digitization per distinct src address (a node may read an input *)
(* twice, e.g. nph1 [sA; W3; sB; W3])                                  *)
let COMB4_LAZY_DIGITIZE_TAC (nd:comb4_node) : tactic = fun ((asl,w) as gl) ->
  let s = comb4_state gl in
  let one (a, src) =
    let th = snd(find (fun (_,th) -> match comb4_dest_memfact (concl th) with
        Some ("bytes", p, s', _) ->
          s' = s && fst(dest_pair p) = a && comb4_eval_num
            (snd(dest_pair p)) = 48
      | _ -> false) asl) in
    let v = rand(concl th) in
    let prefix =
      if is_var v then fst(dest_var v) ^ "_" else "i_" ^ src ^ "_" in
    BIGNUM_LDIGITIZE_TAC (comb4_fresh_prefix gl prefix) (lhand(concl th)) in
  let rec nub l = match l with
      [] -> []
    | (a, _ as h) :: t -> h :: nub (filter (fun (a', _) -> a' <> a) t) in
  if not !comb4_lazy_digitize then ALL_TAC gl else
  let srcs = nub (mapfilter (fun src ->
      comb4_mk_addr (comb4_addr gl (comb4_loc nd src)), src) nd.comb4n_srcs) in
  EVERY (mapfilter one srcs) gl;;

let COMB4_REGION_TAC execth (r:comb4_region) a b : tactic =
  comb4_execth := execth;
  let rec go n lastc =
    if n > b then ALL_TAC else
    fun gl ->
      let comp = n - lastc >= !comb4_compact_every in
      let k, i = r.comb4r_step.(n-1) in
      (if !comb4_trace then comb4_time_log :=
       (n, Sys.time()) :: !comb4_time_log else ());
      let tac =
        if k < 0 then COMB4_PLAIN_STEP_TAC n else
        let nd = comb4_node r k in
        let mode = comb4_get_mode nd and hook = comb4_get_hook nd in
        let len = Array.length nd.comb4n_steps in
        (if i = 0 then COMB4_LAZY_DIGITIZE_TAC nd THEN
         hook nd (-1) else ALL_TAC) THEN
        mode nd i n THEN hook nd i THEN
        (if i = len - 1 then COMB4_KILL_TAC r k THEN COMB4_PACK_TAC r k n
         else ALL_TAC) in
      ((if comp then COMB4_COMPACT_MAYCHANGE_TAC else ALL_TAC) THEN tac THEN
       go (n + 1) (if comp then n else lastc)) gl in
  go a (a - 1 - !comb4_compact_every);;

(* ========================================================================= *)
(* Stepping modes, input capture, checkpoints and completions of the G nodes *)
(* (the scalar field operations sub, add, half, nadd, mul, sqr, red12, red13 *)
(* and gdot).                                                                *)
(*                                                                           *)
(* Method. A G node is stepped one instruction at a time (interleaved with   *)
(* the steps of other nodes by the driver). Arithmetic instructions are      *)
(* accumulated on a focused goal (only the destination register fact and the *)
(* flag facts are visible to ACCUMULATEX_ARITH_TAC), so no other fact can be *)
(* abbreviated and the cost does not depend on the size of the assumption    *)
(* list. At checkpoints (and at the completion) a template theorem           *)
(*                                                                           *)
(*     selected facts |- claim                                               *)
(*                                                                           *)
(* is instantiated. The templates are proved once per kind, in a kernel run  *)
(* (the node's instructions alone, as a separate code) where step k of the   *)
(* node is global step k, so the proofs of the corresponding s2n-bignum      *)
(* functions (e.g. bignum_mul_p384_alt) apply with their step numbers. At a  *)
(* region node the kernel names are renamed (sum_s<k> -> sum_s<g(k)>, input  *)
(* words and values) and the hypotheses are found among the assumptions      *)
(* (PROVE_HYP), so no proof search runs on the big context.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Focus: run a tactic on the goal with only some assumptions visible; the   *)
(* hidden ones are added back to every subgoal (sound: they are assumptions  *)
(* of the original goal).                                                    *)
(* ------------------------------------------------------------------------- *)

let COMB4_FOCUS_TAC p (tac:tactic) : tactic = fun (asl,w) ->
  let keep, rest = partition (p o snd) asl in
  let m, gls, j = tac (keep, w) in
  m, map (fun (a, g) -> (a @ rest, g)) gls, j;;

let comb4_read_comp c =
  match c with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),r),s)),_) -> Some (r, s)
  | _ -> None;;

let comb4_flag_names = ["CF"; "ZF"; "NF"; "VF"];;

let comb4_is_flag_fact th =
  match comb4_read_comp (concl th) with
    Some (Const(f,_), _) -> mem f comb4_flag_names
  | _ -> false;;

let comb4_is_reg_fact r th =
  match comb4_read_comp (concl th) with
    Some (r', _) -> r' = r
  | None -> false;;

let comb4_cf_tm = `CF`;;

(* accumulation after step n into register dest (None: xzr, flags only) *)
let COMB4_ACC_AFTER_TAC (dest:term option) n : tactic =
  let sname = "s" ^ string_of_int n in
  let p th =
    match dest with
      Some r -> comb4_is_reg_fact r th || comb4_is_reg_fact comb4_cf_tm th
    | None -> comb4_is_flag_fact th in
  COMB4_FOCUS_TAC p (TRY(ACCUMULATEX_ARITH_TAC [] sname THEN CLARIFY_TAC));;

(* rewrite the current fact about register r with the given theorems *)
let COMB4_REWRITE_REG_TAC r ths : tactic = fun gl ->
  COMB4_FOCUS_TAC (comb4_is_reg_fact r) (RULE_ASSUM_TAC(REWRITE_RULE ths)) gl;;

(* ------------------------------------------------------------------------- *)
(* Instruction classification.                                               *)
(* ------------------------------------------------------------------------- *)

let comb4_arith_mnemonics =
  ["adds"; "adcs"; "subs"; "sbcs"; "adc"; "sbc"; "mul"; "umulh"; "add";
   "sub"];;

(* the auto rule: arithmetic with flags (or mul/umulh), except the carry     *)
(* captures adc x,xzr,xzr / sbc x,xzr,xzr; plain add/sub are not             *)
(* accumulated                                                               *)
let comb4_auto_acc ins =
  let m = comb4_mnemonic ins and ops = comb4_operands ins in
  mem m ["adds"; "adcs"; "subs"; "sbcs"; "adc"; "sbc"; "mul"; "umulh"] &&
  not ((m = "adc" || m = "sbc") &&
       (match ops with [_; "xzr"; "xzr"] -> true | _ -> false));;

let comb4_dest_of ins =
  match comb4_operands ins with
    d :: _ -> if String.lowercase_ascii d = "xzr" then None else comb4_xreg_tm
      d
  | [] -> None;;

(* ------------------------------------------------------------------------- *)
(* Kinds.                                                                    *)
(* ------------------------------------------------------------------------- *)

type comb4_kind = {
  kk_acc : (int list) option;            (* accumulate at these local      *)
                                         (* steps (1-based), None: auto    *)
  kk_cps : (int * term * tactic) list;   (* checkpoints: after local step, *)
                                         (* claim and proof (kernel names) *)
  kk_final : tactic;                     (* proof of the final claim       *)
  kk_le : bool };;                       (* bound v <= p_384 (nadd)        *)

let comb4_kinds = ref ([] : (string * comb4_kind) list);;

let comb4_set_kind opc kk =
  comb4_kinds := (opc, kk) :: filter (fun (o',_) -> o' <> opc) !comb4_kinds;;

let comb4_get_kind opc =
  try assoc opc !comb4_kinds
  with Failure _ -> failwith ("comb4_get_kind: no kind " ^ opc);;

(* ------------------------------------------------------------------------- *)
(* Per-node state: captured inputs and checkpoint claims.                    *)
(* ------------------------------------------------------------------------- *)

type comb4_input = {
  ki_words : term list;          (* the memory words read *)
  ki_vals : term list;           (* value (field element), or the operands *)
                                 (* a; b [; c; d] of a product buffer      *)
  ki_facts : thm list };;        (* value/buffer eq and bounds             *)

let comb4_node_inputs = ref ([] : ((string * int) * comb4_input list) list);;
let comb4_node_claims = ref ([] : ((string * int) * thm list) list);;

let comb4_key (nd:comb4_node) = nd.comb4n_region, nd.comb4n_idx;;

let comb4_set_assoc r k v = r := (k, v) :: filter (fun (k',_) -> k' <> k) !r;;

(* a <= p_384 from the bound fact of a (or by computation) *)
let comb4_le_bound gl v =
  let th = comb4_bound gl v in
  if is_binary "<=" (concl th) then th else MATCH_MP LT_IMP_LE th;;

(* split a product-buffer rhs a * b or a * b + c * d *)
let comb4_mul_tm =
  `( * ):num->num->num` and comb4_add_tm = `(+):num->num->num`;;

let comb4_dest_prods t =
  let dm t = let a, b = dest_binop comb4_mul_tm t in [a; b] in
  try dm t with Failure _ ->
    let l, r = dest_binop comb4_add_tm t in dm l @ dm r;;

let comb4_capture (nd:comb4_node) gl =
  let opc = nd.comb4n_opc in
  let lane = try int_of_string nd.comb4n_lane with Failure _ -> 0 in
  let one nm =
    let loc = comb4_loc nd nm in
    if String.length nm > 3 && String.sub nm 0 3 = "PB_" then
      let n = if opc = "red12" then 12 else 13 in
      let b, k = comb4_addr gl loc in
      let ws = comb4_mem_words_stride gl (b, k + 8 * lane) n 16 in
      let rhs, eqth = comb4_value gl ws in
      let ops = comb4_dest_prods rhs in
      let bnds = if opc = "red13" then map (comb4_le_bound gl) ops else [] in
      { ki_words = ws; ki_vals = ops; ki_facts = eqth :: bnds }
    else
      let ws = comb4_mem_words gl (comb4_addr gl loc) 6 in
      let v, eqth = comb4_value gl ws in
      let bnds =
        if mem opc ["sub"; "add"; "half"; "nadd"] then [comb4_bound gl v]
        else if opc = "gdot" then [comb4_le_bound gl v] else [] in
      { ki_words = ws; ki_vals = [v]; ki_facts = eqth :: bnds } in
  map one nd.comb4n_srcs;;

(* ------------------------------------------------------------------------- *)
(* Templates.                                                                *)
(* ------------------------------------------------------------------------- *)

type comb4_tmpl = {
  kt_th : thm;                   (* hyps |- claim, kernel names *)
  kt_inputs : comb4_input list };;   (* the kernel node's inputs *)

let comb4_templates = ref ([] : ((string * int) * comb4_tmpl) list);;

let comb4_stepvar_parse s =
  try
    let i = String.rindex s '_' in
    let pre = String.sub s 0 (i + 1)
    and rest = String.sub s (i + 1) (String.length s - i - 1) in
    if String.length rest >= 2 && rest.[0] = 's' &&
       mem pre ["sum_"; "carry_"; "mullo_"; "mulhi_"] then
      Some (pre, int_of_string (String.sub rest 1 (String.length rest - 1)))
    else None
  with _ -> None;;

let comb4_acc_shaped =
  let pats = [`&2 pow 64 * c + h:real = x`;
              `--(&2 pow 64) * c + h:real = x`] in
  fun th -> let c = concl th in
    exists (fun p -> can (term_match [] p) c) pats;;

(* a cheap structural hash of terms *)
let rec comb4_thash t =
  match t with
    Var(n,_) -> Hashtbl.hash n
  | Const(n,_) -> Hashtbl.hash n + 7
  | Comb(f,x) -> (comb4_thash f * 31 + comb4_thash x) land 0x3FFFFFFF
  | Abs(_,b) -> (comb4_thash b * 17 + 5) land 0x3FFFFFFF;;

(* discharge all hypotheses of th from the given theorems *)
let comb4_prove_hyps (avail:thm list) th =
  let tbl = Hashtbl.create 512 in
  List.iter (fun a -> Hashtbl.add tbl (comb4_thash (concl a)) a) avail;
  itlist (fun h th ->
      let cands = Hashtbl.find_all tbl (comb4_thash h) in
      match filter (fun a -> concl a = h) cands with
        a :: _ -> PROVE_HYP a th
      | [] -> failwith
        ("comb4_prove_hyps: missing hypothesis: " ^ string_of_term h))
    (hyp th) th;;

(* renaming of a template of node kn (kernel) to node nd *)
let comb4_rename (kt:comb4_tmpl) (nd:comb4_node) (ins:comb4_input list) =
  let fvs = itlist (union o frees) (concl kt.kt_th :: hyp kt.kt_th) [] in
  let stepi = mapfilter (fun v ->
      let n, ty = dest_var v in
      match comb4_stepvar_parse n with
        Some (pre, k) ->
          let g = nd.comb4n_steps.(k - 1) in
          if g = k then failwith "" else
            mk_var(pre ^ "s" ^ string_of_int g, ty), v
      | None -> failwith "") fvs in
  let inp = itlist2 (fun (ki:comb4_input) (ri:comb4_input) acc ->
      itlist2 (fun a b acc -> if a = b then acc else (b, a) :: acc)
        (ki.ki_words @ ki.ki_vals) (ri.ki_words @ ri.ki_vals) acc)
    kt.kt_inputs ins [] in
  stepi @ inp;;

let comb4_inputs_of nd =
  try assoc (comb4_key nd) !comb4_node_inputs
  with Failure _ -> failwith "comb4_inputs_of: inputs not captured";;

let comb4_claims_of nd =
  try assoc (comb4_key nd) !comb4_node_claims with Failure _ -> [];;

(* get the claim theorem of checkpoint cp of node nd, proving the template   *)
(* if it does not exist yet (allowed only in kernel runs)                    *)
let comb4_kernel_mode = ref false;;

let comb4_claim_thm (nd:comb4_node) cp (claim:term) (tac:tactic)
  ((asl,w) as gl:goal) =
  let ins = comb4_inputs_of nd in
  let infacts = itlist (fun ki acc -> ki.ki_facts @ acc) ins [] in
  let key = nd.comb4n_opc, cp in
  let kt =
    try assoc key !comb4_templates with Failure _ ->
      if not !comb4_kernel_mode then
        failwith (Printf.sprintf
                  "comb4_claim_thm: no template %s/%d (run its kernel)"
                    nd.comb4n_opc cp)
      else
        let sel = filter comb4_acc_shaped
          (map snd asl) @ infacts @ comb4_claims_of nd in
        let tg = map (fun th -> "", ASSUME(concl th)) sel, claim in
        let th = TAC_PROOF(tg, tac) in
        let kt = { kt_th = th; kt_inputs = ins } in
        (comb4_set_assoc comb4_templates key kt; kt) in
  let th = INST (comb4_rename kt nd ins) kt.kt_th in
  let avail = infacts @ comb4_claims_of nd @ map snd asl in
  comb4_prove_hyps avail th;;

(* ------------------------------------------------------------------------- *)
(* Checkpoints.                                                              *)
(* ------------------------------------------------------------------------- *)

let COMB4_DROP_ACC_TAC : tactic = FILTER_ASSUM_TAC (not o comb4_acc_shaped);;

(* The claim is kept in the node table only (not as an assumption, so that   *)
(* ASSEMBLER_SIMPLIFY_TAC never rewrites later facts with it); its           *)
(* hypotheses (the dropped accumulator facts) are discharged by the          *)
(* justifications of the steps that introduced them.                         *)
let COMB4_CHECKPOINT_TAC (nd:comb4_node) cp claim tac : tactic = fun gl ->
  let th = comb4_claim_thm nd cp claim tac gl in
  comb4_set_assoc comb4_node_claims (comb4_key nd)
    (comb4_claims_of nd @ CONJUNCTS th);
  COMB4_DROP_ACC_TAC gl;;

(* ------------------------------------------------------------------------- *)
(* Completion.                                                               *)
(* ------------------------------------------------------------------------- *)

let comb4_int_of_num = `(&):num->int`;;

let comb4_node_rhs opc vals =
  let r v = mk_comb(comb4_int_of_num, v) in
  let f c = list_mk_comb(mk_const(c,[]), map r vals) in
  match opc with
    "sub" -> f "p384_comb_sub" | "add" -> f "p384_comb_add"
  | "nadd" -> f "p384_comb_nadd" | "half" -> f "p384_comb_half"
  | "mul" | "red12" -> f "p384_comb_mul" | "sqr" -> f "p384_comb_sqr"
  | "red13" | "gdot" -> f "p384_comb_dot"
  | _ -> failwith ("comb4_node_rhs: " ^ opc);;

let comb4_mk_wordlist ws = mk_comb(comb4_bow_tm, mk_list(ws, comb4_int64_ty));;
let comb4_num_ty = `:num`;;

(* introduce v with assumption t = v (v must be fresh) *)
let COMB4_ABBREV_TAC v t : tactic = fun (asl,w) ->
  let eq = mk_eq(t, v) in
  let xth = EXISTS (mk_exists(v, eq), t) (REFL t) in
  null_meta, [("", ASSUME eq) :: asl, w],
  fun i [th] -> CHOOSE(v, INSTANTIATE_ALL i xth) th;;

(* replace the memory fact th (read M s = t) by read M s = v, adding t = v *)
let COMB4_ABBREV_MEM_TAC v th : tactic = fun (asl,w) ->
  let t = rand(concl th) in
  let eq = mk_eq(t, v) in
  let xth = EXISTS (mk_exists(v, eq), t) (REFL t) in
  let th' = TRANS th (ASSUME eq) in
  let asl' = filter (fun (_,a) -> not (concl a = concl th)) asl in
  null_meta, [("", ASSUME eq) :: ("", th') :: asl', w],
  fun i [th] -> CHOOSE(v, INSTANTIATE_ALL i xth) th;;

let comb4_vname (nd:comb4_node) dst =
  "v" ^ string_of_int nd.comb4n_idx ^ "_" ^ dst;;

(* the node step variable names (as a table) *)
let comb4_step_names (nd:comb4_node) =
  let tbl = Hashtbl.create 1024 in
  Array.iter (fun g ->
      List.iter (fun p -> Hashtbl.replace tbl (p ^ "s" ^ string_of_int g) ())
        ["sum_"; "carry_"; "mullo_"; "mulhi_"]) nd.comb4n_steps;
  tbl;;

let COMB4_COMPLETE_TAC (nd:comb4_node) : tactic = fun ((asl,w) as gl) ->
  let kk = comb4_get_kind nd.comb4n_opc in
  let dst = hd nd.comb4n_dsts in
  let b, k = comb4_addr gl (comb4_loc nd dst) in
  let tab = comb4_mem64_table gl in
  let mths = map (fun j -> snd(assoc (b, k + 8 * j) tab)) (0--5) in
  let ts = map (rand o concl) mths in
  let ins = comb4_inputs_of nd in
  let vals = itlist (fun ki acc -> ki.ki_vals @ acc) ins [] in
  let l = comb4_mk_wordlist ts in
  let bnd = mk_binop
    (if kk.kk_le then comb4_le_tm else comb4_lt_tm) l comb4_p384_tm in
  let claim =
    mk_conj(bnd,
            mk_eq(mk_comb(comb4_int_of_num, l), comb4_node_rhs nd.comb4n_opc
                  vals)) in
  let cth = comb4_claim_thm nd 0 claim kk.kk_final gl in
  let ts' = dest_list(rand(lhand(concl(CONJUNCT1 cth)))) in
  if ts' <> ts then failwith
    "COMB4_COMPLETE_TAC: stored words differ from the template" else
  (* abbreviate non-variable words *)
  let vname = comb4_vname nd dst in
  let xs = map (fun j -> let t = el j ts in
                  if is_var t then t
                  else mk_var(vname ^ "_" ^ string_of_int j, comb4_int64_ty))
                    (0--5) in
  let v = mk_var(vname, comb4_num_ty) in
  let names = comb4_step_names nd in
  List.iter (fun x -> Hashtbl.remove names (fst(dest_var x))) xs;
  let internal th =
    exists (fun u -> Hashtbl.mem names (fst(dest_var u))) (frees(concl th)) in
  let abbrevs =
    itlist2 (fun t x acc -> if t = x then acc else (x, t) :: acc) ts xs [] in
  let mtacs = map2 (fun th x -> if rand(concl th) = x then ALL_TAC
                                else COMB4_ABBREV_MEM_TAC x th) mths xs in
  (EVERY mtacs THEN
   COMB4_ABBREV_TAC v (comb4_mk_wordlist xs) THEN
   (fun gl' ->
      let eqs = map (fun (x, t) -> ASSUME(mk_eq(t, x))) abbrevs in
      let vth = ASSUME(mk_eq(comb4_mk_wordlist xs, v)) in
      let cth' = PURE_REWRITE_RULE[vth] (PURE_REWRITE_RULE eqs cth) in
      comb4_set_assoc comb4_node_inputs (comb4_key nd) [];
      comb4_set_assoc comb4_node_claims (comb4_key nd) [];
      (FILTER_ASSUM_TAC (fun th ->
                         not (internal th) && not (comb4_acc_shaped th)) THEN
       MAP_EVERY ASSUME_TAC (CONJUNCTS cth')) gl')) gl;;

(* ------------------------------------------------------------------------- *)
(* The G mode and hook (one for all G kinds).                                *)
(* ------------------------------------------------------------------------- *)

(* local steps (by opc) after which the destination register's value is      *)
(* abbreviated as sum_s<n> (n = global step), e.g. gdot's adc x15, xzr,      *)
(* xzr (the 13th word of its sum, which the red13 tail needs as a            *)
(* variable); the fact `t = sum_s<n>` also goes to the node's claims, so     *)
(* that later templates see it                                               *)
let comb4_abbrev_extra = ref ([] : (string * int list) list);;

let COMB4_ABBREV_REGVAL_TAC (nd:comb4_node) r v : tactic =
  fun ((asl,w) as gl) ->
  let s = comb4_state gl in
  let th = snd(find (fun (_,th) -> match comb4_read_comp (concl th) with
       Some (r', s') -> r' = r && s' = s | None -> false) asl) in
  let t = rand(concl th) in
  if is_var t then ALL_TAC gl else
  (comb4_set_assoc comb4_node_claims (comb4_key nd)
     (comb4_claims_of nd @ [ASSUME(mk_eq(t, v))]);
   COMB4_ABBREV_MEM_TAC v th gl);;

let COMB4_GMODE_TAC (nd:comb4_node) i n : tactic =
  let kk = comb4_get_kind nd.comb4n_opc in
  let ins = nd.comb4n_insns.(i) in
  let acc = match kk.kk_acc with
      Some l -> mem (i + 1) l
    | None -> comb4_auto_acc ins in
  let abbr = mem (i + 1)
    (try assoc nd.comb4n_opc !comb4_abbrev_extra with Failure _ -> []) in
  let m = comb4_mnemonic ins in
  COMB4_PLAIN_STEP_TAC n THEN
  (if acc then COMB4_ACC_AFTER_TAC (comb4_dest_of ins) n else ALL_TAC) THEN
  (if abbr then
     match comb4_dest_of ins with
       Some r -> COMB4_ABBREV_REGVAL_TAC nd r
         (mk_var("sum_s" ^ string_of_int n, comb4_int64_ty))
     | None -> ALL_TAC
   else ALL_TAC) THEN
  (if m = "csetm" then
     match comb4_dest_of ins with
       Some r -> COMB4_REWRITE_REG_TAC r [WORD_UNMASK_64]
     | None -> ALL_TAC
   else ALL_TAC);;

let COMB4_GHOOK_TAC (nd:comb4_node) i : tactic = fun gl ->
  let kk = comb4_get_kind nd.comb4n_opc in
  let len = Array.length nd.comb4n_steps in
  if i = -1 then
    (comb4_set_assoc comb4_node_inputs (comb4_key nd) (comb4_capture nd gl);
     comb4_set_assoc comb4_node_claims (comb4_key nd) [];
     ALL_TAC gl)
  else if i = len - 1 then COMB4_COMPLETE_TAC nd gl
  else
    match filter (fun (c,_,_) -> c = i + 1) kk.kk_cps with
      [(c, claim, tac)] -> COMB4_CHECKPOINT_TAC nd c claim tac gl
    | _ -> ALL_TAC gl;;

let comb4_register_g opc kk =
  comb4_set_kind opc kk;
  comb4_set_mode opc COMB4_GMODE_TAC;
  comb4_set_hook opc COMB4_GHOOK_TAC;;

(* ========================================================================= *)
(* Kernel runs. A kernel is the instructions of one G node alone, as a       *)
(* separate code comb4_kern_<name>_mc (a code literal,                       *)
(* see comb4_define_code), with its own driver data: one node whose step k   *)
(* is global step k. Running the driver on a kernel proves the templates of  *)
(* the node's kind (COMB4_CHECKPOINT_TAC, COMB4_COMPLETE_TAC) in canonical   *)
(* names: input values a, b, c, d with words a_0..a_5 etc.,                  *)
(* product-buffer words p_0.., so that they apply to every node of that      *)
(* kind.                                                                     *)
(* ========================================================================= *)

(* the codes of the kernels by name (registered by the code literals) *)
let comb4_kernel_mcs = ref ([] : (string * thm) list);;

(* the code of a kernel: (mc definition, exec theorem) *)
let comb4_load_kernel name =
  let mc = try assoc name !comb4_kernel_mcs
           with Failure _ ->
             failwith ("comb4_load_kernel: no code registered for " ^ name) in
  mc, ARM_MK_EXEC_RULE mc;;

let comb4_kbase b =
  match b with
    "sp" -> "stackpointer", 0 | "x28" -> "stackpointer", 480
  | "x30" -> "stackpointer", 960 | "x26" -> "x26v", 0 | "x27" -> "x27v", 0
  | "x0" -> "x0v", 0 | _ -> failwith ("comb4_kbase: " ^ b);;

let comb4_kaddr (b, off) =
  let bs, k = comb4_kbase b in
  if k + off = 0 then bs else Printf.sprintf "word_add %s (word %d)" bs
    (k + off);;

let comb4_kvals = ["a"; "b"; "c"; "d"];;

(* the kernel goal as a string; len = code length in bytes *)
let comb4_kernel_goal_string (r:comb4_region) mcname len =
  let nd = r.comb4r_nodes.(0) in
  let opc = nd.comb4n_opc in
  let lane = try int_of_string nd.comb4n_lane with Failure _ -> 0 in
  let srcs = nd.comb4n_srcs in
  let pb = exists (fun s ->
                   String.length s > 3 && String.sub s 0 3 = "PB_") srcs in
  let nbuf = if opc = "red12" then 12 else 13 in
  let vals = if pb then (if opc = "red12" then ["a"; "b"] else comb4_kvals)
             else fst(chop_list (length srcs) comb4_kvals) in
  let pws = if pb then map (fun j ->
                            "p_" ^ string_of_int j) (0--(nbuf-1)) else [] in
  let hyps =
    if pb then
      let l = "bignum_of_wordlist [" ^ String.concat ";" pws ^ "]" in
      (if opc = "red12" then [l ^ " = a * b"]
       else [l ^ " = a * b + c * d"] @ map (fun v ->
                                            v ^ " <= p_384") comb4_kvals)
    else if mem opc ["sub"; "add"; "half"; "nadd"] then
      map (fun v -> v ^ " < p_384") vals
    else if opc = "gdot" then map (fun v -> v ^ " <= p_384") vals
    else [] in
  let inputs =
    if pb then
      let b, off = comb4_loc nd (hd srcs) in
      map (fun j -> Printf.sprintf "read (memory :> bytes64 (%s)) s = p_%d"
                      (comb4_kaddr (b, off + 8 * lane + 16 * j)) j)
                        (0--(nbuf-1))
    else
      map2 (fun s v -> Printf.sprintf "read (memory :> bytes(%s,8 * 6)) s = %s"
                         (comb4_kaddr (comb4_loc nd s)) v) srcs vals in
  let out = comb4_kaddr (comb4_loc nd (hd nd.comb4n_dsts)) in
  let rhs = string_of_term
    (comb4_node_rhs opc (map (fun v -> mk_var(v,`:num`)) vals)) in
  let regs = "PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14; " ^
             "X15; X16; X17; X19; X20; X21; X22; X23; X24; X25" in
  let scratch = if opc = "gdot" then
      " ,, MAYCHANGE [memory :> bytes(word_add stackpointer (word 1344),96)]"
        else "" in
  let nonov = String.concat " /\\ "
    (map (fun (x, n) ->
          Printf.sprintf "nonoverlapping (word pc,%d) (%s,%d)" len x n)
       ["stackpointer", 9568; "x26v", 384; "x27v", 384; "x0v", 144] @
     map (fun (x, n) ->
          Printf.sprintf "nonoverlapping (%s,%d) (stackpointer,9568)" x n)
       ["x26v", 384; "x27v", 384; "x0v", 144]) in
  Printf.sprintf
   "!stackpointer x26v x27v x0v pc %s.
      aligned 16 stackpointer /\\ %s%s
      ==> ensures arm
       (\\s. aligned_bytes_loaded s (word pc) %s /\\ read PC s = word pc /\\
            read SP s = stackpointer /\\ read X26 s = x26v /\\ read X27 s =
              x27v /\\
            read X0 s = x0v /\\ read X28 s = word_add stackpointer
              (word 480) /\\
            read X30 s = word_add stackpointer (word 960) /\\ %s)
       (\\s. read PC s = word (pc + %d) /\\
            &(read (memory :> bytes(%s,8 * 6)) s) = %s)
       (MAYCHANGE [%s] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(%s,48)]%s)"
   (String.concat " " (vals @ pws)) nonov
   (String.concat "" (map (fun h -> " /\\ " ^ h) hyps))
   mcname (String.concat " /\\\n            " inputs) len out rhs regs out
     scratch;;

let comb4_kernel_goal r mcname len =
  parse_term (comb4_kernel_goal_string r mcname len);;

let COMB4_KERNEL_INIT_TAC (r:comb4_region) : tactic =
  let nd = r.comb4r_nodes.(0) in
  let srcs = nd.comb4n_srcs in
  let pb = exists (fun s ->
                   String.length s > 3 && String.sub s 0 3 = "PB_") srcs in
  let vals = fst(chop_list (length srcs) comb4_kvals) in
  REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  (if pb then ALL_TAC else
   MAP_EVERY (fun (s, v) ->
       BIGNUM_LDIGITIZE_TAC (v ^ "_")
        (parse_term (Printf.sprintf "read (memory :> bytes(%s,8 * 6)) s0"
                       (comb4_kaddr (comb4_loc nd s)))))
     (zip srcs vals));;

let COMB4_KERNEL_CLOSE_TAC : tactic =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* run a kernel: load, set the goal, step with the driver (templates are     *)
(* made), close; returns the theorem                                         *)
let comb4_run_kernel name (r:comb4_region) =
  let mc, ex = comb4_load_kernel name in
  let len = dest_small_numeral(rand(concl(fst ex))) in
  let gtm = comb4_kernel_goal r ("comb4_kern_" ^ name ^ "_mc") len in
  comb4_kernel_mode := true;
  let th = prove(gtm, COMB4_KERNEL_INIT_TAC r THEN
                      COMB4_REGION_TAC ex r 1 r.comb4r_n THEN
                      COMB4_KERNEL_CLOSE_TAC) in
  comb4_kernel_mode := false;
  if hyp th <> [] then failwith "comb4_run_kernel: theorem has hypotheses" else
  th;;

(* ========================================================================= *)
(* The G kinds: per kind the accumulation rule, the checkpoints (claims      *)
(* after given local steps) and the proofs of the templates, in kernel names *)
(* (inputs a, b [, c, d] with words a_0.., step k = local step k of the      *)
(* node).                                                                    *)
(* ========================================================================= *)

(* &x = y rem &p_384 gives the bound and the node fact *)
let COMB4_REM_BOUND = prove
 (`!x:num y:int. &x = y rem &p_384 ==> x < p_384 /\ &x = y rem &p_384`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`y:int`; `&p_384:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* Helper lemmas of the s2n-bignum proofs of bignum_mul_p384_alt and         *)
(* bignum_sqr_p384_alt, used by the templates of the mul and sqr kinds;      *)
(* copied verbatim from arm/proofs/bignum_sqr_p384_alt.ml (same names and    *)
(* statements, so loading that file as well is harmless).                    *)
(* ========================================================================= *)

let p384_shl32_lemma = prove
 (`!x. (2 EXP 32 * x) MOD 2 EXP 64 = 2 EXP 32 * x MOD 2 EXP 32`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  REWRITE_TAC[MOD_MULT2]);;

let p384_shift6_lemma = prove
 (`!h0 h1 h2 h3 h4 h5:int64.
      &(val(word_shl h0 32)) +
      &2 pow 64 *
      &(val(word_subword ((word_join:int64->int64->int128) h1 h0) (32,64)
            :int64)) +
      &2 pow 128 *
      &(val(word_subword ((word_join:int64->int64->int128) h2 h1) (32,64)
            :int64)) +
      &2 pow 192 *
      &(val(word_subword ((word_join:int64->int64->int128) h3 h2) (32,64)
            :int64)) +
      &2 pow 256 *
      &(val(word_subword ((word_join:int64->int64->int128) h4 h3) (32,64)
            :int64)) +
      &2 pow 320 *
      &(val(word_subword ((word_join:int64->int64->int128) h5 h4) (32,64)
            :int64)) +
      &2 pow 384 * &(val(word_ushr h5 32)):real =
      &2 pow 32 * &(bignum_of_wordlist [h0;h1;h2;h3;h4;h5])`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(h0:int64)`; `val(h1:int64)`; `val(h2:int64)`;
    `val(h3:int64)`; `val(h4:int64)`; `val(h5:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_shift3_lemma = prove
 (`!g0 g1 g2:int64.
      val g2 < 2 EXP 32
      ==> &(val(word_shl g0 32)) +
          &2 pow 64 *
          &(val(word_subword ((word_join:int64->int64->int128) g1 g0) (32,64)
                :int64)) +
          &2 pow 128 *
          &(val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
                :int64)):real =
          &2 pow 32 * &(bignum_of_wordlist [g0;g1;g2])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(g0:int64)`; `val(g1:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_sub_lemma = prove
 (`!g1 g2:int64.
      val g2 <= 1
      ==> &(val(word_sub
             (word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
              :int64)
             g2)):real =
          &(val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
                :int64)) -
          &(val g2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `val(g2:int64) <=
    val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64):int64)`
  ASSUME_TAC THENL
   [SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
     `n <= 1 ==> n = 0 \/ n = 1`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[VAL_WORD_SUB_CASES; REAL_OF_NUM_SUB]]);;

let p384_sign_lemma = prove
 (`!b. &(val(word_sub (word 0) (word(bitval b)):int64)):real =
       (&2 pow 64 - &1) * &(bitval b)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let p384_inc_lemma = prove
 (`!b. val(word_add (word 1) (word(bitval b)):int64) = 1 + bitval b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let p384_wrap_lemma = prove
 (`!k x y b c.
        &0 <= x /\ x < &2 pow k /\ &0 <= y /\ y < &2 pow k /\
        x = y + &2 pow k * (&(bitval b) - &(bitval c))
        ==> x = y`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let p384_offset_lemma = prove
 (`!n q t z b.
        n + 2 EXP 384 = q * p_384 + t /\
        2 EXP 384 <= t + p_384 /\ t < 2 EXP 384 + p_384 /\
        (t < 2 EXP 384 <=> ~b) /\ z < 2 EXP 384 /\
        integer((&t - &z - &2 pow 384 + &(bitval(~b)) * &p_384) / &2 pow 384)
        ==> n MOD p_384 = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `384`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    SUBGOAL_THEN `n < q * p_384 <=> t < 2 EXP 384` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `&n:real = &q * &p_384 + &t - &2 pow 384` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH
       `n:real = q * p + t - e <=> n + e = q * p + t`] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (MESON[]
       `integer x ==> x = y ==> integer y`)) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]]);;

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

(* ------------------------------------------------------------------------- *)
(* sub (sub_p384 of p384_jmixadd_alt.S, 27 steps)                            *)
(* ------------------------------------------------------------------------- *)

let COMB4_SUB_FINAL_TAC =
  REWRITE_TAC[p384_comb_sub] THEN MATCH_MP_TAC COMB4_REM_BOUND THEN
  SUBGOAL_THEN `carry_s12 <=> a < b` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `--(&(bitval(a < b))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 384` THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`a < p_384`; `b < p_384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&a:real < &b` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
  REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

comb4_register_g "sub" { kk_acc = None; kk_cps = [];
  kk_final = COMB4_SUB_FINAL_TAC; kk_le = false };;

(* ------------------------------------------------------------------------- *)
(* add (bignum_add_p384 style, 38 steps)                                     *)
(* ------------------------------------------------------------------------- *)

(* x = m MOD p_384 gives the bound and the node fact *)
let COMB4_MOD_BOUND = prove
 (`!x m. x = m MOD p_384 ==> x < p_384 /\ &x:int = &m rem &p_384`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_REM; MOD_LT_EQ; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let comb4_add_s =
  `bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12]`;;

let COMB4_ADD_CP12 =
  12, `2 EXP 384 * bitval carry_s12 +
       bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12] =
         a + b`,
  (MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
   REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
   REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
               GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
   ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC);;

let COMB4_ADD_CP22 =
  22, `carry_s22 <=>
       p_384 <= bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8; sum_s11;
                                    sum_s12]`,
  (RULE_ASSUM_TAC(REWRITE_RULE[REAL_BITVAL_NOT]) THEN
   MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `384` THEN
   REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
   REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_384;
               GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
   ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[]);;

let COMB4_ADD_FINAL_TAC =
  REWRITE_TAC[p384_comb_add; INT_OF_NUM_ADD] THEN
  MATCH_MP_TAC COMB4_MOD_BOUND THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhand(concl th)) && type_of(lhand(concl th)) = bool_ty)) THEN
  SUBGOAL_THEN
   `~(val (word_add (word (0 + bitval carry_s12))
         (word (bitval (p_384 <= bignum_of_wordlist
            [sum_s3; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12]))):int64) = 0)
              <=>
    p_384 <= a + b` SUBST_ALL_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SIMP_TAC[BITVAL_BOUND; MOD_LT; ADD_EQ_0; BITVAL_EQ_0;
             ARITH_RULE `a <= 1 /\ b <= 1 ==> a + b < 2 EXP 64`] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (can (term_match [] `2 EXP 384 * bitval c + x = a + b`) o concl)) THEN
    MP_TAC(ISPEC `[sum_s3:int64; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12]`
           BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    BOOL_CASES_TAC `carry_s12:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_CASES; ARITH_RULE `m < p /\ n < p ==> m + n < 2 * p`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`a < p_384`; `b < p_384`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[p_384] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (MESON[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]
   `a:num = m + n ==> &m + &n = &a`)) THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REWRITE_TAC[WORD_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_384] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

comb4_register_g "add"
 { kk_acc = None; kk_cps = [COMB4_ADD_CP12; COMB4_ADD_CP22];
   kk_final = COMB4_ADD_FINAL_TAC; kk_le = false };;

(* ------------------------------------------------------------------------- *)
(* mul (mul_p384 of p384_jmixadd_alt.S = bignum_mul_p384_alt, 220 steps):    *)
(* the BIGNUM_MUL_P384_ALT_TAC proof, cut at its claims (steps 150, 188,     *)
(* 207, 220), with m, n = a, b.                                              *)
(* ------------------------------------------------------------------------- *)

let COMB4_BOW6_FLAT = prove
 (`!x0 x1 x2 x3 x4 x5:int64.
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5] =
     val x0 + 2 EXP 64 * val x1 + 2 EXP 128 * val x2 + 2 EXP 192 * val x3 +
     2 EXP 256 * val x4 + 2 EXP 320 * val x5`,
  REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC);;

let COMB4_MUL_CP150 =
  150,
  `a * b =
   bignum_of_wordlist
    [mullo_s9; sum_s28; sum_s52; sum_s77; sum_s102; sum_s128;
     sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150]`,
  (RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
   MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
   REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
   ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC);;

let COMB4_MUL_CP188 =
  188,
  `&(bignum_of_wordlist
      [sum_s180; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185;
       sum_s186; sum_s187; sum_s188]):real =
   &(bignum_of_wordlist
      [mullo_s9; sum_s28; sum_s52; sum_s77; sum_s102; sum_s128]) +
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
   &(bignum_of_wordlist
      [sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150]) +
   &2 pow 384 /\
   val(sum_s188:int64) <= 1 /\
   1 <= bignum_of_wordlist [sum_s186; sum_s187; sum_s188]`,
  (RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
   SUBGOAL_THEN
    `&(bignum_of_wordlist
        [sum_s180; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185;
         sum_s186; sum_s187; sum_s188]):real =
     &(bignum_of_wordlist
        [mullo_s9; sum_s28; sum_s52; sum_s77; sum_s102; sum_s128]) +
     (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
     &(bignum_of_wordlist
        [sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150]) +
     &2 pow 384`
   ASSUME_TAC THENL
    [MATCH_MP_TAC p384_wrap_lemma THEN
     MAP_EVERY EXISTS_TAC [`576`; `carry_s188:bool`; `carry_s179:bool`] THEN
     REPEAT CONJ_TAC THENL
      [REWRITE_TAC[REAL_POS];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       MP_TAC(SPECL [`sum_s141:int64`; `sum_s142:int64`; `sum_s144:int64`;
                     `sum_s146:int64`; `sum_s148:int64`; `sum_s150:int64`]
              p384_shift6_lemma) THEN
       ACCUMULATOR_POP_ASSUM_LIST(fun ths ->
         let ths1,ths2 =
           partition (fun th -> mem `carry_s157:bool` (frees(concl th))) ths in
         MP_TAC(end_itlist CONJ (DECARRY_RULE ths1 @ ths2))) THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       REAL_ARITH_TAC];
     ALL_TAC] THEN
   SUBGOAL_THEN `val(sum_s188:int64) <= 1` ASSUME_TAC THENL
    [REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
     FIRST_ASSUM(MP_TAC o check
      (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
       concl)) THEN
     MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
      [`mullo_s9:int64`; `sum_s28:int64`; `sum_s52:int64`; `sum_s77:int64`;
       `sum_s102:int64`; `sum_s128:int64`; `sum_s141:int64`; `sum_s142:int64`;
       `sum_s144:int64`; `sum_s146:int64`; `sum_s148:int64`;
       `sum_s150:int64`] THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     REAL_ARITH_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN `1 <= bignum_of_wordlist [sum_s186; sum_s187; sum_s188]`
   ASSUME_TAC THENL
    [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN DISCH_TAC THEN
     FIRST_ASSUM(MP_TAC o check
      (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
       concl)) THEN
     MP_TAC(ISPEC
      `[sum_s180:int64; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185]`
      BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
     REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
     FIRST_X_ASSUM(MP_TAC o
       check (fun th -> is_eq(concl th) && rand(concl th) = `0`)) THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     REAL_ARITH_TAC;
     ALL_TAC] THEN
   REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let COMB4_MUL_CP207 =
  207,
  `&(bignum_of_wordlist
      [sum_s202; sum_s203; sum_s204; sum_s205; sum_s206; sum_s207]) +
   &2 pow 384 * &(bitval carry_s207):real =
   &(bignum_of_wordlist
      [sum_s180; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185]) +
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
   &(bignum_of_wordlist [sum_s186; sum_s187; sum_s188])`,
  (RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
   FIRST_ASSUM(fun th ->
     RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
   MP_TAC(SPECL [`sum_s186:int64`; `sum_s187:int64`; `sum_s188:int64`]
           p384_shift3_lemma) THEN
   UNDISCH_TAC `val(sum_s188:int64) <= 1` THEN
   DISCH_THEN(fun bth ->
     ANTS_TAC THENL [MP_TAC bth THEN ARITH_TAC; ALL_TAC] THEN
     ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
       GEN_DECARRY_RULE [REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth])) THEN
   REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
   REAL_ARITH_TAC);;

let COMB4_MUL_FINAL_TAC =
  REWRITE_TAC[p384_comb_mul; INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC COMB4_MOD_BOUND THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhand(concl th) = `a * b`)) THEN
  CONV_TAC(LAND_CONV(REWR_CONV COMB4_BOW6_FLAT)) THEN
  CONV_TAC SYM_CONV THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM] THEN
  MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC
   `&(bignum_of_wordlist
       [sum_s141; sum_s142; sum_s144; sum_s146; sum_s148; sum_s150]) +
    &(bignum_of_wordlist [sum_s186; sum_s187; sum_s188]) - &1 +
    &(bitval carry_s207):int` THEN
  REWRITE_TAC[INT_ABS_NUM; INT_POS] THEN
  REWRITE_TAC[int_eq; int_lt; int_add_th; int_mul_th; int_sub_th;
              int_of_num_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a:real. x = q * p + a /\ (&0 <= a /\ a < p) /\ p < &2 pow 384 /\
             (&0 <= z /\ z < &2 pow 384) /\
             ((&0 <= z /\ z < &2 pow 384) /\ (&0 <= a /\ a < &2 pow 384)
              ==> z = a)
             ==> x = q * p + z /\ z < p`) THEN
  EXISTS_TAC
   `&(bignum_of_wordlist
       [sum_s202; sum_s203; sum_s204; sum_s205; sum_s206; sum_s207]) -
    (&1 - &(bitval carry_s207)) *
    (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1):real` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,6)] THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a + b * c + d`) o
      concl)) THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,3)] THEN
    REWRITE_TAC[p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    FIRST_ASSUM(MP_TAC o check
     (can (term_match [] `1 <= bignum_of_wordlist l`) o concl)) THEN
    MAP_EVERY (fun l -> MP_TAC(ISPEC l BIGNUM_OF_WORDLIST_BOUND_LENGTH))
     [`[sum_s186:int64; sum_s187; sum_s188]`;
      `[sum_s180:int64; sum_s181; sum_s182; sum_s183; sum_s184; sum_s185]`;
      `[sum_s202:int64; sum_s203; sum_s204; sum_s205; sum_s206;
        sum_s207]`] THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    BOOL_CASES_TAC `carry_s207:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_384] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  BOOL_CASES_TAC `carry_s207:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

comb4_register_g "mul"
 { kk_acc = Some((1--157) @ [160;162;164;166;168;170] @ (172--188) @
                 [191;192;194;195;196;197;199;200;201;202;203;204;205;206;207]
                   @
                 (212--217));
   kk_cps = [COMB4_MUL_CP150; COMB4_MUL_CP188; COMB4_MUL_CP207];
   kk_final = COMB4_MUL_FINAL_TAC; kk_le = false };;

(* ------------------------------------------------------------------------- *)
(* sqr (sqr_p384 of p384_jmixadd_alt.S = bignum_sqr_p384_alt, 166 steps):    *)
(* the BIGNUM_SQR_P384_ALT_TAC proof cut at steps 97, 134, 153, 166, n = a.  *)
(* ------------------------------------------------------------------------- *)

let COMB4_SQR_CP97 =
  97,
  `a EXP 2 =
   bignum_of_wordlist
    [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84;
     sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96]`,
  (RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
   EXPAND_TAC "a" THEN
   REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
   ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC);;

let COMB4_SQR_CP134 =
  134,
  `&(bignum_of_wordlist
      [sum_s108; sum_s127; sum_s128; sum_s129; sum_s130; sum_s131;
       sum_s132; sum_s133; sum_s134]):real =
   &(bignum_of_wordlist
      [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84]) +
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
   &(bignum_of_wordlist
      [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96]) +
   &2 pow 384 /\
   val(sum_s134:int64) <= 1`,
  (RULE_ASSUM_TAC(REWRITE_RULE
    [ADD_CLAUSES; VAL_WORD_BITVAL; p384_inc_lemma; p384_sign_lemma]) THEN
   SUBGOAL_THEN
    `&(bignum_of_wordlist
        [sum_s108; sum_s127; sum_s128; sum_s129; sum_s130; sum_s131;
         sum_s132; sum_s133; sum_s134]):real =
     &(bignum_of_wordlist
        [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84]) +
     (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
     &(bignum_of_wordlist
        [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96]) +
     &2 pow 384`
   ASSUME_TAC THENL
    [MATCH_MP_TAC p384_wrap_lemma THEN
     MAP_EVERY EXISTS_TAC [`576`; `carry_s118:bool`; `carry_s134:bool`] THEN
     REPEAT CONJ_TAC THENL
      [REWRITE_TAC[REAL_POS];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       MP_TAC(SPECL [`sum_s86:int64`; `sum_s88:int64`; `sum_s90:int64`;
                     `sum_s92:int64`; `sum_s94:int64`; `sum_s96:int64`]
              p384_shift6_lemma) THEN
       ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       REAL_ARITH_TAC];
     ALL_TAC] THEN
   SUBGOAL_THEN `val(sum_s134:int64) <= 1` ASSUME_TAC THENL
    [SUBGOAL_THEN
      `&(bignum_of_wordlist
          [sum_s108; sum_s127; sum_s128; sum_s129; sum_s130; sum_s131;
           sum_s132; sum_s133; sum_s134]):real < &2 pow 513`
     MP_TAC THENL
      [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
         can (term_match [] `&(bignum_of_wordlist l):real = a`) (concl th) &&
         free_in `sum_s134:int64` (concl th))) THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       REAL_ARITH_TAC];
     ALL_TAC] THEN
   CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let COMB4_SQR_CP153 =
  153,
  `&(bignum_of_wordlist
      [sum_s148; sum_s149; sum_s150; sum_s151; sum_s152; sum_s153]) +
   &2 pow 384 * &(bitval carry_s153):real =
   &(bignum_of_wordlist
      [sum_s108; sum_s127; sum_s128; sum_s129; sum_s130; sum_s131]) +
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
   &(bignum_of_wordlist [sum_s132; sum_s133; sum_s134])`,
  (RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
   FIRST_ASSUM(fun th ->
     RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
   MP_TAC(SPECL [`sum_s132:int64`; `sum_s133:int64`; `sum_s134:int64`]
           p384_shift3_lemma) THEN
   UNDISCH_TAC `val(sum_s134:int64) <= 1` THEN
   DISCH_THEN(fun bth ->
     ANTS_TAC THENL [MP_TAC bth THEN ARITH_TAC; ALL_TAC] THEN
     ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
       GEN_DECARRY_RULE [REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth])) THEN
   REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
   REAL_ARITH_TAC);;

let COMB4_SQR_FINAL_TAC =
  REWRITE_TAC[p384_comb_sqr; INT_OF_NUM_POW] THEN
  MATCH_MP_TAC COMB4_MOD_BOUND THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
                                    lhand(concl th) = `a EXP 2`)) THEN
  CONV_TAC(LAND_CONV(REWR_CONV COMB4_BOW6_FLAT)) THEN
  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s148; sum_s149; sum_s150; sum_s151; sum_s152; sum_s153;
          word(bitval carry_s153)]` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s46; sum_s78; sum_s79; sum_s80; sum_s82; sum_s84;
      sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] + 2 EXP 384 =
    (bignum_of_wordlist
      [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] +
     bignum_of_wordlist [sum_s132; sum_s133; sum_s134]) * p_384 + t /\
    2 EXP 384 <= t + p_384 /\ t < 2 EXP 384 + p_384 /\
    (t < 2 EXP 384 <=> ~carry_s153)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l):real = a`) o concl))) THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `&(bignum_of_wordlist l) + b:real = a`) o concl)) THEN
    UNDISCH_TAC `val(sum_s134:int64) <= 1` THEN
    MAP_EVERY (fun t -> MP_TAC(MATCH_MP (ARITH_RULE
      `n < 2 EXP 64 ==> n <= 18446744073709551615`) (SPEC t VAL_BOUND_64)))
     [`sum_s108:int64`; `sum_s127:int64`; `sum_s128:int64`;
      `sum_s129:int64`; `sum_s130:int64`; `sum_s131:int64`;
      `sum_s132:int64`; `sum_s133:int64`;
      `sum_s148:int64`; `sum_s149:int64`; `sum_s150:int64`;
      `sum_s151:int64`; `sum_s152:int64`; `sum_s153:int64`] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL] THEN
    BOOL_CASES_TAC `carry_s153:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC p384_offset_lemma THEN
  MAP_EVERY EXISTS_TAC
   [`bignum_of_wordlist
      [sum_s86; sum_s88; sum_s90; sum_s92; sum_s94; sum_s96] +
     bignum_of_wordlist [sum_s132; sum_s133; sum_s134]`;
    `t:num`; `carry_s153:bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "t" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_384;
              VAL_WORD_BITVAL] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_CASES_TAC `carry_s153:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

comb4_register_g "sqr"
 { kk_acc = Some((1--97) @ (101--106) @ [108;109;110;112;114;116;118] @
                 (120--125) @ (127--134) @
                 [137;138;140;141;142;143;145;146;147;148;149;150;151;152;153]
                   @
                 (158--163));
   kk_cps = [COMB4_SQR_CP97; COMB4_SQR_CP134; COMB4_SQR_CP153];
   kk_final = COMB4_SQR_FINAL_TAC; kk_le = false };;

(* ------------------------------------------------------------------------- *)
(* half (bignum_half_p384 style, 32 steps): (a + (a odd ? p : 0)) / 2        *)
(* ------------------------------------------------------------------------- *)

let COMB4_HALF_FINAL_TAC =
  REWRITE_TAC[p384_comb_half; INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC COMB4_MOD_BOUND THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_LZERO; WORD_AND_1_BITVAL]) THEN
  SUBGOAL_THEN `bit 0 (a_0:int64) <=> ODD a` SUBST_ALL_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[bignum_of_wordlist; BIT_LSB; ODD_ADD; ODD_MULT; ODD_EXP] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a * (p_384 + 1) DIV 2) MOD p_384 = (if ODD a then a + p_384 else a) DIV 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[MOD_UNIQUE] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN UNDISCH_TAC `a < p_384` THEN ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[CONG_SYM] THEN MATCH_MP_TAC CONG_DIV_COPRIME THEN
    REWRITE_TAC[COPRIME_2; DIVIDES_2; GSYM NOT_ODD] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[p_384; ODD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COND_ID] THEN REWRITE_TAC[COND_RATOR; COND_RAND] THEN
    REWRITE_TAC[COND_ID; NUMBER_RULE
     `(n + p:num == m) (mod p) <=> (n == m) (mod p)`] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `(x * y == 1) (mod n) ==> (a == x * a * y) (mod n)`) THEN
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP 384 * bitval(carry_s14) +
    bignum_of_wordlist [sum_s7; sum_s9; sum_s11; sum_s12; sum_s13; sum_s14] =
    if ODD a then a + p_384 else a`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    EXPAND_TAC "a" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  REWRITE_TAC[MATCH_MP VAL_WORD_SUBWORD_JOIN_64 (ARITH_RULE `1 <= 64`)] THEN
  SIMP_TAC[VAL_WORD_BITVAL; ADD_CLAUSES; bignum_of_wordlist; MULT_CLAUSES;
           BITVAL_BOUND_ALT; MOD_LT; EXP_1] THEN
  ARITH_TAC;;

comb4_register_g "half" { kk_acc = None; kk_cps = [];
  kk_final = COMB4_HALF_FINAL_TAC; kk_le = false };;

(* ------------------------------------------------------------------------- *)
(* nadd (36 steps): p - (a + b) or 2 * p - (a + b); the sum, P - sum with    *)
(* borrow, mask = -(carry + borrow), add mask & P                            *)
(* ------------------------------------------------------------------------- *)

(* an sbc mask from its accumulation fact *)
let COMB4_MASK_LEMMA = prove
 (`!c (s:int64) b. --(&2 pow 64) * &(bitval c) + &(val s):real = -- &(bitval b)
                   ==> s = word_neg(word(bitval b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MP_TAC(ISPEC `s:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let COMB4_NADD_MASK_RHS = prove
 (`!c d. ~(c /\ d)
   ==> &0 - &(bitval c) - &(bitval d):real = -- &(bitval(c \/ d))`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN BOOL_CASES_TAC `d:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let COMB4_NADD_CP12 = let _, tm, tac = COMB4_ADD_CP12 in 12, tm, tac;;

let COMB4_NADD_CP23 =
  23,
  `&(bignum_of_wordlist [sum_s15; sum_s17; sum_s19; sum_s21; sum_s22;
                         sum_s23]):real =
   &2 pow 384 * &(bitval carry_s23) + &p_384 -
   &(bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12]) /\
   (carry_s23 <=>
    p_384 < bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8; sum_s11;
                                sum_s12])`,
  (MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
    [REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
     ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
     REAL_ARITH_TAC;
     DISCH_TAC THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
     FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
     REWRITE_TAC[REAL_POS; REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
     MP_TAC(ISPEC
            `[sum_s15:int64; sum_s17; sum_s19; sum_s21; sum_s22; sum_s23]`
            BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
     REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]);;

let COMB4_NADD_FLAGS_TAC =
  SUBGOAL_THEN `a + b < 2 * p_384` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`a < p_384`; `b < p_384`] THEN
    ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_var(lhand(concl th)) && type_of(lhand(concl th)) = bool_ty)) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check
    (can (term_match [] `2 EXP 384 * bitval c + x = a + b`) o concl)) THEN
  MP_TAC(ISPEC `[sum_s3:int64; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12]`
         BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  BOOL_CASES_TAC `carry_s12:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  REWRITE_TAC[p_384] THEN ARITH_TAC;;

let COMB4_NADD_FINAL_TAC =
  SUBGOAL_THEN
    `~(carry_s12 /\ carry_s23) /\ (p_384 < a + b <=> carry_s12 \/ carry_s23)`
  STRIP_ASSUME_TAC THENL [COMB4_NADD_FLAGS_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `carry_s24:bool` o concl)) THEN
  REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP COMB4_NADD_MASK_RHS th]) THEN
  DISCH_THEN(SUBST_ALL_TAC o MATCH_MP COMB4_MASK_LEMMA) THEN
  SUBGOAL_THEN
   `&2 pow 384 * &(bitval carry_s33) +
    &(bignum_of_wordlist [sum_s26; sum_s28; sum_s30; sum_s31; sum_s32;
                          sum_s33]):real =
    &(bignum_of_wordlist [sum_s15; sum_s17; sum_s19; sum_s21; sum_s22;
                          sum_s23]) +
    &(bitval(carry_s12 \/ carry_s23)) * &p_384`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    REWRITE_TAC[WORD_AND_MASK] THEN
    BOOL_CASES_TAC `carry_s12 \/ carry_s23` THEN
    REWRITE_TAC[BITVAL_CLAUSES; p_384] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_nadd; INT_OF_NUM_ADD; INT_OF_NUM_LE; GSYM NOT_LT] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th ->
    try lhand(concl th) = `p_384 < a + b` with Failure _ -> false)) THEN
  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  MAP_EVERY (fun l -> MP_TAC(ISPEC l BIGNUM_OF_WORDLIST_BOUND_LENGTH))
   [`[sum_s3:int64; sum_s4; sum_s7; sum_s8; sum_s11; sum_s12]`;
    `[sum_s15:int64; sum_s17; sum_s19; sum_s21; sum_s22; sum_s23]`;
    `[sum_s26:int64; sum_s28; sum_s30; sum_s31; sum_s32; sum_s33]`] THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  MAP_EVERY BOOL_CASES_TAC [`carry_s12:bool`; `carry_s23:bool`;
                            `carry_s33:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_of_num_th;
              GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
  REAL_ARITH_TAC;;

comb4_register_g "nadd"
 { kk_acc = None; kk_cps = [COMB4_NADD_CP12; COMB4_NADD_CP23];
   kk_final = COMB4_NADD_FINAL_TAC; kk_le = true };;

(* ------------------------------------------------------------------------- *)
(* red12 (91 steps): a 12-word product-buffer lane mod p_384.                *)
(* T = L + c*H (9 words, steps 17..52), W = c*T_hi (steps 53..65), then      *)
(* T_lo + W and T_lo + W + c computed in parallel and selected on carry.     *)
(* c = 2^384 - p_384 = 2^128 + 2^96 - 2^32 + 1.                              *)
(* ------------------------------------------------------------------------- *)

let COMB4_RED12_CP52 =
  52,
  `&(bignum_of_wordlist [sum_s44; sum_s45; sum_s46; sum_s47; sum_s48; sum_s49;
                         sum_s50; sum_s51; sum_s52]):real =
   &(bignum_of_wordlist [p_0; p_1; p_2; p_3; p_4; p_5]) +
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
   &(bignum_of_wordlist [p_6; p_7; p_8; p_9; p_10; p_11]) /\
   val(sum_s52:int64) <= 1`,
  (RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
   SUBGOAL_THEN
    `&(bignum_of_wordlist [sum_s44; sum_s45; sum_s46; sum_s47; sum_s48;
                           sum_s49;
                           sum_s50; sum_s51; sum_s52]):real =
     &(bignum_of_wordlist [p_0; p_1; p_2; p_3; p_4; p_5]) +
     (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
     &(bignum_of_wordlist [p_6; p_7; p_8; p_9; p_10; p_11])`
   ASSUME_TAC THENL
    [MATCH_MP_TAC p384_wrap_lemma THEN
     MAP_EVERY EXISTS_TAC [`576`; `carry_s52:bool`; `carry_s43:bool`] THEN
     REPEAT CONJ_TAC THENL
      [REWRITE_TAC[REAL_POS];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       MP_TAC(SPECL [`p_6:int64`; `p_7:int64`; `p_8:int64`; `p_9:int64`;
                     `p_10:int64`; `p_11:int64`] p384_shift6_lemma) THEN
       ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       REAL_ARITH_TAC];
     ALL_TAC] THEN
   SUBGOAL_THEN `val(sum_s52:int64) <= 1` ASSUME_TAC THENL
    [REWRITE_TAC[ARITH_RULE `n <= 1 <=> n < 2`; GSYM REAL_OF_NUM_LT] THEN
     FIRST_ASSUM(MP_TAC o check
      (can (term_match
            [] `&(bignum_of_wordlist l):real = a + b * c`) o concl)) THEN
     MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
      [`p_0:int64`; `p_1:int64`; `p_2:int64`; `p_3:int64`; `p_4:int64`;
       `p_5:int64`;
       `p_6:int64`; `p_7:int64`; `p_8:int64`; `p_9:int64`; `p_10:int64`;
         `p_11:int64`] THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     REAL_ARITH_TAC;
     ALL_TAC] THEN
   CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let COMB4_RED12_CP65 =
  65,
  `&(bignum_of_wordlist [sum_s60; sum_s61; sum_s63; sum_s64; sum_s65]):real =
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
   &(bignum_of_wordlist [sum_s50; sum_s51; sum_s52])`,
  (FIRST_ASSUM(fun th ->
               RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP p384_sub_lemma th])) THEN
   MATCH_MP_TAC p384_wrap_lemma THEN
   MAP_EVERY EXISTS_TAC [`320`; `carry_s65:bool`; `carry_s59:bool`] THEN
   REPEAT CONJ_TAC THENL
    [REWRITE_TAC[REAL_POS];
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     BOUNDER_TAC[];
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     BOUNDER_TAC[];
     UNDISCH_TAC `val(sum_s52:int64) <= 1` THEN
     DISCH_THEN(fun bth ->
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth]);
     MP_TAC(SPECL [`sum_s50:int64`; `sum_s51:int64`; `sum_s52:int64`]
            p384_shift3_lemma) THEN
     ANTS_TAC THENL
     [UNDISCH_TAC `val(sum_s52:int64) <= 1` THEN ARITH_TAC; ALL_TAC] THEN
     ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     REAL_ARITH_TAC]);;

let COMB4_RED12_CHAIN_TAC =
  ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[REAL_BITVAL_NOT; bignum_of_wordlist;
              GSYM REAL_OF_NUM_CLAUSES] THEN
  REAL_ARITH_TAC;;

let COMB4_RED12_CP70 =
  70,
  `&(bignum_of_wordlist [sum_s66; sum_s67; sum_s68; sum_s69; sum_s70]) +
   &2 pow 320 * &(bitval carry_s70):real =
   &(bignum_of_wordlist [sum_s60; sum_s61; sum_s63; sum_s64; sum_s65]) +
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1)`,
  COMB4_RED12_CHAIN_TAC;;

let COMB4_RED12_CP76 =
  76,
  `&(bignum_of_wordlist [sum_s71; sum_s72; sum_s73; sum_s74; sum_s75;
                         sum_s76]) +
   &2 pow 384 * &(bitval carry_s76):real =
   &(bignum_of_wordlist [sum_s44; sum_s45; sum_s46; sum_s47; sum_s48;
                         sum_s49]) +
   &(bignum_of_wordlist [sum_s60; sum_s61; sum_s63; sum_s64; sum_s65])`,
  COMB4_RED12_CHAIN_TAC;;

let COMB4_RED12_CP82 =
  82,
  `&(bignum_of_wordlist [sum_s77; sum_s78; sum_s79; sum_s80; sum_s81;
                         sum_s82]) +
   &2 pow 384 * &(bitval carry_s82):real =
   &(bignum_of_wordlist [sum_s44; sum_s45; sum_s46; sum_s47; sum_s48;
                         sum_s49]) +
   &(bignum_of_wordlist [sum_s66; sum_s67; sum_s68; sum_s69; sum_s70])`,
  COMB4_RED12_CHAIN_TAC;;

let COMB4_RED12_FINAL_TAC =
  REWRITE_TAC[p384_comb_mul; INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC COMB4_MOD_BOUND THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
                                          rand(concl th) = `a * b`)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `bignum_of_wordlist [p_6; p_7; p_8; p_9; p_10; p_11] +
              bignum_of_wordlist [sum_s50; sum_s51;
                                  sum_s52] + bitval carry_s82` THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,6)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,3)]) THEN
  MAP_EVERY (fun l -> MP_TAC(ISPEC l BIGNUM_OF_WORDLIST_BOUND_LENGTH))
   [`[sum_s44:int64; sum_s45; sum_s46; sum_s47; sum_s48; sum_s49]`;
    `[p_0:int64; p_1; p_2; p_3; p_4; p_5]`;
    `[p_6:int64; p_7; p_8; p_9; p_10; p_11]`;
    `[sum_s71:int64; sum_s72; sum_s73; sum_s74; sum_s75; sum_s76]`;
    `[sum_s77:int64; sum_s78; sum_s79; sum_s80; sum_s81; sum_s82]`] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY BOOL_CASES_TAC [`carry_s82:bool`; `carry_s70:bool`;
                            `carry_s76:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
  REAL_ARITH_TAC;;

comb4_register_g "red12"
 { kk_acc = None;
   kk_cps = [COMB4_RED12_CP52; COMB4_RED12_CP65; COMB4_RED12_CP70;
             COMB4_RED12_CP76; COMB4_RED12_CP82];
   kk_final = COMB4_RED12_FINAL_TAC; kk_le = false };;

(* ------------------------------------------------------------------------- *)
(* red13 (92 steps): a 13-word product-buffer                                *)
(* lane a * b + c * d (a, b, c, d <= p_384, so the top word is <= 1) mod p.  *)
(* As red12 with H = 7 words: T = L + c*H (steps 18..53, the top carries of  *)
(* the two 7-word chains are 0), W = c*T_hi (steps 54..66, T_hi's top word   *)
(* <= 2), then the parallel T_lo + W / T_lo + W + c and the selection.       *)
(* ------------------------------------------------------------------------- *)

(* 2^32 * H for a 7-word H whose top word is < 2^32 *)
let COMB4_SHIFT7_LEMMA = prove
 (`!h0 h1 h2 h3 h4 h5 h6:int64.
      val h6 < 2 EXP 32
      ==> &(val(word_shl h0 32)) +
          &2 pow 64 *
          &(val(word_subword ((word_join:int64->int64->int128) h1 h0) (32,64)
                :int64)) +
          &2 pow 128 *
          &(val(word_subword ((word_join:int64->int64->int128) h2 h1) (32,64)
                :int64)) +
          &2 pow 192 *
          &(val(word_subword ((word_join:int64->int64->int128) h3 h2) (32,64)
                :int64)) +
          &2 pow 256 *
          &(val(word_subword ((word_join:int64->int64->int128) h4 h3) (32,64)
                :int64)) +
          &2 pow 320 *
          &(val(word_subword ((word_join:int64->int64->int128) h5 h4) (32,64)
                :int64)) +
          &2 pow 384 *
          &(val(word_subword ((word_join:int64->int64->int128) h6 h5) (32,64)
                :int64)):real =
          &2 pow 32 * &(bignum_of_wordlist [h0;h1;h2;h3;h4;h5;h6])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; VAL_WORD_SHL; VAL_WORD_USHR;
           DIMINDEX_64; ARITH_RULE `32 <= 64`] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p384_shl32_lemma] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [t; `4294967296`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(h0:int64)`; `val(h1:int64)`; `val(h2:int64)`;
    `val(h3:int64)`; `val(h4:int64)`; `val(h5:int64)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

(* p384_sub_lemma for a top word < 2^32 *)
let COMB4_SUB_LEMMA2 = prove
 (`!g1 g2:int64.
      val g2 < 2 EXP 32
      ==> &(val(word_sub
             (word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
              :int64)
             g2)):real =
          &(val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64)
                :int64)) -
          &(val g2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `val(g2:int64) <=
    val(word_subword ((word_join:int64->int64->int128) g2 g1) (32,64):int64)`
  ASSUME_TAC THENL
   [SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; ARITH_RULE `32 <= 64`] THEN
    ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[VAL_WORD_SUB_CASES; REAL_OF_NUM_SUB]]);;

(* no carry out of x + y when x <= 1 *)
let COMB4_NOCARRY_LEMMA = prove
 (`!c (s:int64) (x:int64) y.
      &2 pow 64 * &(bitval c) + &(val s):real = &(val x) + &(bitval y) /\
      val x <= 1 ==> ~c`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN BOOL_CASES_TAC `y:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC);;

let COMB4_RED13_CP53 =
  53,
  `&(bignum_of_wordlist [sum_s45; sum_s46; sum_s47; sum_s48; sum_s49; sum_s50;
                         sum_s51; sum_s52; sum_s53]):real =
   &(bignum_of_wordlist [p_0; p_1; p_2; p_3; p_4; p_5]) +
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
   &(bignum_of_wordlist [p_6; p_7; p_8; p_9; p_10; p_11; p_12]) /\
   val(sum_s53:int64) <= 2`,
  (RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
   SUBGOAL_THEN `val(p_12:int64) <= 1` ASSUME_TAC THENL
    [SUBGOAL_THEN `a * b + c * d <= 2 * p_384 EXP 2` MP_TAC THENL
      [MATCH_MP_TAC(ARITH_RULE
        `x <= p * p /\ y <= p * p ==> x + y <= 2 * p EXP 2`) THEN
       CONJ_TAC THEN MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THEN
       FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC] THEN
     FIRST_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> rand(concl th) = `a * b + c * d`)) THEN
     REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(12,1);
                 BIGNUM_OF_WORDLIST_SING] THEN
     MP_TAC(ISPEC `[p_0:int64; p_1; p_2; p_3; p_4; p_5; p_6; p_7; p_8; p_9;
                    p_10; p_11]` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
     REWRITE_TAC[LENGTH; p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN `~carry_s24` (SUBST_ALL_TAC o EQF_INTRO) THENL
    [FIRST_ASSUM(fun th ->
       MATCH_MP_TAC(MATCH_MP
                    (REWRITE_RULE[IMP_CONJ] COMB4_NOCARRY_LEMMA) th)) THEN
     FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN `~carry_s36` (SUBST_ALL_TAC o EQF_INTRO) THENL
    [FIRST_ASSUM(fun th ->
       MATCH_MP_TAC(MATCH_MP
                    (REWRITE_RULE[IMP_CONJ] COMB4_NOCARRY_LEMMA) th)) THEN
     FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN
    `&(bignum_of_wordlist [sum_s45; sum_s46; sum_s47; sum_s48; sum_s49;
                           sum_s50;
                           sum_s51; sum_s52; sum_s53]):real =
     &(bignum_of_wordlist [p_0; p_1; p_2; p_3; p_4; p_5]) +
     (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
     &(bignum_of_wordlist [p_6; p_7; p_8; p_9; p_10; p_11; p_12])`
   ASSUME_TAC THENL
    [MATCH_MP_TAC p384_wrap_lemma THEN
     MAP_EVERY EXISTS_TAC [`576`; `carry_s53:bool`; `carry_s44:bool`] THEN
     REPEAT CONJ_TAC THENL
      [REWRITE_TAC[REAL_POS];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[];
       UNDISCH_TAC `val(p_12:int64) <= 1` THEN
       DISCH_THEN(fun bth ->
         REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
         BOUNDER_TAC[REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth]);
       MP_TAC(SPECL [`p_6:int64`; `p_7:int64`; `p_8:int64`; `p_9:int64`;
                     `p_10:int64`; `p_11:int64`;
                       `p_12:int64`] COMB4_SHIFT7_LEMMA) THEN
       ANTS_TAC THENL
        [UNDISCH_TAC `val(p_12:int64) <= 1` THEN ARITH_TAC; ALL_TAC] THEN
       ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
       REWRITE_TAC[BITVAL_CLAUSES; bignum_of_wordlist;
                   GSYM REAL_OF_NUM_CLAUSES] THEN
       REAL_ARITH_TAC];
     ALL_TAC] THEN
   SUBGOAL_THEN `val(sum_s53:int64) <= 2` ASSUME_TAC THENL
    [REWRITE_TAC[ARITH_RULE `n <= 2 <=> n < 3`; GSYM REAL_OF_NUM_LT] THEN
     FIRST_ASSUM(MP_TAC o check
      (can (term_match
            [] `&(bignum_of_wordlist l):real = a + b * c`) o concl)) THEN
     UNDISCH_TAC `val(p_12:int64) <= 1` THEN
     MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
      [`p_0:int64`; `p_1:int64`; `p_2:int64`; `p_3:int64`; `p_4:int64`;
       `p_5:int64`;
       `p_6:int64`; `p_7:int64`; `p_8:int64`; `p_9:int64`; `p_10:int64`;
         `p_11:int64`] THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     REAL_ARITH_TAC;
     ALL_TAC] THEN
   CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let COMB4_RED13_CP66 =
  66,
  `&(bignum_of_wordlist [sum_s61; sum_s62; sum_s64; sum_s65; sum_s66]):real =
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) *
   &(bignum_of_wordlist [sum_s51; sum_s52; sum_s53])`,
  (FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
     [MATCH_MP COMB4_SUB_LEMMA2
      (MATCH_MP (ARITH_RULE `n <= 2 ==> n < 2 EXP 32`) th)])) THEN
   MATCH_MP_TAC p384_wrap_lemma THEN
   MAP_EVERY EXISTS_TAC [`320`; `carry_s66:bool`; `carry_s60:bool`] THEN
   REPEAT CONJ_TAC THENL
    [REWRITE_TAC[REAL_POS];
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     BOUNDER_TAC[];
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     BOUNDER_TAC[];
     UNDISCH_TAC `val(sum_s53:int64) <= 2` THEN
     DISCH_THEN(fun bth ->
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       BOUNDER_TAC[REWRITE_RULE[GSYM REAL_OF_NUM_LE] bth]);
     MP_TAC(SPECL [`sum_s51:int64`; `sum_s52:int64`; `sum_s53:int64`]
            p384_shift3_lemma) THEN
     ANTS_TAC THENL
     [UNDISCH_TAC `val(sum_s53:int64) <= 2` THEN ARITH_TAC; ALL_TAC] THEN
     ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     REAL_ARITH_TAC]);;

let COMB4_RED13_CP71 =
  71,
  `&(bignum_of_wordlist [sum_s67; sum_s68; sum_s69; sum_s70; sum_s71]) +
   &2 pow 320 * &(bitval carry_s71):real =
   &(bignum_of_wordlist [sum_s61; sum_s62; sum_s64; sum_s65; sum_s66]) +
   (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1)`,
  COMB4_RED12_CHAIN_TAC;;

let COMB4_RED13_CP77 =
  77,
  `&(bignum_of_wordlist [sum_s72; sum_s73; sum_s74; sum_s75; sum_s76;
                         sum_s77]) +
   &2 pow 384 * &(bitval carry_s77):real =
   &(bignum_of_wordlist [sum_s45; sum_s46; sum_s47; sum_s48; sum_s49;
                         sum_s50]) +
   &(bignum_of_wordlist [sum_s61; sum_s62; sum_s64; sum_s65; sum_s66])`,
  COMB4_RED12_CHAIN_TAC;;

let COMB4_RED13_CP83 =
  83,
  `&(bignum_of_wordlist [sum_s78; sum_s79; sum_s80; sum_s81; sum_s82;
                         sum_s83]) +
   &2 pow 384 * &(bitval carry_s83):real =
   &(bignum_of_wordlist [sum_s45; sum_s46; sum_s47; sum_s48; sum_s49;
                         sum_s50]) +
   &(bignum_of_wordlist [sum_s67; sum_s68; sum_s69; sum_s70; sum_s71])`,
  COMB4_RED12_CHAIN_TAC;;

let COMB4_RED13_FINAL_TAC =
  REWRITE_TAC[p384_comb_dot; INT_OF_NUM_MUL; INT_OF_NUM_ADD] THEN
  MATCH_MP_TAC COMB4_MOD_BOUND THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
    (fun th -> rand(concl th) = `a * b + c * d`)) THEN
  SUBGOAL_THEN `bignum_of_wordlist [sum_s51; sum_s52; sum_s53] < 2 EXP 130`
  ASSUME_TAC THENL
   [UNDISCH_TAC `val(sum_s53:int64) <= 2` THEN
    MP_TAC(SPEC `sum_s51:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s52:int64` VAL_BOUND_64) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `bignum_of_wordlist [p_6; p_7; p_8; p_9; p_10; p_11; p_12] +
              bignum_of_wordlist [sum_s51; sum_s52;
                                  sum_s53] + bitval carry_s83` THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,7)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_OF_WORDLIST_SPLIT_RULE(6,3)]) THEN
  MAP_EVERY (fun l -> MP_TAC(ISPEC l BIGNUM_OF_WORDLIST_BOUND_LENGTH))
   [`[sum_s45:int64; sum_s46; sum_s47; sum_s48; sum_s49; sum_s50]`;
    `[p_0:int64; p_1; p_2; p_3; p_4; p_5]`;
    `[p_6:int64; p_7; p_8; p_9; p_10; p_11; p_12]`;
    `[sum_s72:int64; sum_s73; sum_s74; sum_s75; sum_s76; sum_s77]`;
    `[sum_s78:int64; sum_s79; sum_s80; sum_s81; sum_s82; sum_s83]`] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY BOOL_CASES_TAC [`carry_s83:bool`; `carry_s71:bool`;
                            `carry_s77:bool`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_384] THEN
  REAL_ARITH_TAC;;

comb4_register_g "red13"
 { kk_acc = None;
   kk_cps = [COMB4_RED13_CP53; COMB4_RED13_CP66; COMB4_RED13_CP71;
             COMB4_RED13_CP77; COMB4_RED13_CP83];
   kk_final = COMB4_RED13_FINAL_TAC; kk_le = false };;

(* ------------------------------------------------------------------------- *)
(* gdot (408 steps): a * b + c * d mod p_384 on GPRs, with                   *)
(* a, b, c, d <= p_384: the product a * b (steps 1..155, its 12 words        *)
(* stored to the scratch x30+384..479 at 93..158), c * d (159..313), the     *)
(* 13-word sum (314..331, scratch reloaded; the top word of 331, adc x15,    *)
(* xzr, xzr, is abbreviated as sum_s331), then the red13 tail: gdot steps    *)
(* 332..408 are red13 steps 16..92 (16..44 in another order, 45.. at +316)   *)
(* with buffer word p_j = the j-th sum word. The tail's claims and proofs    *)
(* are red13's: COMB4_VIA_RED13_TAC renames the goal into red13's kernel     *)
(* names (dropping the facts outside the tail), runs the red13 tactic and    *)
(* renames the theorem back.                                                 *)
(* ------------------------------------------------------------------------- *)

let comb4_gdot_t13 =
  [314; 315; 317; 318; 320; 321; 323; 324; 326; 327; 329; 330; 331];;

let comb4_gdot_perm =
  [16,332; 17,340; 18,333; 19,334; 20,335; 21,336; 22,337; 23,338; 24,339;
   25,342; 26,341; 27,343; 28,344; 29,345; 30,346; 31,347; 32,348; 33,349;
   34,350; 35,351; 36,352; 37,353; 38,354; 39,355; 40,356; 41,357; 42,358;
   43,359; 44,360];;

let comb4_gdot_step k = if k >= 45 then k + 316 else assoc k comb4_gdot_perm;;
let comb4_gdot_unstep g =
  if g >= 361 then g - 316 else rev_assoc g comb4_gdot_perm;;

(* red13 kernel variable -> gdot kernel variable *)
let comb4_gdot_of_r13 v =
  let n, ty = dest_var v in
  match comb4_stepvar_parse n with
    Some (pre, k) -> mk_var(pre ^ "s" ^ string_of_int (comb4_gdot_step k), ty)
  | None ->
      if String.length n > 2 && String.sub n 0 2 = "p_" then
        let j = int_of_string (String.sub n 2 (String.length n - 2)) in
        mk_var("sum_s" ^ string_of_int (el j comb4_gdot_t13), ty)
      else failwith "comb4_gdot_of_r13";;

(* gdot kernel variable of the red13 tail -> red13 kernel variable *)
let comb4_r13_of_gdot v =
  let n, ty = dest_var v in
  match comb4_stepvar_parse n with
    Some (pre, g) ->
      if g >= 332 && g <= 408 then
        mk_var(pre ^ "s" ^ string_of_int (comb4_gdot_unstep g), ty)
      else if pre = "sum_" then mk_var("p_" ^ string_of_int
                                       (index g comb4_gdot_t13), ty)
      else failwith "comb4_r13_of_gdot"
  | None -> failwith "comb4_r13_of_gdot";;

let comb4_gdot_of_r13_tm tm =
  vsubst (mapfilter (fun v -> comb4_gdot_of_r13 v, v) (frees tm)) tm;;

let comb4_abcd = [`a:num`; `b:num`; `c:num`; `d:num`];;

let COMB4_VIA_RED13_TAC (tac:tactic) : tactic = fun (asl, w) ->
  let fvs = itlist (union o frees o concl o snd) asl (frees w) in
  let ren = mapfilter (fun v -> comb4_r13_of_gdot v, v) fvs in
  let dom = map snd ren @ comb4_abcd in
  if not (subset (frees w) dom) then failwith "COMB4_VIA_RED13_TAC: goal" else
  let kept = filter (fun (_, th) -> subset (frees(concl th)) dom) asl in
  let asl' = map (fun (l, th) -> l, ASSUME(vsubst ren (concl th))) kept in
  let th' = TAC_PROOF((asl', vsubst ren w), tac) in
  let back = map (fun (r, g) -> (g, r)) ren in
  ACCEPT_TAC (INST back th') (asl, w);;

let comb4_gdot_r13_cp (k, claim, tac) =
  comb4_gdot_step k, comb4_gdot_of_r13_tm claim, COMB4_VIA_RED13_TAC tac;;

(* the two products, as COMB4_MUL_CP150 *)
let COMB4_GDOT_PROD_TAC x y =
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  MAP_EVERY EXPAND_TAC [x; y] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

let COMB4_GDOT_CP155 =
  155,
  `a * b =
   bignum_of_wordlist
    [mullo_s11; sum_s30; sum_s55; sum_s82; sum_s108; sum_s133;
     sum_s148; sum_s149; sum_s150; sum_s151; sum_s153; sum_s155]`,
  COMB4_GDOT_PROD_TAC "a" "b";;

let COMB4_GDOT_CP313 =
  313,
  `c * d =
   bignum_of_wordlist
    [mullo_s171; sum_s190; sum_s214; sum_s239; sum_s264; sum_s290;
     sum_s303; sum_s305; sum_s307; sum_s309; sum_s311; sum_s313]`,
  COMB4_GDOT_PROD_TAC "c" "d";;

let COMB4_GDOT_CP331 =
  331,
  `bignum_of_wordlist
    [sum_s314; sum_s315; sum_s317; sum_s318; sum_s320; sum_s321;
     sum_s323; sum_s324; sum_s326; sum_s327; sum_s329; sum_s330;
     sum_s331] =
   a * b + c * d`,
  (FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num` o check
     (fun th -> rand(concl th) = `sum_s331:int64`)) THEN
   REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL; GSYM REAL_OF_NUM_EQ] THEN
   DISCH_TAC THEN
   FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhand(concl th) = `a * b`)) THEN
   FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhand(concl th) = `c * d`)) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
   REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
   ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
   FIRST_X_ASSUM(MP_TAC o check
     (fun th -> rand(concl th) = `&(val(sum_s331:int64)):real`)) THEN
   REAL_ARITH_TAC);;

comb4_abbrev_extra := ("gdot", [331]) ::
  filter (fun (o', _) -> o' <> "gdot") !comb4_abbrev_extra;;

comb4_register_g "gdot"
 { kk_acc = None;
   kk_cps = [COMB4_GDOT_CP155; COMB4_GDOT_CP313; COMB4_GDOT_CP331] @
            map comb4_gdot_r13_cp
              [COMB4_RED13_CP53; COMB4_RED13_CP66; COMB4_RED13_CP71;
               COMB4_RED13_CP77;
               COMB4_RED13_CP83];
   kk_final = COMB4_VIA_RED13_TAC COMB4_RED13_FINAL_TAC; kk_le = false };;

(* ========================================================================= *)
(* Start and close of a region proof whose statement has the shape of the    *)
(* region contracts:                                                         *)
(*                                                                           *)
(*   !vars. hyps ==> ensures arm (\s. pre) (\s. post) frame                  *)
(*                                                                           *)
(* with post = conjuncts outside one existential (PC, memory facts) and      *)
(*                                                                           *)
(*   ?xs. eq_1 /\ .. /\ eq_k /\ bounds /\ memory facts                       *)
(*                                                                           *)
(* where each eq_i is `p384_comb_<f> args = (&x1,..,&xm)` for one of the     *)
(* generated definitions p384_comb_begin1, p384_comb_stage0,                 *)
(* p384_comb_stage1 and p384_comb_last.                                      *)
(*                                                                           *)
(*   COMB4_REGION_INIT_TAC   the start (strip, ENSURES_INIT_TAC "s0")        *)
(*   COMB4_REGION_POST_TAC   after ENSURES_FINAL_STATE_TAC at the end of the *)
(*                        region: solves eq_1 .. eq_k in order by            *)
(*                        COMB_LET_MATCH on the node facts (which gives      *)
(*                        the witnesses xs), the bounds from the bound       *)
(*                        facts, the memory facts by BIGNUM_LEXPAND_CONV     *)
(*                        and the word facts.                                *)
(* ========================================================================= *)

let COMB4_REGION_INIT_TAC : tactic =
  REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0";;

(* the generated definitions the posts use *)
let comb4_comb_defs =
  ["p384_comb_begin1", p384_comb_begin1; "p384_comb_stage0", p384_comb_stage0;
   "p384_comb_stage1", p384_comb_stage1; "p384_comb_last", p384_comb_last];;

let comb4_is_comb_eq c =
  is_eq c &&
  (let f, _ = strip_comb (lhs c) in
   is_const f && can (assoc (fst(dest_const f))) comb4_comb_defs);;

let COMB4_REGION_POST_TAC : tactic = fun ((asl, w) as gl) ->
  let facts = map snd asl in
  let ex = find is_exists (conjuncts w) in
  let xs, body = strip_exists ex in
  let eqs = filter comb4_is_comb_eq (conjuncts body) in
  let solve (inst, ths) e =
    let e' = vsubst inst e in
    let f, args = strip_comb (lhs e') in
    let th = COMB_LET_MATCH
      (assoc (fst(dest_const f)) comb4_comb_defs) args facts in
    let _, tmin, _ = term_match [] (rhs e') (rand(concl th)) in
    inst @ tmin, th :: ths in
  let inst, ths = rev_itlist (fun e acc -> solve acc e) eqs ([], []) in
  let wits = map (fun x -> try rev_assoc x inst
                   with Failure _ ->
                     failwith ("COMB4_REGION_POST_TAC: no witness for " ^
                                               fst(dest_var x))) xs in
  let mem_tac = CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] in
  let one : tactic = fun ((_, w') as g) ->
    if comb4_is_comb_eq w' then
      ACCEPT_TAC (find (fun th -> aconv (concl th) w') ths) g
    else if is_binary "<" w' || is_binary "<=" w' then
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       (REWRITE_TAC[p384_comb_h2; p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
        NO_TAC)) g
    else ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (mem_tac THEN NO_TAC)) g in
  (REPEAT CONJ_TAC THEN
   (fun ((_, w') as g) ->
      if is_exists w' then (MAP_EVERY EXISTS_TAC wits THEN REPEAT CONJ_TAC THEN
                            one) g
      else one g)) gl;;

(* ========================================================================= *)
(* NEON radix-2^28 pair products of the four-table comb: nmul2 (two exact    *)
(* 384x384 products, one per 64-bit lane), and the pair dot nph1 + nph2      *)
(* (lane L = a_L * b_L + c_L * d_L, 13 words per lane).                      *)
(*                                                                           *)
(* Method: symbolic stepping with hooks chosen by the decoded instruction    *)
(* at the pc:                                                                *)
(*  - operand loads: bytes128 facts merged from bytes64 facts;               *)
(*  - after each TBL3/USHL/AND extract: the 4 limbs as int32 atoms with      *)
(*    value facts val e = comb4_neon_limb N m (lemma proved once per         *)
(*    syntactic form by WORD_BLAST and cached);                              *)
(*  - data movement (ZIP/EXT/SHL) and products (UMULL/UMLAL[2]): canonical   *)
(*    lane forms;                                                            *)
(*  - after each column (and its USRA carry): the two 64-bit lanes as atoms  *)
(*    with exact value facts (structural evaluation with bounds);            *)
(*  - the final words: generic carry/pack lemmas, then the exact product.    *)
(* Every instruction is stepped by the focused step COMB4_STEP_TAC execth n, *)
(* which is loaded before this file (after arm/proofs/base.ml).              *)
(* ========================================================================= *)

let comb4_neon_ty128 =
  `:int128` and comb4_neon_ty64 = `:int64` and comb4_neon_ty32 = `:int32`;;

(* ------------------------------------------------------------------------- *)
(* Limbs of a 384-bit number.                                                *)
(* ------------------------------------------------------------------------- *)

let comb4_neon_limb = new_definition
 `comb4_neon_limb (n:num) (m:num) = (n DIV 2 EXP (28 * m)) MOD 2 EXP 28`;;

let COMB4_NEON_LIMB_BOUND = prove
 (`!n m. comb4_neon_limb n m <= 268435455`,
  REWRITE_TAC[comb4_neon_limb] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 28 ==> x <= 268435455`) THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

(* the 384-bit join of six 64-bit words, as in the TBL3 table *)
let comb4_neon_join384 xs =
  match xs with
    [x0;x1;x2;x3;x4;x5] ->
      let j2 a b = mk_comb(mk_comb(`word_join:int64->int64->int128`, a), b) in
      let j256 = mk_comb(mk_comb(`word_join:int128->int128->(256)word`, j2 x3
                                 x2), j2 x1 x0) in
      mk_comb(mk_comb(`word_join:int128->(256)word->(384)word`, j2 x5 x4),
              j256)
  | _ -> failwith "comb4_neon_join384";;

let COMB4_NEON_VAL_JOIN384 = prove
 (`!x0 x1 x2 x3 x4 x5:int64.
     val(word_join (word_join x5 x4:int128)
                   (word_join (word_join x3 x2:int128)
                    (word_join x1 x0:int128):(256)word)
         :(384)word) =
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5]`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_CONV `dimindex(:384)`;
           DIMINDEX_CONV `dimindex(:256)`; DIMINDEX_128; DIMINDEX_64;
             ARITH] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC);;

(* val of limb m of the 384-bit join: one lemma per m (numeral position) *)
let COMB4_NEON_LIMB_VAL =
  let xs = map (fun i ->
                mk_var("x"^string_of_int i, comb4_neon_ty64)) (0--5) in
  let jt = comb4_neon_join384 xs in
  let gen m =
    let el = mk_comb(mk_comb(`word_and:int32->int32->int32`,
               mk_comb(mk_comb(`word_subword:(384)word->num#num->int32`, jt),
                       mk_pair(mk_small_numeral(28*m), `32`))),
               `word 268435455:int32`) in
    let rt = list_mk_comb(`comb4_neon_limb`, [mk_comb(`bignum_of_wordlist`,
                mk_list(xs, comb4_neon_ty64)); mk_small_numeral m]) in
    let tm = list_mk_forall(xs, mk_eq(mk_comb(`val:int32->num`, el), rt)) in
    prove(tm,
      REPEAT GEN_TAC THEN
      REWRITE_TAC[GSYM COMB4_NEON_VAL_JOIN384; comb4_neon_limb] THEN
      SUBGOAL_THEN `word 268435455:int32 = word(2 EXP 28 - 1)` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD; VAL_WORD_SUBWORD] THEN
      REWRITE_TAC[DIMINDEX_32; MOD_MOD_EXP_MIN] THEN
      CONV_TAC NUM_REDUCE_CONV) in
  Array.of_list (map gen (0--13));;

(* the canonical extract result for group r: elements 4r..4r+3, word 0 for
   limbs >= 14 *)
let comb4_neon_extract_rhs xs r =
  let jt = comb4_neon_join384 xs in
  let el m =
    if m >= 14 then `word 0:int32` else
    mk_comb(mk_comb(`word_and:int32->int32->int32`,
      mk_comb(mk_comb(`word_subword:(384)word->num#num->int32`, jt),
              mk_pair(mk_small_numeral(28*m), `32`))),
      `word 268435455:int32`) in
  let j64 a b = mk_comb(mk_comb(`word_join:int32->int32->int64`, a), b) in
  let j128 a b = mk_comb(mk_comb(`word_join:int64->int64->int128`, a), b) in
  j128 (j64 (el(4*r+3)) (el(4*r+2))) (j64 (el(4*r+1)) (el(4*r)));;

let comb4_neon_extract_cache = ref ([] : (term * thm) list);;

let comb4_neon_xvars =
  map (fun i -> mk_var("x"^string_of_int i, comb4_neon_ty64)) (0--5);;

(* |- T = canonical, for the register term T after an extract of group r
   with table words xs (memoized on the generalized form) *)
let comb4_neon_extract_thm xs r t =
  let tg = subst (zip comb4_neon_xvars xs) t in
  let gth =
    try snd(find (fun (k,_) -> aconv k tg) !comb4_neon_extract_cache)
    with Failure _ ->
      let th = WORD_BLAST
        (mk_eq(tg, comb4_neon_extract_rhs comb4_neon_xvars r)) in
      comb4_neon_extract_cache := (tg, th) :: !comb4_neon_extract_cache; th in
  INST (zip xs comb4_neon_xvars) gth;;

(* ------------------------------------------------------------------------- *)
(* Assumption access.                                                        *)
(* ------------------------------------------------------------------------- *)

let comb4_neon_read_comp t =
  match t with
    Comb(Comb(Const("read",_),c),s) -> Some(c, s)
  | _ -> None;;

(* the value of register (component) r in the state s of the goal *)
let comb4_neon_reg_th asl r =
  snd(find (fun (_,th) -> let c = concl th in
     is_eq c && (match comb4_neon_read_comp(lhs c) with Some(c',_) ->
                 c' = r | None -> false)) asl);;
let comb4_neon_reg_val asl r = rhs(concl(comb4_neon_reg_th asl r));;

let comb4_neon_qreg n = mk_const("Q"^string_of_int n, []);;

let comb4_neon_reg_val_any asl r = comb4_neon_reg_val asl r;;

let dest_wj t =
  match t with
    Comb(Comb(Const("word_join",_),h),l) -> h, l
  | _ -> failwith "dest_wj";;

let comb4_neon_cnt = ref 0;;
let comb4_neon_fresh s ty =
  incr comb4_neon_cnt; mk_var(s ^ "_" ^ string_of_int !comb4_neon_cnt, ty);;

(* abbreviate a term by a fresh variable everywhere, forgetting its value
   (no assumption is added; the justification instantiates the variable) *)
let COMB4_NEON_ABBREV_TERM_TAC v tm : tactic = fun (asl, w) ->
  if vfree_in v w || exists (fun (_, a) -> vfree_in v (concl a)) asl
  then failwith
    ("COMB4_NEON_ABBREV_TERM_TAC: not fresh: " ^ string_of_term v) else
  let sb t = subst [v, tm] t in
  let asl' = map (fun (l, a) ->
      if free_in tm (concl a) then (l, ASSUME (sb (concl a))) else
        (l, a)) asl in
  let w' = if free_in tm w then sb w else w in
  (null_meta, [(asl', w')],
   fun i ths -> match ths with
       [th] -> INST [tm, v] th
     | _ -> failwith "COMB4_NEON_ABBREV_TERM_TAC");;

(* drop the assumptions failing p (weakening) *)
let COMB4_NEON_FILTER_ASSUM_TAC p : tactic =
  fun (asl,w) -> ALL_TAC (filter (p o snd) asl, w);;

(* Q register facts *)
let comb4_neon_is_qfact th =
  match concl th with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(q,_)),_)),_) ->
      String.length q >= 2 && q.[0] = 'Q' &&
      (try ignore(int_of_string(String.sub q 1 (String.length q - 1))); true
       with Failure _ -> false)
  | _ -> false;;

(* abbreviate the term t as the fresh atom v after adding the facts ths
   (about t). t is a lane value just made by the current instruction, so it
   occurs only in Q register facts and in ths: only those are rewritten
   (v is fresh by construction, comb4_neon_fresh) *)
let COMB4_NEON_ABBREV_TAC v tm (ths: thm list) : tactic =
  MAP_EVERY ASSUME_TAC ths THEN
  (fun (asl, w) ->
    let cs = map concl ths in
    let sb t = subst [v, tm] t in
    let asl' = map (fun (l, a) ->
        if (comb4_neon_is_qfact a || mem (concl a) cs) && free_in tm (concl a)
        then (l, ASSUME (sb (concl a))) else (l, a)) asl in
    (null_meta, [(asl', w)],
     fun i ths' -> match ths' with
         [th] -> INST [tm, v] th
       | _ -> failwith "COMB4_NEON_ABBREV_TAC"));;

(* the limb atoms of each extract: (dest register, limb m) -> atom *)
let comb4_neon_limbs = ref ([] : ((int * int) * term) list);;

(* "EXTRACT" hook after the AND of group r into register q *)
let COMB4_NEON_EXTRACT_TAC q r : tactic = fun (asl,w as gl) ->
  let words n =
    let h, l = dest_wj (comb4_neon_reg_val asl (comb4_neon_qreg n)) in
      [l; h] in
  let xs = words 22 @ words 23 @ words 24 in
  let qr = comb4_neon_qreg q in
  let rth = comb4_neon_reg_th asl qr in
  let eth = comb4_neon_extract_thm xs r (rhs(concl rth)) in
  let rth' = TRANS rth eth in
  let nv = mk_comb(`bignum_of_wordlist`, mk_list(xs, comb4_neon_ty64)) in
  let el m = let hi, lo = dest_wj (rhs(concl eth)) in
             let e = m - 4 * r in
             let p = if e >= 2 then hi else lo in
             let h2, l2 = dest_wj p in if e mod 2 = 1 then h2 else l2 in
  let ms = filter (fun m -> m < 14) (map (fun e -> 4 * r + e) (0--3)) in
  (* the operand value: rewrite with its value eq when there is one *)
  let veq = try Some(snd(find (fun (_,th) -> let c = concl th in
                       is_eq c && lhs c = nv) asl))
            with Failure _ -> None in
  let tacs = map (fun m ->
      let t = el m in
      let v = comb4_neon_fresh "comb4_neon_e" comb4_neon_ty32 in
      let vth0 = SPECL xs COMB4_NEON_LIMB_VAL.(m) in
      let vth = match veq with
          Some eq -> CONV_RULE (RAND_CONV (LAND_CONV (REWR_CONV eq))) vth0
        | None -> vth0 in
      comb4_neon_limbs := ((q, m), v) :: !comb4_neon_limbs;
      COMB4_NEON_ABBREV_TAC v t [vth]) ms in
  (COMB4_NEON_FILTER_ASSUM_TAC (fun th -> concl th <> concl rth) THEN
   ASSUME_TAC rth' THEN
   EVERY tacs) gl;;

(* ------------------------------------------------------------------------- *)
(* Instruction dispatch.                                                     *)
(* ------------------------------------------------------------------------- *)

(* the decoded instruction at byte offset ofs of the code *)
let comb4_neon_instr_at (execth: thm * thm option array) ofs =
  match (snd execth).(ofs) with
    Some th -> rand(snd(dest_imp(snd(strip_forall(concl th)))))
  | None -> failwith "comb4_neon_instr_at";;

(* the offset of the PC from the code base in the goal (read PC s = word
   (pc + n) or word pc) *)
let comb4_neon_pc_ofs asl =
  let th = snd(find (fun (_,th) -> let c = concl th in
     is_eq c && (match comb4_neon_read_comp(lhs c) with
                   Some(Const("PC",_),_) -> true | _ -> false)) asl) in
  match rand(rhs(concl th)) with
    Comb(Comb(Const("+",_),_),n) -> dest_small_numeral n
  | _ -> 0;;

let comb4_neon_qnum q = match q with
    Const(n,_) when String.length n > 1 && n.[0] = 'Q' ->
      int_of_string (String.sub n 1 (String.length n - 1))
  | _ -> failwith "comb4_neon_qnum";;

(* the memory address of a load/store base + offset in normal form *)
let comb4_neon_addr asl base off =
  let bv = comb4_neon_reg_val_any asl base in
  let t = mk_comb(mk_comb(`word_add:int64->int64->int64`, bv), off) in
  match rhs(concl(TRY_CONV NORMALIZE_RELATIVE_ADDRESS_CONV t)) with
    Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),k)) when k = `0` -> b
  | t' -> t';;

let comb4_neon_is_mem128_at a th =
  match concl th with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
      Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const("bytes128",_),a'))),_)),_)
      -> a' = a
  | _ -> false;;

let comb4_neon_readmem128 a s =
  subst [a, `a:int64`; s, `s:armstate`] `read (memory :> bytes128 a) s`;;

(* add |- read (memory :> bytes128 a) s = word_join hi lo from the two
   bytes64 facts (only those two facts are used) *)
let COMB4_NEON_MERGE128_TAC a : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let tm = comb4_neon_readmem128 a s in
  let th = READ_MEMORY_MERGE_CONV 1 tm in
  let h, l = dest_wj (rhs(concl th)) in
  let fact t =
    snd(find (fun (_,f) -> let c = concl f in is_eq c && lhs c = t) asl) in
  let th' = CONV_RULE (RAND_CONV (BINOP_CONV (fun t ->
     try fact t with Failure _ -> REFL t))) th in
  ASSUME_TAC th' gl;;

(* the operand loads that got a merged bytes128 fact, to be dropped after
   the load *)
let comb4_neon_merged = ref ([] : term list);;

let COMB4_NEON_PRE_LDR_TAC base off : tactic = fun (asl,w as gl) ->
  let a = comb4_neon_addr asl base off in
  if exists (fun (_,th) ->
             comb4_neon_is_mem128_at a th) asl then ALL_TAC gl else
  (comb4_neon_merged := a :: !comb4_neon_merged;
   COMB4_NEON_MERGE128_TAC a gl);;

let COMB4_NEON_POST_LDR_TAC : tactic = fun (asl,w as gl) ->
  if !comb4_neon_merged = [] then ALL_TAC gl else
  let ms = !comb4_neon_merged in
  comb4_neon_merged := [];
  COMB4_NEON_FILTER_ASSUM_TAC (fun th ->
                               not (exists (fun a ->
                                            comb4_neon_is_mem128_at a th) ms))
                                              gl;;

(* the TBL index constants IDX_0..IDX_3 (the constant pool at x29) *)
let comb4_neon_idx_consts =
  map (fun n -> mk_comb(`word:num->int128`, mk_numeral(num_of_string n)))
   ["17342495409399357929392708267840504064";
    "36024664573686175531303471028800327438";
    "54706833737972993133214233789760150812";
    "340282366920938463463315829933201959722"];;

let COMB4_NEON_POST_AND_TAC d : tactic = fun (asl,w as gl) ->
  let r = index (comb4_neon_reg_val asl `Q31`) comb4_neon_idx_consts in
  COMB4_NEON_EXTRACT_TAC (comb4_neon_qnum d) r gl;;

(* ------------------------------------------------------------------------- *)
(* Canonical forms of 128-bit register values: word_join of two 64-bit lane  *)
(* terms with no reducible subwords (lanes of .4s data are themselves        *)
(* word_join of two 32-bit elements), or a numeral.                          *)
(* ------------------------------------------------------------------------- *)

let COMB4_NEON_SPLIT128 = prove
 (`!x:int128. x = word_join (word_subword x (64,64):int64)
                            (word_subword x (0,64):int64)`,
  CONV_TAC WORD_BLAST);;

let COMB4_NEON_ZX128 = prove
 (`!x:int128. (word_zx x:int64) = word_subword x (0,64)`,
  CONV_TAC WORD_BLAST);;

let COMB4_NEON_LANE_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV COMB4_NEON_ZX128 ORELSEC
    REWR_CONV WORD_SUBWORD_AND ORELSEC REWR_CONV WORD_SUBWORD_OR ORELSEC
    WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let COMB4_NEON_CANON_CONV t =
  match t with
    Comb(Comb(Const("word_join",_),_),l) when type_of l = comb4_neon_ty64 ->
      BINOP_CONV COMB4_NEON_LANE_CONV t
  | Comb(Const("word",_),n) when is_numeral n -> REFL t
  | _ -> (REWR_CONV COMB4_NEON_SPLIT128 THENC
          BINOP_CONV COMB4_NEON_LANE_CONV) t;;

(* canonicalize the value of register q in the assumptions *)
let COMB4_NEON_CANON_REG_TAC q : tactic = fun (asl,w as gl) ->
  let th = comb4_neon_reg_th asl q in
  let th' = CONV_RULE (RAND_CONV COMB4_NEON_CANON_CONV) th in
  if concl th' = concl th then ALL_TAC gl else
  (COMB4_NEON_FILTER_ASSUM_TAC (fun t -> concl t <> concl th) THEN
   ASSUME_TAC th') gl;;

(* ------------------------------------------------------------------------- *)
(* Exact values of lane terms: |- val t = e and |- val t <= K.               *)
(* ------------------------------------------------------------------------- *)

let COMB4_NEON_NV_ADD64 = prove
 (`!(x:int64) (y:int64) kx ky.
     val x <= kx /\ val y <= ky /\ kx + ky < 2 EXP 64
     ==> val(word_add x y) = val x + val y /\ val(word_add x y) <= kx + ky`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add x y:int64) = val x + val y` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let COMB4_NEON_NV_MUL64 = prove
 (`!(x:int64) (y:int64) kx ky.
     val x <= kx /\ val y <= ky /\ kx * ky < 2 EXP 64
     ==> val(word_mul x y) = val x * val y /\ val(word_mul x y) <= kx * ky`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(x:int64) * val(y:int64) <= kx * ky` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_MULT2]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_mul x y:int64) = val x * val y` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_MUL; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let COMB4_NEON_NV_ZX32 = prove
 (`!(x:int32) kx. val x <= kx
     ==> val(word_zx x:int64) = val x /\ val(word_zx x:int64) <= kx`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_zx (x:int32):int64) = val x` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let COMB4_NEON_NV_SHL32 = prove
 (`!(x:int32) n kx. val x <= kx /\ 2 EXP n * kx < 2 EXP 32
     ==> val(word_shl x n) = 2 EXP n * val x /\
         val(word_shl x n) <= 2 EXP n * kx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP n * val(x:int32) <= 2 EXP n * kx` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_shl x n:int32) = 2 EXP n * val x` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_SHL; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let COMB4_NEON_NV_USHR64 = prove
 (`!(x:int64) n kx. val x <= kx
     ==> val(word_ushr x n) = val x DIV 2 EXP n /\
         val(word_ushr x n) <= kx DIV 2 EXP n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VAL_WORD_USHR] THEN
  ASM_SIMP_TAC[DIV_MONO]);;

let COMB4_NEON_NV_WORD64 = prove
 (`!n. n < 2 EXP 64 ==> val(word n:int64) = n /\ val(word n:int64) <= n`,
  SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; LE_REFL]);;

let comb4_neon_val t = mk_icomb(`val:N word->num`, t);;
(* numeral reductions of bounds, memoized (the same bound pairs recur) *)
let comb4_neon_numred_cache = (Hashtbl.create 4096 : (term, thm) Hashtbl.t);;
let COMB4_NEON_NUMRED_CONV tm =
  try Hashtbl.find comb4_neon_numred_cache tm with Not_found ->
    let th = NUM_REDUCE_CONV tm in Hashtbl.add comb4_neon_numred_cache tm th;
      th;;
let comb4_neon_lt_side tm = EQT_ELIM(COMB4_NEON_NUMRED_CONV tm);;
let comb4_neon_bdred th = CONV_RULE(RAND_CONV COMB4_NEON_NUMRED_CONV) th;;

(* the value facts of atoms: val v = e (expanded at the leaves when the atom
   is a limb, kept as val v otherwise) and val v <= K *)
let comb4_neon_vtab = Hashtbl.create 1000;;   (* atom name -> |- val v = e *)
let comb4_neon_btab = Hashtbl.create 1000;;   (* atom name -> |- val v <= K *)

let comb4_neon_scan asl =
  Hashtbl.reset comb4_neon_vtab; Hashtbl.reset comb4_neon_btab;
  List.iter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Const("val",_),(Var(n,_)))),_) ->
        Hashtbl.replace comb4_neon_vtab n th
    | Comb(Comb(Const("<=",_),Comb(Const("val",_),(Var(n,_)))),k)
        when is_numeral k -> Hashtbl.replace comb4_neon_btab n th
    | _ -> ()) asl;;

(* limb atoms: val e = comb4_neon_limb N m, expanded; other atoms kept *)
let comb4_neon_is_limbfact th =
  match rhs(concl th) with
    Comb(Comb(Const("comb4_neon_limb",_),_),_) -> true
  | _ -> false;;

let comb4_neon_atom_bound v =
  let n = fst(dest_var v) in
  try let th = Hashtbl.find comb4_neon_btab n in
    th, dest_numeral(rand(concl th))
  with Not_found ->
    let vth = Hashtbl.find comb4_neon_vtab n in
    if comb4_neon_is_limbfact vth then
      let lb = ISPECL [lhand(rhs(concl vth));
                       rand(rhs(concl vth))] COMB4_NEON_LIMB_BOUND in
      let th = EQ_MP
        (SYM (AP_THM (AP_TERM `(<=):num->num->bool` vth) `268435455`)) lb in
      Hashtbl.replace comb4_neon_btab n th; th, Num.num_of_int 268435455
    else failwith ("comb4_neon_atom_bound: " ^ n);;

(* comb4_neon_nval t = (|- val t = e, |- val t <= K, K) *)
let rec comb4_neon_nval t =
  match t with
    Var(n,_) ->
      let bth, k = comb4_neon_atom_bound t in
      let eth = try let vth = Hashtbl.find comb4_neon_vtab n in
                    if comb4_neon_is_limbfact vth then vth else
                      REFL(comb4_neon_val t)
                with Not_found -> REFL(comb4_neon_val t) in
      eth, bth, k
  | Comb(Comb(Const("word_add",_),x),y) when type_of t = comb4_neon_ty64 ->
      let ex, bx, kx = comb4_neon_nval x and ey, by, ky = comb4_neon_nval y in
      let th0 = SPECL [x; y; mk_numeral kx;
                       mk_numeral ky] COMB4_NEON_NV_ADD64 in
      let th1 = MP th0
        (CONJ bx (CONJ by
                  (comb4_neon_lt_side(rand(rand(lhand(concl th0))))))) in
      let eq = TRANS (CONJUNCT1 th1)
        (MK_COMB(AP_TERM `(+):num->num->num` ex, ey)) in
      let bd = comb4_neon_bdred (CONJUNCT2 th1) in
      eq, bd, dest_numeral(rand(concl bd))
  | Comb(Comb(Const("word_mul",_),x),y) when type_of t = comb4_neon_ty64 ->
      let ex, bx, kx = comb4_neon_nval x and ey, by, ky = comb4_neon_nval y in
      let th0 = SPECL [x; y; mk_numeral kx;
                       mk_numeral ky] COMB4_NEON_NV_MUL64 in
      let th1 = MP th0
        (CONJ bx (CONJ by
                  (comb4_neon_lt_side(rand(rand(lhand(concl th0))))))) in
      let eq = TRANS (CONJUNCT1 th1)
        (MK_COMB(AP_TERM `( * ):num->num->num` ex, ey)) in
      let bd = comb4_neon_bdred (CONJUNCT2 th1) in
      eq, bd, dest_numeral(rand(concl bd))
  | Comb(Const("word_zx",_),x) when type_of x = comb4_neon_ty32 && type_of t =
    comb4_neon_ty64 ->
      let ex, bx, kx = comb4_neon_nval x in
      let th1 = MP (SPECL [x; mk_numeral kx] COMB4_NEON_NV_ZX32) bx in
      TRANS (CONJUNCT1 th1) ex, CONJUNCT2 th1, kx
  | Comb(Comb(Const("word_shl",_),x),n) when is_numeral n && type_of t =
    comb4_neon_ty32 ->
      let ex, bx, kx = comb4_neon_nval x in
      let th0 = SPECL [x; n; mk_numeral kx] COMB4_NEON_NV_SHL32 in
      let th1 = MP th0
        (CONJ bx (comb4_neon_lt_side(rand(lhand(concl th0))))) in
      let eq = TRANS (CONJUNCT1 th1)
        (AP_TERM (rator(rhs(concl(CONJUNCT1 th1)))) ex) in
      let bd = comb4_neon_bdred (CONJUNCT2 th1) in
      eq, bd, dest_numeral(rand(concl bd))
  | Comb(Comb(Const("word_ushr",_),x),n) when is_numeral n && type_of t =
    comb4_neon_ty64 ->
      let ex, bx, kx = comb4_neon_nval x in
      let th1 = MP (SPECL [x; n; mk_numeral kx] COMB4_NEON_NV_USHR64) bx in
      let eq = TRANS (CONJUNCT1 th1)
                 (AP_THM (AP_TERM
                          `(DIV):num->num->num` ex)
                            (rand(rhs(concl(CONJUNCT1 th1))))) in
      let bd = comb4_neon_bdred (CONJUNCT2 th1) in
      eq, bd, dest_numeral(rand(concl bd))
  | Comb(Const("word",_),n) when is_numeral n && type_of t = comb4_neon_ty64 ->
      let th = MP (SPEC n COMB4_NEON_NV_WORD64)
        (comb4_neon_lt_side(mk_binop `(<):num->num->bool` n `2 EXP 64`)) in
      CONJUNCT1 th, CONJUNCT2 th, dest_numeral n
  | _ -> failwith ("comb4_neon_nval: " ^ string_of_term t);;

(* the lane atoms created by the instance, in order: (name, lane term) *)
let comb4_neon_lane_atoms = ref ([] : term list);;

(* atomize the lanes of register q that are not atoms *)
let COMB4_NEON_ATOM_LANES_TAC q : tactic = fun (asl,w as gl) ->
  let v = comb4_neon_reg_val asl q in
  match v with
    Comb(Comb(Const("word_join",_),h),l) when type_of l = comb4_neon_ty64 ->
      let one t : tactic = fun (asl,w as gl) ->
        if is_var t then ALL_TAC gl else
        (comb4_neon_scan asl;
         let eq, bd, _ = comb4_neon_nval t in
         let a = comb4_neon_fresh "comb4_neon_t" comb4_neon_ty64 in
         comb4_neon_lane_atoms := a :: !comb4_neon_lane_atoms;
         COMB4_NEON_ABBREV_TAC a t [eq; bd] gl) in
      (one l THEN one h) gl
  | _ -> ALL_TAC gl;;

(* ------------------------------------------------------------------------- *)
(* Stores: the bytes128 fact of a STR q becomes two bytes64 facts.           *)
(* ------------------------------------------------------------------------- *)

let COMB4_NEON_POST_STR_TAC base off : tactic = fun (asl,w as gl) ->
  let a = comb4_neon_addr asl base off in
  let s = rand w in
  let is128 th = comb4_neon_is_mem128_at a th &&
    (match comb4_neon_read_comp(lhs(concl th)) with Some(_,s') ->
     s' = s | None -> false) in
  match filter (fun (_,th) -> is128 th) asl with
    [_,th] ->
      let th1 = CONV_RULE (READ_MEMORY_SPLIT_CONV 1) th in
      let news = CONJUNCTS
        (CONV_RULE (BINOP_CONV (RAND_CONV COMB4_NEON_LANE_CONV)) th1) in
      (COMB4_NEON_FILTER_ASSUM_TAC (fun th' -> concl th' <> concl th) THEN
       MAP_EVERY ASSUME_TAC news) gl
  | _ -> failwith "COMB4_NEON_POST_STR_TAC: no bytes128 fact";;

(* atomize the lanes of q that are column sums (word_add / word_mul at the
   top, exact values), leaving others (packed words, shifted tops) *)
let comb4_neon_is_sum t =
  match t with
    Comb(Comb(Const(("word_add"|"word_mul"),_),_),_) -> true
  | _ -> false;;

let COMB4_NEON_ATOM_SUMS_TAC q : tactic = fun (asl,w as gl) ->
  let v = comb4_neon_reg_val asl q in
  match v with
    Comb(Comb(Const("word_join",_),h),l) when type_of l = comb4_neon_ty64 ->
      let one t : tactic = fun (asl,w as gl) ->
        if not (comb4_neon_is_sum t) then ALL_TAC gl else
        (comb4_neon_scan asl;
         match (try Some(comb4_neon_nval t) with Failure _ -> None) with
           None -> ALL_TAC gl
         | Some(eq, bd, _) ->
             let a = comb4_neon_fresh "comb4_neon_t" comb4_neon_ty64 in
             comb4_neon_lane_atoms := a :: !comb4_neon_lane_atoms;
             COMB4_NEON_ABBREV_TAC a t [eq; bd] gl) in
      (one l THEN one h) gl
  | _ -> ALL_TAC gl;;

(* ------------------------------------------------------------------------- *)
(* Hooks by instruction class.                                               *)
(* ------------------------------------------------------------------------- *)

let comb4_neon_is_q q = type_of q = `:(armstate,int128)component`;;

let comb4_neon_pre_hook ins : tactic =
  match strip_comb ins with
    Const("arm_LDR",_), [q; base; Comb(Const("Immediate_Offset",_),off)]
      when comb4_neon_is_q q -> COMB4_NEON_PRE_LDR_TAC base off
  | Const("arm_STR",_), [q; _; _] when comb4_neon_is_q q ->
    COMB4_NEON_ATOM_SUMS_TAC q
  | Const("arm_ORR_VEC",_), [_; n; m; _] when n = m ->
    COMB4_NEON_ATOM_LANES_TAC n
  | Const("arm_SLI_VEC",_), [_; n; _; _; _] -> COMB4_NEON_ATOM_LANES_TAC n
  | Const("arm_USHR_VEC",_), [_; n; _; _; _] -> COMB4_NEON_ATOM_LANES_TAC n
  | Const("arm_USRA_VEC",_), [_; n; _; _; _] -> COMB4_NEON_ATOM_LANES_TAC n
  | _ -> ALL_TAC;;

let comb4_neon_post_hook ins : tactic =
  match strip_comb ins with
    Const("arm_LDR",_), [q; _; _] when comb4_neon_is_q q ->
      COMB4_NEON_POST_LDR_TAC THEN COMB4_NEON_CANON_REG_TAC q
  | Const("arm_STR",_), [q; base; Comb(Const("Immediate_Offset",_),off)]
      when comb4_neon_is_q q -> COMB4_NEON_POST_STR_TAC base off
  | Const("arm_AND_VEC",_), [d; _; m; _] when m = `Q30` ->
    COMB4_NEON_POST_AND_TAC d
  | Const(("arm_TBL3"|"arm_USHL_VEC"),_), _ -> ALL_TAC
  | Const("arm_USRA_VEC",_), d::_ -> COMB4_NEON_CANON_REG_TAC d THEN
  COMB4_NEON_ATOM_LANES_TAC d
  | Const(("arm_ZIP1"|"arm_ZIP2"|"arm_EXT"|"arm_MOVI"|"arm_SHL_VEC"|
           "arm_UMULL_VEC"|"arm_UMULL2_VEC"|"arm_UMLAL_VEC"|"arm_UMLAL2_VEC"|
           "arm_ORR_VEC"|"arm_SLI_VEC"|"arm_USHR_VEC"),_), d::_ ->
      COMB4_NEON_CANON_REG_TAC d
  | _ -> failwith
    ("comb4_neon_post_hook: unexpected instruction " ^ string_of_term ins);;

(* ------------------------------------------------------------------------- *)
(* Stepping: the simulator rewrites with all assumptions at every step, so   *)
(* the facts that do not mention the state (value facts and bounds) are      *)
(* hidden during the ARM step; the accumulated MAYCHANGE assumption is       *)
(* periodically replaced by the goal's own frame.                            *)
(* ------------------------------------------------------------------------- *)

let comb4_neon_hideable th =
  let c = concl th in
  not (can (find_term (fun t -> match t with Const("read",_) -> true | _ ->
                       false)) c) &&
  (match c with
     Comb(Comb(Const("=",Tyapp("fun",[ty;_])),_),_) ->
       ty = `:num` || ty = `:int`
   | Comb(Comb(Const(("<="|"<"),_),_),_) -> true
   | _ -> false);;

let COMB4_NEON_HIDE_TAC (tac : tactic) : tactic = fun (asl, w) ->
  let hid, vis = partition (fun (_, th) -> comb4_neon_hideable th) asl in
  let (mvs, gls, just) = tac (vis, w) in
  (mvs, map (fun (a, w') -> (hid @ a, w')) gls, just);;

let comb4_neon_maychange_term t =
  match t with
    Comb(Comb(Comb(Comb(Const(",,",_),_),_),_),_) -> true
  | Comb(Comb(Comb(Const("MAYCHANGE",_),_),_),_) -> true
  | _ -> false;;

let COMB4_NEON_COMPACT_MAYCHANGE_TAC : tactic = fun (asl,w as gl) ->
  match filter (comb4_neon_maychange_term o concl o snd) asl with
    [] -> ALL_TAC gl
  | (_,mth)::_ ->
      let s0 = rand(rator(concl mth)) and sn = rand(concl mth) in
      let _, bod = dest_abs(rand(rator w)) in
      let fr = find comb4_neon_maychange_term (conjuncts bod) in
      let newg = mk_comb(mk_comb(rator(rator fr), s0), sn) in
      if newg = concl mth then ALL_TAC gl else
      (SUBGOAL_THEN newg ASSUME_TAC THENL
        [MONOTONE_MAYCHANGE_TAC;
         COMB4_NEON_FILTER_ASSUM_TAC (fun th -> concl th <> concl mth)]) gl;;

let comb4_neon_compact_every = ref 50;;
let comb4_neon_stepcount = ref 0;;

(* the step: the focused step COMB4_STEP_TAC (default) or the plain s2n step *)
(* ARM_STEPS_TAC with COMB4_NEON_HIDE_TAC (for comparisons)                  *)
let comb4_neon_use_fstep = ref true;;

let COMB4_NEON_ARM_STEP_TAC execth ins n : tactic = fun gl ->
  incr comb4_neon_stepcount;
  ((if !comb4_neon_use_fstep then COMB4_STEP_TAC execth n
    else COMB4_NEON_HIDE_TAC (ARM_STEPS_TAC execth [n])) THEN
   (if !comb4_neon_compact_every > 0 && !comb4_neon_stepcount mod
    !comb4_neon_compact_every = 0
    then COMB4_NEON_HIDE_TAC COMB4_NEON_COMPACT_MAYCHANGE_TAC else ALL_TAC))
      gl;;

let COMB4_NEON_NSTEP_TAC execth n : tactic = fun (asl,w as gl) ->
  let ins = comb4_neon_instr_at execth (comb4_neon_pc_ofs asl) in
  (comb4_neon_pre_hook ins THEN COMB4_NEON_ARM_STEP_TAC execth ins n THEN
   comb4_neon_post_hook ins) gl;;

(* ------------------------------------------------------------------------- *)
(* Final assembly lemmas (generic; the pack and product lemmas are proved    *)
(* once per syntactic form and cached).                                      *)
(* ------------------------------------------------------------------------- *)

let comb4_neon_nexp2 n =
  mk_binop `(EXP):num->num->num` `2` (mk_small_numeral n);;
let comb4_neon_nadd a b = mk_binop `(+):num->num->num` a b;;
let comb4_neon_nmul a b = mk_binop `( * ):num->num->num` a b;;
let comb4_neon_nsum ts = end_itlist comb4_neon_nadd ts;;

(* sum_k 2^(28 k) x_k *)
let comb4_neon_radix28 xs =
  comb4_neon_nsum
    (map (fun (k, x) ->
          if k = 0 then x else comb4_neon_nmul (comb4_neon_nexp2 (28 * k)) x)
               (zip (0--(length xs - 1)) xs));;

let comb4_neon_e28 = `2 EXP 28`;;
let comb4_neon_ndiv a b = mk_binop `(DIV):num->num->num` a b;;
let comb4_neon_nmod a b = mk_binop `(MOD):num->num->num` a b;;
let comb4_neon_val64 t = mk_comb(`val:int64->num`, t);;

(* sum_k<26 2^(28 k) x_k + 2^728 x_26: the top term split off *)
let comb4_neon_radix28s xs =
  let xs26, x26 = chop_list 26 xs in
  comb4_neon_nadd (comb4_neon_radix28 xs26)
    (comb4_neon_nmul (comb4_neon_nexp2 728) (hd x26));;

(* the digit decomposition n = sum_m<14 2^(28 m) comb4_neon_limb n m,
   n < 2^392 *)
let COMB4_NEON_DIV_STEP = prove
 (`!n m. n DIV 2 EXP (28 * m) =
         comb4_neon_limb n m + 2 EXP 28 * n DIV 2 EXP (28 * (m + 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[comb4_neon_limb; LEFT_ADD_DISTRIB; MULT_CLAUSES; EXP_ADD;
              GSYM DIV_DIV] THEN
  MESON_TAC[DIVISION_SIMP; ADD_SYM]);;

let comb4_neon_limbs_of n =
  map (fun m ->
       list_mk_comb(`comb4_neon_limb`, [n; mk_small_numeral m])) (0--13);;

let COMB4_NEON_LIMBS_SUM = prove
 (mk_forall(`n:num`, mk_imp(`n < 2 EXP 392`,
    mk_eq(comb4_neon_radix28 (comb4_neon_limbs_of `n:num`), `n:num`))),
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(end_itlist CONJ (map (fun m -> CONV_RULE NUM_REDUCE_CONV
     (SPECL [`n:num`; mk_small_numeral m] COMB4_NEON_DIV_STEP)) (0--13))) THEN
  SUBGOAL_THEN `n DIV 2 EXP 392 = 0` MP_TAC THENL
   [ASM_SIMP_TAC[DIV_LT]; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM DIV_1] THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let COMB4_NEON_LIMBS_SUM_384 = prove
 (mk_forall(`n:num`, mk_imp(`n < 2 EXP 384`,
    mk_eq(comb4_neon_radix28 (comb4_neon_limbs_of `n:num`), `n:num`))),
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COMB4_NEON_LIMBS_SUM THEN
  FIRST_X_ASSUM(MP_TAC) THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let COMB4_NEON_BOW6_BOUND = prove
 (`!x0 x1 x2 x3 x4 x5:int64.
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5] < 2 EXP 384`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC
         `[x0;x1;x2;x3;x4;x5]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the carry chain: t_0 = z_0, t_k = z_k + t_(k-1) DIV 2^28 *)
let comb4_neon_tv k = mk_var("t" ^ string_of_int k, `:num`);;
let comb4_neon_zv k = mk_var("z" ^ string_of_int k, `:num`);;

let COMB4_NEON_TELESCOPE27 =
  let hyp k =
    if k = 0 then mk_eq(comb4_neon_tv 0, comb4_neon_zv 0)
    else mk_eq(comb4_neon_tv k, comb4_neon_nadd (comb4_neon_zv k)
               (comb4_neon_ndiv (comb4_neon_tv (k-1)) comb4_neon_e28)) in
  let lhs = comb4_neon_radix28s (map (fun k -> if k = 26 then comb4_neon_tv 26
                                       else comb4_neon_nmod
                                         (comb4_neon_tv k) comb4_neon_e28)
                                           (0--26))
  and rhs = comb4_neon_radix28 (map comb4_neon_zv (0--26)) in
  let stmt = list_mk_forall(map comb4_neon_tv (0--26) @ map comb4_neon_zv
                            (0--26),
    mk_imp(list_mk_conj (map hyp (0--26)), mk_eq(lhs, rhs))) in
  prove(stmt,
    REPEAT GEN_TAC THEN
    MAP_EVERY (fun k ->
               MP_TAC(SPECL [comb4_neon_tv k;
                             comb4_neon_e28] (CONJUNCT1 DIVISION_SIMP)))
                               (0--25) THEN
    MAP_EVERY (fun k ->
      SPEC_TAC(comb4_neon_ndiv
               (comb4_neon_tv k) comb4_neon_e28,
                 mk_var("q" ^ string_of_int k, `:num`)) THEN
      SPEC_TAC(comb4_neon_nmod
               (comb4_neon_tv k) comb4_neon_e28,
                 mk_var("r" ^ string_of_int k, `:num`))) (0--25) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT GEN_TAC THEN ARITH_TAC);;

(* 12 words: the top carry is < 2^40 since the product is < 2^768 *)
let COMB4_NEON_FIN12 = prove
 (`!r t a b. r + 2 EXP 728 * t = a * b /\ a < 2 EXP 384 /\ b < 2 EXP 384
             ==> r + 2 EXP 728 * t MOD 2 EXP 40 = a * b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a * b < 2 EXP 384 * 2 EXP 384` MP_TAC THENL
   [MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN `t < 2 EXP 40` (fun th -> SIMP_TAC[MOD_LT; th]) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Words: joins, subwords and the 27-piece pack.                             *)
(* ------------------------------------------------------------------------- *)

let comb4_neon_wsize t =
  Num.int_of_num (dest_finty (hd(snd(dest_type(type_of t)))));;
let comb4_neon_wty n = mk_type("word", [mk_finty (Num.num_of_int n)]);;

let comb4_neon_mk_join h l =
  let m = comb4_neon_wsize h and n = comb4_neon_wsize l in
  mk_comb(mk_comb(mk_const("word_join",
     [mk_finty (Num.num_of_int m), `:M`;
      mk_finty (Num.num_of_int n), `:N`;
      mk_finty (Num.num_of_int (m + n)), `:P`]), h), l);;

(* right-nested join of a list given low part first: [x0; x1; ...] *)
let comb4_neon_join_list xs =
  let rec go acc l =
    match l with [] -> acc | x :: r -> go (comb4_neon_mk_join x acc) r in
  match xs with [] -> failwith "comb4_neon_join_list" | x :: r -> go x r;;

let comb4_neon_mk_subword t pos len =
  let n = comb4_neon_wsize t in
  mk_comb(mk_comb(mk_const("word_subword",
     [mk_finty (Num.num_of_int n), `:M`;
      mk_finty (Num.num_of_int len), `:N`]), t),
     mk_pair(mk_small_numeral pos, mk_small_numeral len));;

let comb4_neon_mk_zx t n =
  mk_comb(mk_const("word_zx",
                   [mk_finty (Num.num_of_int (comb4_neon_wsize t)), `:M`;
                               mk_finty (Num.num_of_int n), `:N`]), t);;

let comb4_neon_mk_val t =
  mk_comb(mk_const("val",
                   [mk_finty (Num.num_of_int
                              (comb4_neon_wsize t)), `:N`]), t);;

(* val (word_join h l) = 2 EXP n * val h + val l *)
let COMB4_NEON_VAL_JOIN_CONV tm =
  let th = PART_MATCH (lhand o rand) VAL_WORD_JOIN_SIMPLE tm in
  let side = lhand (concl th) in
  let sth = EQT_ELIM ((DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) side) in
  CONV_RULE (RAND_CONV (DEPTH_CONV DIMINDEX_CONV)) (MP th sth);;

let comb4_neon_xv k = mk_var("x" ^ string_of_int k, `:int64`);;
let comb4_neon_bow tms =
  mk_comb(`bignum_of_wordlist`, mk_list(tms, `:int64`));;

let comb4_neon_bow_join_thm n =
  let xs = map comb4_neon_xv (0--(n-1)) in
  prove(list_mk_forall(xs, mk_eq(comb4_neon_mk_val
                                 (comb4_neon_join_list xs), comb4_neon_bow
                                   xs)),
    REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV COMB4_NEON_VAL_JOIN_CONV) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC);;

let COMB4_NEON_DIGIT64_STEP = prove
 (`!n m. (n DIV 2 EXP m) MOD 2 EXP 64 + 2 EXP 64 * n DIV 2 EXP (m + 64) =
         n DIV 2 EXP m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  MESON_TAC[DIVISION_SIMP; ADD_SYM]);;

(* bignum_of_wordlist [word_subword J (64 j,64) | j < n] = val J,
   for J:(64 n)word *)
let comb4_neon_bow_subwords_thm n =
  let jv = mk_var("J", comb4_neon_wty (64 * n)) in
  let subs = map (fun j -> comb4_neon_mk_subword jv (64 * j) 64) (0--(n-1)) in
  let vj = comb4_neon_mk_val jv in
  let steps = map (fun j -> CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)
                     (SPECL [vj;
                             mk_small_numeral
                               (64 * j)] COMB4_NEON_DIGIT64_STEP))
                                 (0--(n-2)) in
  let top = mk_small_numeral (64 * (n - 1)) in
  let topth = prove
   (mk_eq(comb4_neon_nmod
          (comb4_neon_ndiv vj
           (mk_binop `(EXP):num->num->num` `2` top)) `2 EXP 64`,
          comb4_neon_ndiv vj (mk_binop `(EXP):num->num->num` `2` top)),
    MATCH_MP_TAC MOD_LT THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPEC jv VAL_BOUND) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
  prove(mk_forall(jv, mk_eq(comb4_neon_bow subs, vj)),
    GEN_TAC THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_SUBWORD; DIMINDEX_64] THEN
    REWRITE_TAC[ARITH_RULE `MIN 64 64 = 64`; MULT_CLAUSES; ADD_CLAUSES] THEN
    REWRITE_TAC[topth] THEN REWRITE_TAC steps THEN
    REWRITE_TAC[EXP; DIV_1]);;

let COMB4_NEON_BOW12_SUBWORDS = comb4_neon_bow_subwords_thm 12;;
let COMB4_NEON_BOW13_SUBWORDS = comb4_neon_bow_subwords_thm 13;;

(* the 27-piece join of the column words T_0..T_26: pieces word_subword T_k
   (0,28) (k < 26) and the top piece word_subword T_26 (0,40) (nw = 12) or
   word_zx T_26 : (104)word (nw = 13) *)
let comb4_neon_Tv k = mk_var("T" ^ string_of_int k, `:int64`);;

let comb4_neon_j27 nw ts =
  let ps = map (fun k -> comb4_neon_mk_subword (el k ts) 0 28) (0--25) in
  let last = if nw = 12 then comb4_neon_mk_subword (el 26 ts) 0 40
             else comb4_neon_mk_zx (el 26 ts) 104 in
  comb4_neon_join_list (ps @ [last]);;

let comb4_neon_vj27_rhs nw ts =
  let ps = map (fun k ->
                comb4_neon_nmod (comb4_neon_val64 (el k ts)) comb4_neon_e28)
                  (0--25) in
  let last = if nw = 12 then comb4_neon_nmod
    (comb4_neon_val64 (el 26 ts)) `2 EXP 40`
             else comb4_neon_val64 (el 26 ts) in
  comb4_neon_radix28s (ps @ [last]);;

let comb4_neon_val_j27_thm nw =
  let ts = map comb4_neon_Tv (0--26) in
  prove(list_mk_forall(ts, mk_eq(comb4_neon_mk_val
                                 (comb4_neon_j27 nw ts), comb4_neon_vj27_rhs nw
                                   ts)),
    REPEAT GEN_TAC THEN
    CONV_TAC(LAND_CONV(TOP_DEPTH_CONV COMB4_NEON_VAL_JOIN_CONV)) THEN
    REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_64] THEN
    (if nw = 13 then
       SIMP_TAC[VAL_WORD_ZX; DIMINDEX_64; DIMINDEX_CONV `dimindex(:104)`;
                ARITH]
     else ALL_TAC) THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
    REWRITE_TAC[ARITH_RULE `MIN 28 28 = 28 /\ MIN 40 40 = 40`; EXP; DIV_1] THEN
    ARITH_TAC);;

let COMB4_NEON_VAL_J27_12 = comb4_neon_val_j27_thm 12;;
let COMB4_NEON_VAL_J27_13 = comb4_neon_val_j27_thm 13;;

(* ------------------------------------------------------------------------- *)
(* Per-form lemmas (cached): the pack of the stored words and the product    *)
(* of the column sums.                                                       *)
(* ------------------------------------------------------------------------- *)

let comb4_neon_list_eq ty ths =
  let cons = mk_const("CONS", [ty, aty]) and nil = mk_const("NIL",
      [ty, aty]) in
  itlist (fun th acc -> MK_COMB(AP_TERM cons th, acc)) ths (REFL nil);;

let comb4_neon_pack_cache = ref ([] : ((int * term list) * thm) list);;

(* |- bignum_of_wordlist ws = comb4_neon_vj27_rhs nw ts, for the stored words
   ws of a lane (nw = 12 or 13) whose column words are ts = [T_0; ...; T_26] *)
let comb4_neon_pack_thm nw ws ts =
  let tvs = map comb4_neon_Tv (0--26) in
  let ws' = map (subst (zip tvs ts)) ws in
  let gth =
    try assoc (nw, ws') !comb4_neon_pack_cache with Failure _ ->
      let jt = comb4_neon_j27 nw tvs in
      let wths = map2 (fun j w ->
                       WORD_BLAST (mk_eq(w, comb4_neon_mk_subword jt
                                         (64 * j) 64)))
                      (0--(nw-1)) ws' in
      let lth = AP_TERM
        `bignum_of_wordlist` (comb4_neon_list_eq `:int64` wths) in
      let bth = SPEC jt
        (if nw = 12 then COMB4_NEON_BOW12_SUBWORDS else
         COMB4_NEON_BOW13_SUBWORDS) in
      let vth = SPECL tvs
        (if nw = 12 then COMB4_NEON_VAL_J27_12 else COMB4_NEON_VAL_J27_13) in
      let th = TRANS lth (TRANS bth vth) in
      comb4_neon_pack_cache := ((nw, ws'), th) :: !comb4_neon_pack_cache; th in
  INST (zip ts tvs) gth;;

let comb4_neon_gvar s k = mk_var(s ^ string_of_int k, `:num`);;

let rec comb4_neon_uniq l = match l with
    [] -> []
  | h :: t -> h :: comb4_neon_uniq (filter (fun x -> x <> h) t);;

let comb4_neon_mul_cache = ref ([] : (term * thm) list);;

(* A_i < 2 EXP 384 (i = 0, 1), [radix28 [val c_k] = p] |- radix28 zs = rhs
   where rhs = A_0 * A_1 [+ p in front]: ops = [A_0; A_1] the operands of
   the products (A_0 = A_1 for a square), cs = Some (cvals, p) for the
   second part of a dot (nph2) *)
let comb4_neon_mul_thm zs ops cs =
  let dops = comb4_neon_uniq ops in
  let gops = map (comb4_neon_gvar "comb4_neon_go") (0--(length dops - 1)) in
  let opsub = zip gops dops in
  let gks = map (comb4_neon_gvar "comb4_neon_gk") (0--26) in
  let csub = match cs with
      Some (cv, p) -> zip gks cv @ [`comb4_neon_gp:num`, p]
    | None -> [] in
  let gen t = subst (csub @ opsub) t in
  let zs' = map gen zs in
  let a' = assoc (el 0 ops) (map (fun (g, t) -> t, g) opsub)
  and b' = assoc (el 1 ops) (map (fun (g, t) -> t, g) opsub) in
  let prod = comb4_neon_nmul a' b' in
  let rhs' = match cs with Some _ ->
    comb4_neon_nadd `comb4_neon_gp:num` prod | None -> prod in
  let concl' = mk_eq(comb4_neon_radix28 zs', rhs') in
  let gth =
    try assoc concl' !comb4_neon_mul_cache with Failure _ ->
      let xs i = map (fun m ->
                      mk_var("comb4_neon_x" ^ string_of_int i ^ "_" ^
                             string_of_int m, `:num`))
                     (0--13) in
      let lsub = flat (map2 (fun i g ->
          map2 (fun m x ->
                x, list_mk_comb(`comb4_neon_limb`, [g; mk_small_numeral m]))
               (0--13) (xs i)) (0--(length gops - 1)) gops) in
      let zs'' = map (subst lsub) zs' in
      let r g = comb4_neon_radix28 (xs (index g gops)) in
      let polyr0 = comb4_neon_nmul (r a') (r b') in
      let polyr =
        match cs with Some _ ->
          comb4_neon_nadd (comb4_neon_radix28 gks) polyr0 | None -> polyr0 in
      let pth = NUM_RING (mk_eq(comb4_neon_radix28 zs'', polyr)) in
      let pth' = INST (map (fun (x, l) -> l, x) lsub) pth in
      let lths = map (fun g ->
                      UNDISCH (SPEC g COMB4_NEON_LIMBS_SUM_384)) gops in
      let sths = match cs with
          Some _ -> [ASSUME
                     (mk_eq(comb4_neon_radix28 gks, `comb4_neon_gp:num`))] |
                       None -> [] in
      let th = CONV_RULE (RAND_CONV (PURE_REWRITE_CONV (lths @ sths))) pth' in
      if concl th <> concl' then failwith "comb4_neon_mul_thm: unexpected form"
        else
      (comb4_neon_mul_cache := (concl', th) :: !comb4_neon_mul_cache; th) in
  INST (map (fun (g, t) -> t, g) (csub @ opsub)) gth;;

(* ------------------------------------------------------------------------- *)
(* Lanes: from the stored words of a lane to its exact value.                *)
(* ------------------------------------------------------------------------- *)

(* value eqs of the operands captured at the start of a node (the driver
   sets them; used when the goal no longer has them) *)
let comb4_neon_extra_veqs = ref ([] : thm list);;

(* |- A < 2 EXP 384 for an operand A of the limb facts: A is a value
   variable (or constant) with a value eq, or a bignum_of_wordlist *)
let comb4_neon_opbound asl a =
  match a with
    Comb(Const("bignum_of_wordlist",_), l) ->
      SPECL (dest_list l) COMB4_NEON_BOW6_BOUND
  | _ ->
    let isv th = let c = concl th in
      is_eq c && rhs c = a &&
      (match lhs c with
         Comb(Const("bignum_of_wordlist",_), l) -> length (dest_list l) = 6
       | _ -> false) in
    let veq = try snd(find (isv o snd) asl)
              with Failure _ -> find isv !comb4_neon_extra_veqs in
    CONV_RULE (LAND_CONV (REWR_CONV veq))
      (SPECL (dest_list(rand(lhs(concl veq)))) COMB4_NEON_BOW6_BOUND);;

(* atom name -> |- val v = e *)
let comb4_neon_valtab asl =
  let tbl = Hashtbl.create 1024 in
  List.iter (fun (_, th) -> match concl th with
      Comb(Comb(Const("=",_), Comb(Const("val",_), Var(n,_))), _) ->
        Hashtbl.replace tbl n th
    | _ -> ()) asl;
  tbl;;

(* the predecessor column word: val T = z + val T' DIV 2 EXP 28 *)
let comb4_neon_pred tbl v =
  match rhs(concl(Hashtbl.find tbl (fst(dest_var v)))) with
    Comb(Comb(Const("+",_), _),
         Comb(Comb(Const("DIV",_), Comb(Const("val",_), u)), d))
      when d = comb4_neon_e28 -> Some u
  | _ -> None;;

(* the column words of a lane in order, from the atoms of its stored words *)
let comb4_neon_chain tbl atoms =
  let ps = map (fun v -> v, comb4_neon_pred tbl v) atoms in
  match filter (fun (_, p) -> p = None) ps with
    [t0, _] ->
      let rec go v = match filter (fun (_, p) -> p = Some v) ps with
          [u, _] -> v :: go u
        | [] -> [v]
        | _ -> failwith "comb4_neon_chain: branch" in
      go t0
  | _ -> failwith "comb4_neon_chain: no unique first column";;

(* the operands of the first product found in a column sum *)
let comb4_neon_ops_of z =
  let isl t =
    match t with Comb(Comb(Const("comb4_neon_limb",_),_),_) -> true | _ ->
      false in
  let prods = find_terms (fun t -> match t with
      Comb(Comb(Const("*",_),l),r) -> isl l && can (find_term isl) r
    | _ -> false) z in
  match prods with
    Comb(Comb(_,l),r) :: _ -> [lhand l; lhand(find_term isl r)]
  | _ -> failwith "comb4_neon_ops_of";;

(* the lane theorem |- bignum_of_wordlist ws = rhs, where rhs is a * b
   (nw = 12) or p + c * d (nw = 13, the dot: sumfact gives the column
   words of the first part and their sum fact) *)
let comb4_neon_lane_thm asl tbl nw ws (sumfact : (term list * thm) option) =
  let atoms = comb4_neon_uniq (flat (map frees ws)) in
  let ts = comb4_neon_chain tbl atoms in
  if length ts <> 27 then failwith "comb4_neon_lane_thm: not 27 columns" else
  let facts = map (fun v -> Hashtbl.find tbl (fst(dest_var v))) ts in
  let zs = map2 (fun k th -> let e = rhs(concl th) in
                 if k = 0 then e else lhand e)
                (0--26) facts in
  let pth = comb4_neon_pack_thm nw ws ts in
  let tth = MP
    (INST (map2 (fun k t -> comb4_neon_val64 t, comb4_neon_tv k) (0--26) ts @
                      map2 (fun k z -> z, comb4_neon_zv k) (0--26) zs)
                     (SPEC_ALL COMB4_NEON_TELESCOPE27))
               (end_itlist CONJ facts) in
  let ops = comb4_neon_ops_of (hd zs) in
  let cs = match sumfact with
      Some (cws, sth) -> Some (map comb4_neon_val64 cws, rhs(concl sth))
    | None -> None in
  let mth0 = comb4_neon_mul_thm zs ops cs in
  let mth = itlist PROVE_HYP
              (map (comb4_neon_opbound asl) (comb4_neon_uniq ops) @
               (match sumfact with Some (_, sth) -> [sth] | None ->
                [])) mth0 in
  let eth = TRANS tth mth in
  if nw = 13 then TRANS pth eth else
  let l = lhs(concl eth) in
  let r = lhand l and t = rand(rand l) in
  let a = el 0 ops and b = el 1 ops in
  let fth = MP (SPECL [r; t; a; b] COMB4_NEON_FIN12)
               (CONJ eth (CONJ (comb4_neon_opbound asl a)
                          (comb4_neon_opbound asl b))) in
  TRANS pth fth;;

(* ------------------------------------------------------------------------- *)
(* Completion tactics.                                                       *)
(* ------------------------------------------------------------------------- *)

(* the atoms made by the hooks: the variables comb4_neon_e_<n> (limbs) and
   comb4_neon_t_<n> (lane values) of comb4_neon_fresh *)
let comb4_neon_is_atom v =
  let pre n p = String.length n > String.length p &&
                String.sub n 0 (String.length p) = p in
  match v with
    Var(n,_) -> pre n "comb4_neon_e_" || pre n "comb4_neon_t_"
  | _ -> false;;

(* drop the facts of the node: those mentioning its atoms, and the Q
   register facts (no NEON node reads registers set by another) *)
let COMB4_NEON_CLEANUP_TAC : tactic =
  COMB4_NEON_FILTER_ASSUM_TAC (fun th ->
    not (comb4_neon_is_qfact th) && not
      (exists comb4_neon_is_atom (frees (concl th))));;

(* the bytes64 fact at address a (in the current state) *)
let comb4_neon_mem64_fact asl s a =
  let l = mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,
            mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                                   (int64->byte,int64)component->
                                   (armstate,int64)component`, `memory`),
                    mk_comb(`bytes64`, a))), s) in
  snd(find (fun (_,th) -> let c = concl th in is_eq c && lhs c = l) asl);;

(* address SP + k in normal form *)
let comb4_neon_sp_addr asl k =
  comb4_neon_addr asl `SP` (mk_comb(`word:num->int64`, mk_small_numeral k));;

(* completion of an nmul2 (or the nph2 of a dot) with product buffer at
   sp + pb: lane L words j at sp + pb + 16 j + 8 L become the variables
   name L j, with |- bignum_of_wordlist [...] = a * b (or p + c * d) *)
let COMB4_NEON_PRODUCT_DONE_TAC nw pb (name : int -> int -> term)
                         (sumfacts : (term list * thm) option list) : tactic =
  fun (asl, w as gl) ->
  let s = rand w in
  let tbl = comb4_neon_valtab asl in
  let lane l =
    let ws = map (fun j -> rhs(concl(comb4_neon_mem64_fact asl s
                    (comb4_neon_sp_addr asl (pb + 16 * j + 8 * l)))))
                      (0--(nw-1)) in
    ws, comb4_neon_lane_thm asl tbl nw ws (el l sumfacts) in
  let ws0, th0 = lane 0 and ws1, th1 = lane 1 in
  let abbrevs =
    map2 (fun j w -> COMB4_NEON_ABBREV_TERM_TAC (name 0 j) w) (0--(nw-1)) ws0 @
                map2 (fun j w ->
                      COMB4_NEON_ABBREV_TERM_TAC (name 1 j) w)
                        (0--(nw-1)) ws1 in
  (ASSUME_TAC th0 THEN ASSUME_TAC th1 THEN EVERY abbrevs THEN
   COMB4_NEON_CLEANUP_TAC) gl;;

(* reset the per-node bookkeeping at the start of a node *)
let COMB4_NEON_NODE_START_TAC : tactic = fun gl ->
  comb4_neon_limbs := []; comb4_neon_lane_atoms := []; comb4_neon_merged := [];
    ALL_TAC gl;;

(* |- radix28 [l_k] = radix28 [r_k] from |- l_k = r_k *)
let comb4_neon_radix28_eq ths =
  let terms = map2 (fun k th ->
      if k = 0 then th
      else AP_TERM
        (mk_comb(`( * ):num->num->num`, comb4_neon_nexp2 (28 * k))) th)
    (0--(length ths - 1)) ths in
  end_itlist (fun a b -> MK_COMB(AP_TERM `(+):num->num->num` a, b)) terms;;

(* completion of the first part of a dot (nph1): the column sums of lane L at
   sp + cb + 16 k + 8 L (k < 27) become the variables cname k L with their
   bound facts and the sum fact |- radix28 [val c_0L; ...] = a_L * b_L *)
let COMB4_NEON_PH1_DONE_TAC cb (cname : int -> int -> term) : tactic =
  fun (asl, w as gl) ->
  let s = rand w in
  let tbl = comb4_neon_valtab asl in
  let lane l =
    let cs = map (fun k -> rhs(concl(comb4_neon_mem64_fact asl s
                    (comb4_neon_sp_addr asl (cb + 16 * k + 8 * l)))))
                      (0--26) in
    let vfs = map (fun c -> Hashtbl.find tbl (fst(dest_var c))) cs in
    let zs = map (rhs o concl) vfs in
    let ops = comb4_neon_ops_of (hd zs) in
    let mth = itlist PROVE_HYP
      (map (comb4_neon_opbound asl) (comb4_neon_uniq ops))
                (comb4_neon_mul_thm zs ops None) in
    cs, vfs, TRANS (comb4_neon_radix28_eq vfs) mth in
  let cs0, vf0, s0 = lane 0 and cs1, vf1, s1 = lane 1 in
  let drop = map concl (vf0 @ vf1) in
  (COMB4_NEON_FILTER_ASSUM_TAC (fun th -> not (mem (concl th) drop)) THEN
   ASSUME_TAC s0 THEN ASSUME_TAC s1 THEN
   EVERY (map2 (fun k c ->
                COMB4_NEON_ABBREV_TERM_TAC (cname k 0) c) (0--26) cs0) THEN
   EVERY (map2 (fun k c ->
                COMB4_NEON_ABBREV_TERM_TAC (cname k 1) c) (0--26) cs1) THEN
   COMB4_NEON_CLEANUP_TAC) gl;;

(* completion of the second part of a dot (nph2) with column sums at
   sp + cb and product buffer at sp + pb: lane L = a_L * b_L + c_L * d_L
   (13 words); the column-sum facts are dropped *)
let COMB4_NEON_PH2_DONE_TAC cb pb (name : int -> int -> term) : tactic =
  fun (asl, w as gl) ->
  let s = rand w in
  let lane_sum l =
    let cs = map (fun k -> rhs(concl(comb4_neon_mem64_fact asl s
                    (comb4_neon_sp_addr asl (cb + 16 * k + 8 * l)))))
                      (0--26) in
    let sl = comb4_neon_radix28 (map comb4_neon_val64 cs) in
    let sth = snd(find (fun (_,th) -> let c = concl th in
                        is_eq c && lhs c = sl) asl) in
    cs, sth in
  let cs0, s0 = lane_sum 0 and cs1, s1 = lane_sum 1 in
  let ccs = cs0 @ cs1 in
  (COMB4_NEON_PRODUCT_DONE_TAC 13 pb name [Some (cs0, s0); Some (cs1, s1)] THEN
   COMB4_NEON_FILTER_ASSUM_TAC (fun th ->
     not (exists (fun v -> mem v ccs) (frees (concl th))))) gl;;

(* ========================================================================= *)
(* The driver modes and hooks of the NEON nodes (opcodes nmul2, nph1, nph2)  *)
(* for the region driver COMB4_REGION_TAC; comb4_neon_register_n_modes       *)
(* () registers them. Load after the region driver and the NEON stepping and *)
(* completion tactics.                                                       *)
(*                                                                           *)
(* Mode (each instruction of a node): the pre hook chosen by the decoded     *)
(* instruction at the pc, the step (COMB4_PLAIN_STEP_TAC, as for the G       *)
(* instructions), the post hook. Hook -1 (before the first instruction):     *)
(* capture the operand values (in srcs order) and reset the per-node data.   *)
(* Completion (after the last instruction):                                  *)
(*   nmul2: lane L words at PB + 16 j + 8 L become v<k>_<dst>_<L>_<j> with   *)
(*          bignum_of_wordlist [...] = a_L * b_L   (srcs [a0;b0;a1;b1])      *)
(*   nph1:  column words at CB + 16 c + 8 L become n<k>_c<c>_<L>, with       *)
(*          bounds val n<k>_c<c>_<L> <= K and the sum fact                   *)
(*          comb4_neon_radix28 [val n<k>_c0_L; ...] = a_L * b_L              *)
(*   nph2:  lane words as nmul2 (13 words) with                              *)
(*          bignum_of_wordlist [...] = a_L * b_L + c_L * d_L ("mul")         *)
(*                                   = a_L * b_L + c_L * c_L ("sqr")         *)
(*          (a_L * b_L from the nph1 sum fact, which is dropped)             *)
(* All other facts made by the NEON hooks (atoms, Q register facts) are      *)
(* dropped.                                                                  *)
(* ========================================================================= *)

(* the step of a NEON node instruction: "focused" (default)
   COMB4_PLAIN_STEP_TAC n, the same step as for the G instructions; "plain"
   the s2n step ARM_STEPS_TAC with COMB4_NEON_HIDE_TAC (for comparisons). The
   driver compacts the MAYCHANGE assumption. *)
let comb4_neon_drv_step = ref "focused";;

let COMB4_NEON_DRV_STEP_TAC (nd:comb4_node) i ins n : tactic = fun gl ->
  match !comb4_neon_drv_step with
    "focused" -> COMB4_PLAIN_STEP_TAC n gl
  | _ -> COMB4_NEON_HIDE_TAC (ARM_STEPS_TAC !comb4_execth [n]) gl;;

let COMB4_NEON_MODE_TAC (nd:comb4_node) i n : tactic = fun (asl,w as gl) ->
  let ins = comb4_neon_instr_at !comb4_execth (comb4_neon_pc_ofs asl) in
  (comb4_neon_pre_hook ins THEN COMB4_NEON_DRV_STEP_TAC nd i ins n THEN
   comb4_neon_post_hook ins) gl;;

(* operand values of the node in progress (srcs order, CB excluded) *)
let comb4_neon_drv_ops = ref ([] : term list);;

let comb4_neon_drv_value gl (reg, off) =
  let a = comb4_addr gl (reg, off) in
  comb4_value gl (comb4_mem_words gl a 6);;

let comb4_neon_is_cb s = String.length s > 3 && String.sub s 0 3 = "CB_";;

let COMB4_NEON_DRV_START_TAC (nd:comb4_node) : tactic = fun gl ->
  let srcs = filter (fun s -> not (comb4_neon_is_cb s)) nd.comb4n_srcs in
  let vs = map (fun s -> comb4_neon_drv_value gl (comb4_loc nd s)) srcs in
  comb4_neon_drv_ops := map fst vs;
  comb4_neon_extra_veqs := map snd vs;
  COMB4_NEON_NODE_START_TAC gl;;

(* the sp offset of a buffer location *)
let comb4_neon_drv_spoff gl loc =
  let b, k = comb4_addr gl loc in
  let spv = comb4_regval gl "sp" in
  if b <> spv then failwith "comb4_neon_drv_spoff: buffer not SP-relative" else
    k;;

let comb4_neon_drv_wname (nd:comb4_node) l j =
  mk_var(Printf.sprintf "v%d_%s_%d_%d" nd.comb4n_idx (hd nd.comb4n_dsts) l j,
         `:int64`);;

let comb4_neon_drv_cname (nd:comb4_node) c l =
  mk_var(Printf.sprintf "n%d_c%d_%d" nd.comb4n_idx c l, `:int64`);;

(* replace |- l = e by |- l = e' (e = e' by NUM_RING) *)
let COMB4_NEON_ORIENT_TAC l e' : tactic = fun (asl,w as gl) ->
  let th =
    snd(find (fun (_,th) -> let c = concl th in is_eq c && lhs c = l) asl) in
  let e = rhs(concl th) in
  if e = e' then ALL_TAC gl else
  let eq = NUM_RING (mk_eq(e, e')) in
  (COMB4_NEON_FILTER_ASSUM_TAC (fun th' -> concl th' <> concl th) THEN
   ASSUME_TAC (TRANS th eq)) gl;;

let comb4_neon_mul_tm a b = mk_binop `( * ):num->num->num` a b;;
let comb4_neon_add_tm a b = mk_binop `(+):num->num->num` a b;;

(* expected product of lane l: (a, b) *)
let comb4_neon_drv_lane_ops (nd:comb4_node) l =
  let ops = !comb4_neon_drv_ops in
  if nd.comb4n_opc = "nph2" && nd.comb4n_lane = "sqr" then el l ops, el l ops
  else el (2 * l) ops, el (2 * l + 1) ops;;

let comb4_neon_drv_bow nd nw l =
  mk_comb(`bignum_of_wordlist`,
          mk_list(map (comb4_neon_drv_wname nd l) (0--(nw-1)), `:int64`));;

let COMB4_NEON_DRV_COMPLETE_TAC (nd:comb4_node) : tactic = fun gl ->
  let dst = hd nd.comb4n_dsts in
  let off = comb4_neon_drv_spoff gl (comb4_loc nd dst) in
  let prod l =
    let a, b = comb4_neon_drv_lane_ops nd l in comb4_neon_mul_tm a b in
  match nd.comb4n_opc with
    "nmul2" ->
      (COMB4_NEON_PRODUCT_DONE_TAC 12 off (comb4_neon_drv_wname nd) [None;
          None] THEN
       COMB4_NEON_ORIENT_TAC (comb4_neon_drv_bow nd 12 0) (prod 0) THEN
       COMB4_NEON_ORIENT_TAC (comb4_neon_drv_bow nd 12 1) (prod 1)) gl
  | "nph1" ->
      (* the sum of lane l from the words actually stored at CB + 16 c + 8 l:
         if both lanes compute the same product (srcs [yR; P3; yR; P3])
         their column atoms are the same terms, so lane 1's words get lane
         0's names n<k>_c<c>_0 *)
      let sl gl l =
        let b, k0 = comb4_addr gl (comb4_loc nd dst) in
        comb4_neon_radix28
          (map comb4_neon_val64
           (comb4_mem_words_stride gl (b, k0 + 8 * l) 27 16)) in
      (COMB4_NEON_PH1_DONE_TAC off (comb4_neon_drv_cname nd) THEN
       (fun gl -> (COMB4_NEON_ORIENT_TAC (sl gl 0) (prod 0) THEN
                   COMB4_NEON_ORIENT_TAC (sl gl 1) (prod 1)) gl)) gl
  | "nph2" ->
      let cb = comb4_neon_drv_spoff gl (comb4_loc nd (hd nd.comb4n_srcs)) in
      let fix l : tactic = fun (asl,w as gl) ->
        let bl = comb4_neon_drv_bow nd 13 l in
        let th = snd(find (fun (_,th) ->
                   let c = concl th in is_eq c && lhs c = bl) asl) in
        let p = lhand(rhs(concl th)) in
        COMB4_NEON_ORIENT_TAC bl (comb4_neon_add_tm p (prod l)) gl in
      (COMB4_NEON_PH2_DONE_TAC cb off (comb4_neon_drv_wname nd) THEN fix 0 THEN
       fix 1) gl
  | s -> failwith ("COMB4_NEON_DRV_COMPLETE_TAC: opc " ^ s);;

let COMB4_NEON_HOOK_TAC (nd:comb4_node) i : tactic = fun gl ->
  let len = Array.length nd.comb4n_steps in
  if i = -1 then COMB4_NEON_DRV_START_TAC nd gl
  else if i < len - 1 then ALL_TAC gl
  else (COMB4_NEON_DRV_COMPLETE_TAC nd THEN
        (fun g -> comb4_neon_drv_ops := []; comb4_neon_extra_veqs := [];
         ALL_TAC g)) gl;;

let comb4_neon_register_n_modes () =
  List.iter (fun opc -> comb4_set_mode opc COMB4_NEON_MODE_TAC;
                        comb4_set_hook opc COMB4_NEON_HOOK_TAC)
    ["nmul2"; "nph1"; "nph2"];;

(* the N modes in the driver's mode table *)
comb4_neon_register_n_modes ();;
