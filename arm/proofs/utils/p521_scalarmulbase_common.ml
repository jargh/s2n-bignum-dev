(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared lemmas and tactics for the proofs of the ARM fixed-base scalar     *)
(* multiplications of the P-521 generator by the folded signed comb of       *)
(* common/p521_signed_comb.ml (5 blocks of 7 teeth, spacing 15), loaded by   *)
(*                                                                           *)
(*   arm/proofs/p521_jscalarmulbase.ml                                       *)
(*                                                                           *)
(* and written to be reusable by a radix-2^58 _alt version with the same     *)
(* main code (up to call targets). The code-dependent parts are functions    *)
(* of the code:                                                              *)
(*                                                                           *)
(*  - the scan registers, a record of type p521_hmb_scanregs, and a table    *)
(*    scan interleaved (at instruction granularity) into any straight-line   *)
(*    code, through its description computed by p521_hmb_scan_analyse from  *)
(*    an EXEC, a byte range and the row pointer register. The scan-aware     *)
(*    stepping tactics P521_HMB_SCAN_STEPS_TAC and                           *)
(*    P521_HMB_SCAN_ACCSTEPS_TAC take that description where ARM_STEPS_TAC   *)
(*    and ARM_ACCSTEPS_TAC take an EXEC, numbering the other states as in    *)
(*    the code without the scan;                                             *)
(*  - the main code, through its EXEC (the mc and the code length are read   *)
(*    from it) and byte offsets: P521_HMB_PREP_B_PROVE,                      *)
(*    P521_HMB_DIGITS_PROVE, P521_HMB_SEL_PROVE and                          *)
(*    P521_HMB_STOREENTRY_PROVE prove its lemmas, and P521_HMB_TABLE_TAC     *)
(*    the table lemma;                                                       *)
(*  - general tactics for the main proofs and their safety proofs; those     *)
(*    that depend on the frame of the main body or on the representation     *)
(*    of the accumulator are in the function files.                          *)
(*                                                                           *)
(* A table row is 64 affine entries (x,y) of 144 bytes, nine 16-byte chunks; *)
(* the closed forms of a scan are p521_hmb_scan_ent and p521_hmb_scan_sel,   *)
(* and p521_hmb_sel_entry is the selected entry as a memory read. All names  *)
(* defined here start with P521_HMB_ or p521_hmb_ (and the copied library    *)
(* names), except P521_JSMB_ADD_RETURN_STACK_TAC.                            *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;
needs "common/p521_signed_comb.ml";;
needs "arm/proofs/consttime.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas of the point-operation proofs, as in               *)
(* arm/proofs/p521_jdouble.ml and arm/proofs/p521_jmixadd.ml (identical, so  *)
(* that loading those files too is a benign redefinition).                   *)
(* ------------------------------------------------------------------------- *)
let unilemma0 = prove
 (`x = a MOD p_521 ==> x < p_521 /\ &x = &a rem &p_521`,
  REWRITE_TAC[INT_OF_NUM_REM; p_521] THEN ARITH_TAC);;

let unilemma1 = prove
 (`&x = a rem &p_521 ==> x < p_521 /\ &x = a rem &p_521`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_521] THEN INT_ARITH_TAC);;

let weierstrass_of_affine_p521 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_521)
                           (x rem &p_521,y rem &p_521,&1 rem &p_521) =
   SOME(x rem &p_521,y rem &p_521)`,
  MP_TAC(ISPEC `integer_mod_ring p_521` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_521; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let weierstrass_of_jacobian_p521_add = prove
 (`!P1 P2 x1 y1 z1 x2 y2 z2 x3 y3 z3.
        ~(weierstrass_of_jacobian (integer_mod_ring p_521)
           (x1 rem &p_521,y1 rem &p_521,z1 rem &p_521) =
          weierstrass_of_jacobian (integer_mod_ring p_521)
           (x2 rem &p_521,y2 rem &p_521,z2 rem &p_521)) /\
        jacobian_add_unexceptional nistp521
         (x1 rem &p_521,y1 rem &p_521,z1 rem &p_521)
         (x2 rem &p_521,y2 rem &p_521,z2 rem &p_521) =
        (x3 rem &p_521,y3 rem &p_521,z3 rem &p_521)
        ==> weierstrass_of_jacobian (integer_mod_ring p_521)
                (x1 rem &p_521,y1 rem &p_521,z1 rem &p_521) = P1 /\
            weierstrass_of_jacobian (integer_mod_ring p_521)
                (x2 rem &p_521,y2 rem &p_521,z2 rem &p_521) = P2
            ==> weierstrass_of_jacobian (integer_mod_ring p_521)
                  (x3 rem &p_521,y3 rem &p_521,z3 rem &p_521) =
                group_mul p521_group P1 P2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[nistp521; P521_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ALL_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
      rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_521; b_521] THEN CONV_TAC INT_REDUCE_CONV);;

let represents_p521 = new_definition
 `represents_p521 P (x,y,z) <=>
        x < p_521 /\ y < p_521 /\ z < p_521 /\
        weierstrass_of_jacobian (integer_mod_ring p_521)
         (tripled (modular_decode (576,p_521)) (x,y,z)) = P`;;

let represents2_p521 = new_definition
 `represents2_p521 P (x,y) <=>
        x < p_521 /\ y < p_521 /\
        SOME(paired (modular_decode (576,p_521)) (x,y)) = P`;;

(* ------------------------------------------------------------------------- *)
(* The scan registers. A lookup selects entry bf - 1 of a table row (64      *)
(* entries of 144 bytes, nine 16-byte chunks each) into the selection        *)
(* registers v_acc, ..., v_(acc+8): v_bf holds bf in both lanes, v_one       *)
(* holds 1, v_cnt counts the entries scanned and v_mask is the mask          *)
(* "bf > counter"; the chunks of the entries are loaded into the registers   *)
(* scan_tmp. Every instruction that mentions one of these Q registers, and   *)
(* every addition of an immediate to the row pointer register, is a scan     *)
(* instruction.                                                              *)
(* ------------------------------------------------------------------------- *)

type p521_hmb_scanregs =
  { scan_acc : int; scan_mask : int; scan_cnt : int;
    scan_bf : int; scan_one : int; scan_tmp : int list };;

(* The register Qn. *)

let p521_hmb_qreg n = mk_const("Q" ^ string_of_int n,[]);;

(* ------------------------------------------------------------------------- *)
(* The scan: closed forms of the selected entry.                             *)
(* ------------------------------------------------------------------------- *)

(* Chunk k (k = 0..8, 16 bytes) of entry e (e = 0..63) of a row whose
   9216 bytes, read as a number, are t. *)

let p521_hmb_scan_ent = new_definition
 `p521_hmb_scan_ent (t:num) (e:num) (k:num) : int128 =
    word (t DIV 2 EXP (128 * (9 * e + k)))`;;

(* Chunk k of the selection once entries 0 .. e-1 have been scanned with
   magnitude bf, starting from zero: entry e' replaces it iff bf > e', so
   it is entry MIN bf e - 1, or zero if MIN bf e = 0. A scan that loads
   entry 0 directly into the selection instead of starting from zero gives
   the same once val bf >= 1 (P521_HMB_SCAN_SEL_1). *)

let p521_hmb_scan_sel = new_definition
 `p521_hmb_scan_sel (t:num) (bf:int64) (e:num) (k:num) : int128 =
    if MIN (val bf) e = 0 then word 0
    else p521_hmb_scan_ent t (MIN (val bf) e - 1) k`;;

(* Chunk k of entry e - 1 of the row at tab, in state s. *)

let p521_hmb_sel_entry = new_definition
 `p521_hmb_sel_entry (tab:int64) e k s =
    read (memory :> bytes128 (word_add tab (word(144 * (e - 1) + 16 * k)))) s`;;

(* Chunk k of entry e of a row, read from the 9216 bytes of the row. *)

let P521_HMB_SCAN_READ_BYTES_SLICE16 = prove
 (`!(a:A word) n m s t.
      read (bytes(a,m)) s = t /\ n + 16 <= m
      ==> read (bytes(word_add a (word n),16)) s =
          (t DIV 2 EXP (8 * n)) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add a (word n):A word`; `m - n:num`; `16`;
                 `s:A word->byte`] READ_BYTES_MOD) THEN
  MP_TAC(ISPECL [`a:A word`; `m:num`; `n:num`; `s:A word->byte`]
    READ_BYTES_DIV) THEN
  ASM_SIMP_TAC[ARITH_RULE `n + 16 <= m ==> MIN (m - n) 16 = 16`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * 16 = 128`]);;

let P521_HMB_SCAN_ROW_READ = prove
 (`!(row:int64) t s n e k.
     read (memory :> bytes(row,9216)) s = t /\ 9 * e + k < 576 /\
     n = 144 * e + 16 * k
     ==> read (memory :> bytes128 (word_add row (word n))) s =
         p521_hmb_scan_ent t e k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[p521_hmb_scan_ent] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  MP_TAC(ISPECL [`row:int64`; `144 * e + 16 * k`; `9216`; `read memory s`;
                 `t:num`] P521_HMB_SCAN_READ_BYTES_SLICE16) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]);
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * (144 * e + 16 * k) = 128 * (9 * e + k)`] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_128; MOD_MOD_REFL]);;

let P521_HMB_SCAN_ROW_READ_0 = prove
 (`!(row:int64) t s.
     read (memory :> bytes(row,9216)) s = t
     ==> read (memory :> bytes128 row) s = p521_hmb_scan_ent t 0 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`row:int64`; `t:num`; `s:armstate`; `0`; `0`; `0`]
    P521_HMB_SCAN_ROW_READ) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Normalizing the cmhi mask and the counter: v_bf is word_duplicate bf,
   the counter word_duplicate (word c). *)

let P521_HMB_SCAN_DUP_SUBWORD = prove
 (`!x:int64. word_subword (word_duplicate x:int128) (64,64):int64 = x /\
             word_subword (word_duplicate x:int128) (0,64):int64 = x`,
  CONV_TAC WORD_BLAST);;

let P521_HMB_SCAN_JOIN_SUBWORD = prove
 (`!x y:int64. word_subword (word_join x y:int128) (64,64):int64 = x /\
               word_subword (word_join x y:int128) (0,64):int64 = y`,
  CONV_TAC WORD_BLAST);;

let P521_HMB_SCAN_JOIN_DUP = prove
 (`!x:int64. word_join x x:int128 = word_duplicate x`,
  CONV_TAC WORD_BLAST);;

let P521_HMB_SCAN_CNT_STEP = prove
 (`!a. word_join (word_add (word a) (word 1):int64)
                 (word_add (word a) (word 1):int64):int128 =
       word_duplicate (word (a + 1):int64)`,
  REWRITE_TAC[P521_HMB_SCAN_JOIN_DUP; WORD_ADD]);;

let P521_HMB_SCAN_BIT_MASK = prove
 (`!b (d:int128) (n:int128).
     word_or (word_and d
               (word_not (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))))
             (word_and n (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))) =
     if b then n else d`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_BLAST);;

(* The selection before any entry is zero, and entry 0 loaded directly is
   the selection after one entry. *)

let P521_HMB_SCAN_SEL_0 = prove
 (`!t bf k. p521_hmb_scan_sel t bf 0 k = word 0`,
  REWRITE_TAC[p521_hmb_scan_sel; ARITH_RULE `MIN a 0 = 0`]);;

let P521_HMB_SCAN_SEL_1 = prove
 (`!t bf k. 1 <= val bf
            ==> p521_hmb_scan_ent t 0 k = p521_hmb_scan_sel t bf 1 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_hmb_scan_sel] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= a ==> MIN a 1 = 1`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* One bit instruction: chunk k of the selection and chunk k of entry e
   under the mask for counter e. *)

let P521_HMB_SCAN_SEL_STEP = prove
 (`!t bf e k.
     e < 2 EXP 64
     ==> word_or
          (word_and (p521_hmb_scan_sel t bf e k)
            (word_not
              (word_join
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
               :int128)))
          (word_and (p521_hmb_scan_ent t e k)
              (word_join
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
               :int128)) =
         p521_hmb_scan_sel t bf (e + 1) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P521_HMB_SCAN_BIT_MASK] THEN
  REWRITE_TAC[WORD_UGT; GT] THEN
  SUBGOAL_THEN `val(word e:int64) = e` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_64]; ALL_TAC] THEN
  REWRITE_TAC[p521_hmb_scan_sel] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) = e + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB]];
    SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) = MIN (val bf) e` SUBST1_TAC
    THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

(* After all 64 entries: entry bf - 1, as a memory read. *)

let P521_HMB_SCAN_SEL_64 = prove
 (`!(row:int64) t s bf k.
     read (memory :> bytes(row,9216)) s = t /\
     1 <= val bf /\ val bf <= 64 /\ k < 9
     ==> p521_hmb_scan_sel t bf 64 k = p521_hmb_sel_entry row (val bf) k s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_hmb_scan_sel; p521_hmb_sel_entry] THEN
  SUBGOAL_THEN `MIN (val(bf:int64)) 64 = val bf` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= a ==> ~(a = 0)`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC P521_HMB_SCAN_ROW_READ THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The scan state at each point of a piece of code, by abstract              *)
(* interpretation of its scan instructions in code order. Positions (entry   *)
(* numbers and counter values) are base + j for a symbolic base (a term,     *)
(* e.g. `e`, written e for j = 0 and e + j otherwise) or the numeral j if    *)
(* there is no base. A scan instruction is one of                            *)
(*   ldr q_d, [x_row, #o]          q_d := chunk of the entry at that offset  *)
(*   ldp q_d, q_d', [x_row, #o]    the same for two chunks                   *)
(*                                 (into the selection, d = acc + k: only    *)
(*                                 entry 0 without base, the direct load,    *)
(*                                 giving the selection after one entry)     *)
(*   cmhi v_d, v_bf, v_cnt         v_d := mask "bf > counter"                *)
(*   add v_cnt, v_cnt, v_one       counter := counter + 1                    *)
(*   bit v_d, v_j, v_m             v_d := selection after one more entry,    *)
(*                                 needing d = acc + k, v_d = selection      *)
(*                                 after e entries, v_j = chunk k of entry e *)
(*                                 and v_m = the mask for counter e          *)
(*   add x_row, x_row, #n          row pointer := row pointer + n            *)
(* with v_bf = word_duplicate bf and v_one = word_duplicate (word 1). The    *)
(* row pointer is row + 144 * base + d for a byte offset d. The generated    *)
(* conjuncts mention the variables row (the start of the row), tt (its 9216  *)
(* bytes) and bf, which must be the names used in the goal.                  *)
(* ------------------------------------------------------------------------- *)

type p521_hmb_scan_val =
    P521_hmb_sel of int         (* v_(acc+k) = selection after pos j *)
  | P521_hmb_ent of int * int   (* chunk k of entry pos j *)
  | P521_hmb_mask of int        (* the mask for counter pos j *)
  | P521_hmb_cnt of int         (* counter pos j, word_duplicate (word pos) *)
  | P521_hmb_bf                 (* word_duplicate bf *)
  | P521_hmb_one;;              (* word_duplicate (word 1) *)

(* A scan description: the code (EXEC), the scan registers, the row pointer
   register, the base and the bound assumption (a term such as
   `e + 8 <= 64`, from which the side conditions on positions follow by
   ARITH_RULE; None without base), the scan instructions with their byte
   offsets, and the abstract state before each (states.(p) and ptrs.(p)
   after p scan instructions). *)

type p521_hmb_scan =
  { scan_exec : thm * thm option array;
    scan_regs : p521_hmb_scanregs; scan_row : string;
    scan_base : term option; scan_bound : term option;
    scan_offsets : int array; scan_insts : term array;
    scan_states : (int * p521_hmb_scan_val) list array;
    scan_ptrs : int array };;

let p521_hmb_scan_is_acc regs r = regs.scan_acc <= r && r < regs.scan_acc + 9;;

let p521_hmb_scan_qregs regs =
  (regs.scan_acc--(regs.scan_acc + 8)) @
  [regs.scan_mask; regs.scan_cnt; regs.scan_bf; regs.scan_one] @
  regs.scan_tmp;;

let p521_hmb_scan_is_qreg t =
  match t with
    Const(c,_) ->
      String.length c >= 2 && c.[0] = 'Q' &&
      (try ignore(int_of_string (String.sub c 1 (String.length c - 1))); true
       with _ -> false)
  | _ -> false;;

let p521_hmb_scan_qnum t =
  if p521_hmb_scan_is_qreg t then
    let c = fst(dest_const t) in
    int_of_string (String.sub c 1 (String.length c - 1))
  else failwith "p521_hmb_scan_qnum";;

let p521_hmb_is_scan_inst regs rowreg inst =
  let qs = p521_hmb_scan_qregs regs in
  can (find_term (fun t -> p521_hmb_scan_is_qreg t &&
                           mem (p521_hmb_scan_qnum t) qs)) inst ||
  (match strip_comb inst with
     Const("arm_ADD",_),[Const(d,_);Const(n,_);_] -> d = rowreg && n = rowreg
   | _ -> false);;

let p521_hmb_scan_inst_at execth off =
  if off < 0 || off >= Array.length (snd execth) then None else
  match (snd execth).(off) with
    Some th -> Some (rand (snd (dest_imp (snd (strip_forall (concl th))))))
  | None -> None;;

(* The scan instructions in the byte range [start,stop) of the code, in
   order, as (byte offset, inst). *)

let p521_hmb_scan_instructions regs rowreg execth start stop =
  let rec go off acc =
    if off >= stop then rev acc else
    match p521_hmb_scan_inst_at execth off with
      Some i -> go (off + 4)
                  (if p521_hmb_is_scan_inst regs rowreg i then (off,i)::acc
                   else acc)
    | None -> go (off + 4) acc in
  go start [];;

(* The immediate offset of an addressing mode, and the immediate of an
   add. *)

let p521_hmb_scan_imm tm =
  match tm with
    Comb(Const("word",_),n) -> dest_small_numeral n
  | Comb(Const("iword",_),Comb(Const("int_of_num",_),n)) ->
      dest_small_numeral n
  | _ -> failwith "p521_hmb_scan_imm";;

let p521_hmb_scan_offset tm =
  match tm with
    Comb(Const("Immediate_Offset",_),w) -> p521_hmb_scan_imm w
  | _ -> failwith "p521_hmb_scan_offset: addressing mode";;

(* The abstract effect of one scan instruction on (state, pointer offset);
   it fails on anything not of the forms above. *)

let p521_hmb_scan_update st r v = (r,v) :: filter (fun (r',_) -> r' <> r) st;;

let p521_hmb_scan_get st r =
  try assoc r st with Failure _ ->
    failwith ("p521_hmb_scan: Q" ^ string_of_int r ^ " undefined");;

let p521_hmb_scan_absstep regs rowreg based (st,ptr) inst =
  let f,args = strip_comb inst in
  let opc = fst(dest_const f) in
  let q i = p521_hmb_scan_qnum (el i args) in
  let base_ok i =
    if fst(dest_const(el i args)) <> rowreg
    then failwith "p521_hmb_scan_absstep: load base" else () in
  let load st d off =
    let a = ptr + off in
    let j = a / 144 and k = (a mod 144) / 16 in
    if a mod 16 <> 0 || j >= 64 then failwith "p521_hmb_scan_absstep: offset"
    else if p521_hmb_scan_is_acc regs d then
      if j = 0 && k = d - regs.scan_acc && not based
      then p521_hmb_scan_update st d (P521_hmb_sel 1)
      else failwith "p521_hmb_scan_absstep: load into the selection"
    else p521_hmb_scan_update st d (P521_hmb_ent(j,k)) in
  let cnt v = match v with
      P521_hmb_cnt c -> c
    | _ -> failwith "p521_hmb_scan_absstep: counter" in
  if opc = "arm_LDR" then
    (base_ok 1; load st (q 0) (p521_hmb_scan_offset (el 2 args)),ptr)
  else if opc = "arm_LDP" then
    (base_ok 2;
     let ofs = p521_hmb_scan_offset (el 3 args) in
     load (load st (q 0) ofs) (q 1) (ofs + 16),ptr)
  else if opc = "arm_CMHI_VEC" then
    let d = q 0 and n = q 1 and m = q 2 in
    if p521_hmb_scan_get st n <> P521_hmb_bf
    then failwith "p521_hmb_scan_absstep: cmhi"
    else p521_hmb_scan_update st d
           (P521_hmb_mask(cnt(p521_hmb_scan_get st m))),ptr
  else if opc = "arm_ADD_VEC" then
    let d = q 0 and n = q 1 and m = q 2 in
    if p521_hmb_scan_get st m <> P521_hmb_one
    then failwith "p521_hmb_scan_absstep: add"
    else p521_hmb_scan_update st d
           (P521_hmb_cnt(cnt(p521_hmb_scan_get st n) + 1)),ptr
  else if opc = "arm_BIT" then
    let d = q 0 and n = q 1 and m = q 2 in
    (match p521_hmb_scan_get st d, p521_hmb_scan_get st n,
           p521_hmb_scan_get st m with
       P521_hmb_sel e, P521_hmb_ent(e',k), P521_hmb_mask e''
         when e' = e && e'' = e && k = d - regs.scan_acc ->
           p521_hmb_scan_update st d (P521_hmb_sel(e + 1)),ptr
     | _ -> failwith "p521_hmb_scan_absstep: bit")
  else if opc = "arm_ADD" then
    (match args with
       [_;_;Comb(Const("rvalue",_),w)] -> st,ptr + p521_hmb_scan_imm w
     | _ -> failwith "p521_hmb_scan_absstep: add to the row pointer")
  else failwith ("p521_hmb_scan_absstep: unexpected " ^ opc);;

(* Registers read and written by a scan instruction. *)

let p521_hmb_scan_rw inst =
  let f,args = strip_comb inst in
  let opc = fst(dest_const f) in
  let q i = p521_hmb_scan_qnum (el i args) in
  if opc = "arm_LDR" then [],[q 0]
  else if opc = "arm_LDP" then [],[q 0; q 1]
  else if opc = "arm_BIT" then [q 0; q 1; q 2],[q 0]
  else if opc = "arm_ADD" then [],[]
  else [q 1; q 2],[q 0];;

(* The scan description of the code in the byte range [start,stop) of the
   EXEC, with the row pointer in rowreg (e.g. "X29"), base and bound as
   above, starting in the abstract state init (a list of register, value
   pairs) with the row pointer at row + 144 * base. *)

let p521_hmb_scan_analyse regs rowreg base bound execth start stop init =
  let oi = p521_hmb_scan_instructions regs rowreg execth start stop in
  let offs = Array.of_list (map fst oi)
  and insts = Array.of_list (map snd oi) in
  let n = Array.length insts in
  let sts = Array.make (n + 1) init and ptrs = Array.make (n + 1) 0 in
  let based = base <> None in
  for p = 0 to n - 1 do
    let st,ptr = p521_hmb_scan_absstep regs rowreg based
                   (sts.(p),ptrs.(p)) insts.(p) in
    sts.(p+1) <- st; ptrs.(p+1) <- ptr
  done;
  {scan_exec = execth; scan_regs = regs; scan_row = rowreg;
   scan_base = base; scan_bound = bound;
   scan_offsets = offs; scan_insts = insts;
   scan_states = sts; scan_ptrs = ptrs};;

(* The number of scan instructions, and the final abstract state. *)

let p521_hmb_scan_length sc = Array.length sc.scan_insts;;

let p521_hmb_scan_final sc =
  let n = p521_hmb_scan_length sc in sc.scan_states.(n),sc.scan_ptrs.(n);;

(* Whether a scan instruction from number p on reads register r before
   one writes it. *)

let p521_hmb_scan_live insts p r =
  let n = Array.length insts in
  let rec go q =
    if q >= n then false else
    let rd,wr = p521_hmb_scan_rw insts.(q) in
    if mem r rd then true else if mem r wr then false else go (q + 1) in
  go p;;

(* Positions and the row pointer as strings and terms. *)

let p521_hmb_scan_pos_string sc j =
  match sc.scan_base with
    Some e -> let s = fst(dest_var e) in
              if j = 0 then s else "(" ^ s ^ " + " ^ string_of_int j ^ ")"
  | None -> string_of_int j;;

let p521_hmb_scan_pos sc j =
  match sc.scan_base with
    Some e -> if j = 0 then e else mk_binary "+" (e,mk_small_numeral j)
  | None -> mk_small_numeral j;;

let p521_hmb_scan_ptr_string sc d =
  match sc.scan_base with
    Some e ->
      let s = fst(dest_var e) in
      if d mod 144 = 0 then
        "word_add (row:int64) (word (144 * " ^
        p521_hmb_scan_pos_string sc (d / 144) ^ "))"
      else "word_add (row:int64) (word (144 * " ^ s ^ " + " ^
           string_of_int d ^ "))"
  | None ->
      if d = 0 then "(row:int64)"
      else "word_add (row:int64) (word " ^ string_of_int d ^ ")";;

(* The state after p scan instructions as conjuncts for state variable sv.
   The selection, the counter, v_bf, v_one and the row pointer are always
   given; the loaded chunks and the mask only while some later scan
   instruction reads them. *)

let p521_hmb_scan_conjs sc p sv =
  let st = sc.scan_states.(p) in
  let pos = p521_hmb_scan_pos_string sc in
  let one r =
    match p521_hmb_scan_get st r with
      P521_hmb_sel j ->
        Some(sprintf "read Q%d %s = p521_hmb_scan_sel tt bf %s %d" r sv
                     (pos j) (r - sc.scan_regs.scan_acc))
    | P521_hmb_bf ->
        Some(sprintf "read Q%d %s = word_duplicate (bf:int64)" r sv)
    | P521_hmb_one ->
        Some(sprintf "read Q%d %s = word_duplicate (word 1:int64)" r sv)
    | P521_hmb_cnt j ->
        Some(sprintf "read Q%d %s = word_duplicate (word %s:int64)" r sv
                     (pos j))
    | _ when not (p521_hmb_scan_live sc.scan_insts p r) -> None
    | P521_hmb_ent(j,k) ->
        Some(sprintf "read Q%d %s = p521_hmb_scan_ent tt %s %d" r sv
                     (pos j) k)
    | P521_hmb_mask j ->
        let w = "(word_neg (word (bitval (word_ugt (bf:int64) (word " ^
                pos j ^ ")))):int64)" in
        Some(sprintf "read Q%d %s = word_join %s %s" r sv w w) in
  let regs = sort (<) (map fst st) in
  [sprintf "read %s %s = %s" sc.scan_row sv
           (p521_hmb_scan_ptr_string sc sc.scan_ptrs.(p));
   sprintf "read (memory :> bytes(row,9216)) %s = tt" sv] @
  mapfilter (fun r -> match one r with Some x -> x | None -> failwith "")
            regs;;

let p521_hmb_scan_state sc p sv =
  String.concat " /\\\n " (p521_hmb_scan_conjs sc p sv);;

(* ------------------------------------------------------------------------- *)
(* Scan-aware stepping. P521_HMB_SCAN_PENDING_TAC steps every scan           *)
(* instruction at the current PC, keeping the selection in the closed form   *)
(* and the other scan registers canonical; P521_HMB_SCAN_ACCSTEPS_TAC and    *)
(* P521_HMB_SCAN_STEPS_TAC replace ARM_ACCSTEPS_TAC and ARM_STEPS_TAC,       *)
(* calling it before each step, so a core tactic written with them works     *)
(* unchanged on code with scan instructions interleaved. They take a scan    *)
(* description where the originals take an EXEC. Scan steps name their       *)
(* states v<n>, n the instruction index.                                     *)
(* ------------------------------------------------------------------------- *)

(* The byte offset of the PC in the current state. *)

let p521_hmb_scan_pc_offset (asl,w) =
  let s = rand w in
  let pcth = snd (find (fun (_,th) ->
    let c = concl th in
    is_eq c && is_read_pc (lhs c) && rand (lhs c) = s) asl) in
  match rand (concl pcth) with
    Comb(Const("word",_),Var("pc",_)) -> 0
  | Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n)) ->
      dest_small_numeral n
  | _ -> failwith "p521_hmb_scan_pc_offset";;

(* The index of the scan instruction at byte offset off, if any. *)

let p521_hmb_scan_index sc off =
  let n = Array.length sc.scan_offsets in
  let rec go p =
    if p >= n then None
    else if sc.scan_offsets.(p) = off then Some p
    else if sc.scan_offsets.(p) > off then None
    else go (p + 1) in
  go 0;;

(* Whether tm is "read c s = ..." for a register c in the list names. *)

let p521_hmb_scan_is_read_of names tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),Var(_,_)) -> mem c names
   | _ -> false);;

(* The fact giving the 9216 bytes of the row in state s. *)

let p521_hmb_scan_find_row (asl:(string*thm) list) (s:term) =
  let pat = `read (memory :> bytes(p:int64,9216)) s = t:num` in
  let ok th =
    try let i = term_match [] pat (concl th) in
        rand(lhand(instantiate i pat)) = s
    with Failure _ -> false in
  snd (find (fun (_,th) -> ok th) asl);;

(* A side condition on positions: a numeral fact, or one that follows from
   the bound assumption. *)

let p521_hmb_scan_side sc (asl:(string*thm) list) tm =
  try EQT_ELIM(NUM_REDUCE_CONV tm) with Failure _ ->
  match sc.scan_bound with
    Some b ->
      let bth = snd (find (fun (_,th) -> concl th = b) asl) in
      MP (ARITH_RULE (mk_imp(b,tm))) bth
  | None -> failwith "p521_hmb_scan_side";;

(* The value of the row pointer register in state s. *)

let p521_hmb_scan_ptr_value sc (asl:(string*thm) list) s =
  let r = sc.scan_row in
  rhs(concl(snd(find (fun (_,th) ->
    p521_hmb_scan_is_read_of [r] (concl th) && rand(lhs(concl th)) = s) asl)));;

(* The address the simulator reads for offset off from pointer value ptr. *)

let p521_hmb_scan_address ptr off =
  if off = 0 then ptr else
  let tm = mk_comb(mk_comb(`word_add:int64->int64->int64`,ptr),
                   mk_comb(`word:num->int64`,mk_small_numeral off)) in
  try rhs(concl(NORMALIZE_RELATIVE_ADDRESS_CONV tm)) with Failure _ -> tm;;

(* Before a load of chunk k of entry pos j at offset off: its read fact. *)

let P521_HMB_SCAN_READ_CHUNK_TAC sc j k off : tactic =
  fun (asl,w) ->
    let s = rand w in
    let rowth = p521_hmb_scan_find_row asl s in
    let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
    let tt = rand(concl rowth) in
    let addr = p521_hmb_scan_address (p521_hmb_scan_ptr_value sc asl s) off in
    let pos = p521_hmb_scan_pos sc j and kk = mk_small_numeral k in
    let th =
      if addr = row then
        if j = 0 && k = 0 && sc.scan_base = None
        then MP (SPECL [row; tt; s] P521_HMB_SCAN_ROW_READ_0) rowth
        else failwith "P521_HMB_SCAN_READ_CHUNK_TAC: address"
      else
        let n = match addr with
            Comb(Comb(Const("word_add",_),r),Comb(Const("word",_),n))
              when r = row -> n
          | _ -> failwith "P521_HMB_SCAN_READ_CHUNK_TAC: address" in
        let bnd = p521_hmb_scan_side sc asl
          (mk_binary "<" (mk_binary "+" (mk_binary "*" (`9`,pos),kk),`576`))
        and eqn = ARITH_RULE
          (mk_eq(n,mk_binary "+" (mk_binary "*" (`144`,pos),
                                  mk_binary "*" (`16`,kk)))) in
        MP (SPECL [row; tt; s; n; pos; kk] P521_HMB_SCAN_ROW_READ)
           (CONJ rowth (CONJ bnd eqn)) in
    ASSUME_TAC th (asl,w);;

(* After a load: the chunk reads are no longer needed. *)

let p521_hmb_scan_is_entry_read tm =
  is_eq tm &&
  (match lhs tm, rhs tm with
     Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
          Comb(Const("bytes128",_),_))),_),
     Comb(Comb(Comb(Const("p521_hmb_scan_ent",_),_),_),_) -> true
   | _ -> false);;

let P521_HMB_SCAN_DROP_READS_TAC =
  DISCARD_ASSUMPTIONS_TAC (p521_hmb_scan_is_entry_read o concl);;

(* Rewriting the fact about register r in the current state with conv. *)

let P521_HMB_SCAN_REG_CONV_TAC r conv : tactic =
  fun (asl,w) ->
    let s = rand w in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if p521_hmb_scan_is_read_of [r] c && rand(lhs c) = s
      then CONV_RULE (RAND_CONV conv) th else th) (asl,w);;

(* Positions: (pos + a) + b -> pos + (a + b), numerals reduced. *)

let P521_HMB_SCAN_POS_CONV =
  GEN_REWRITE_CONV TRY_CONV [GSYM ADD_ASSOC] THENC
  TRY_CONV (RAND_CONV NUM_ADD_CONV) THENC TRY_CONV NUM_ADD_CONV;;

(* After cmhi: the mask in canonical form. *)

let P521_HMB_SCAN_MASK_CONV =
  REWRITE_CONV[P521_HMB_SCAN_DUP_SUBWORD; P521_HMB_SCAN_JOIN_SUBWORD];;

(* After the counter increment: word_duplicate (word pos'), from the form
   the simulator gives (built from word_duplicate (word pos)) or a numeral. *)

let P521_HMB_SCAN_CNT_CONV target tm =
  let th =
    try let th1 = REWRITE_CONV[P521_HMB_SCAN_DUP_SUBWORD] tm in
        let th2 = TRANS th1 (PART_MATCH lhs P521_HMB_SCAN_CNT_STEP
                                (rhs(concl th1))) in
        CONV_RULE (RAND_CONV (RAND_CONV (RAND_CONV P521_HMB_SCAN_POS_CONV)))
                  th2
    with Failure _ ->
      TRANS (WORD_REDUCE_CONV tm) (SYM(WORD_REDUCE_CONV target)) in
  if rhs(concl th) = target then th
  else failwith "P521_HMB_SCAN_CNT_CONV";;

(* After bit v_d: fold v_d into the closed form for one more entry. *)

let P521_HMB_SCAN_FOLD_TAC sc d : tactic =
  fun (asl,w) ->
    let s = rand w in
    let qd = "Q" ^ string_of_int d in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if p521_hmb_scan_is_read_of [qd] c && rand(lhs c) = s then
        (try let th1 = PART_MATCH (lhs o rand) P521_HMB_SCAN_SEL_STEP (rhs c) in
             let th2 = MP th1 (p521_hmb_scan_side sc asl (lhand(concl th1))) in
             CONV_RULE (RAND_CONV (LAND_CONV P521_HMB_SCAN_POS_CONV))
                       (TRANS th th2)
         with Failure _ ->
           failwith ("P521_HMB_SCAN_FOLD_TAC: cannot fold " ^ string_of_term c))
      else th) (asl,w);;

(* After a direct load of entry 0 into the selection. *)

let P521_HMB_SCAN_DIRECT_TAC d : tactic =
  fun (asl,w) ->
    let s = rand w in
    let qd = "Q" ^ string_of_int d in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if p521_hmb_scan_is_read_of [qd] c && rand(lhs c) = s then
        match rhs c with
          Comb(Comb(Comb(Const("p521_hmb_scan_ent",_),tt),e),kk)
            when e = `0` ->
              let bfth = snd(find (fun (_,th) ->
                 can (term_match [] `1 <= val(b:int64)`) (concl th)) asl) in
              let bf = rand(rand(concl bfth)) in
              TRANS th (MP (SPECL [tt; bf; kk] P521_HMB_SCAN_SEL_1) bfth)
        | _ -> th
      else th) (asl,w);;

(* After an addition to the row pointer: the pointer in canonical form. *)

let P521_HMB_SCAN_PTR_TAC sc p : tactic =
  fun (asl,w) ->
    let target = parse_term (p521_hmb_scan_ptr_string sc sc.scan_ptrs.(p)) in
    let conv tm =
      let th1 = (NORMALIZE_RELATIVE_ADDRESS_CONV ORELSEC REFL) tm in
      match rhs(concl th1), target with
        Comb(Comb(Const("word_add",_),r),Comb(Const("word",_),n)),
        Comb(Comb(Const("word_add",_),r'),Comb(Const("word",_),n'))
          when r = r' ->
            TRANS th1 (AP_TERM (rator(rhs(concl th1)))
                         (AP_TERM `word:num->int64` (ARITH_RULE(mk_eq(n,n')))))
      | _ -> failwith "P521_HMB_SCAN_PTR_TAC" in
    P521_HMB_SCAN_REG_CONV_TAC sc.scan_row conv (asl,w);;

(* One scan instruction. *)

let P521_HMB_SCAN_STEP_TAC sc : tactic =
  fun (asl,w) ->
    let n = p521_hmb_scan_pc_offset (asl,w) in
    let p = match p521_hmb_scan_index sc n with
        Some p -> p | None -> failwith "P521_HMB_SCAN_STEP_TAC: not a scan" in
    let inst = sc.scan_insts.(p) in
    let sname = "v" ^ string_of_int (n / 4) in
    let f,args = strip_comb inst in
    let opc = fst(dest_const f) in
    let regs = sc.scan_regs in
    let ptr = sc.scan_ptrs.(p) in
    let ldpre off =
      let a = ptr + off in
      P521_HMB_SCAN_READ_CHUNK_TAC sc (a / 144) ((a mod 144) / 16) off in
    let ldpost d =
      if p521_hmb_scan_is_acc regs d then P521_HMB_SCAN_DIRECT_TAC d
      else ALL_TAC in
    let pre,post =
      if opc = "arm_LDR" then
        let off = p521_hmb_scan_offset (el 2 args) in
        ldpre off,
        (P521_HMB_SCAN_DROP_READS_TAC THEN
         ldpost (p521_hmb_scan_qnum (el 0 args)))
      else if opc = "arm_LDP" then
        let off = p521_hmb_scan_offset (el 3 args) in
        (ldpre off THEN ldpre (off + 16)),
        (P521_HMB_SCAN_DROP_READS_TAC THEN
         ldpost (p521_hmb_scan_qnum (el 0 args)) THEN
         ldpost (p521_hmb_scan_qnum (el 1 args)))
      else if opc = "arm_CMHI_VEC" then
        ALL_TAC,
        P521_HMB_SCAN_REG_CONV_TAC ("Q" ^ string_of_int(p521_hmb_scan_qnum
                                       (el 0 args)))
          P521_HMB_SCAN_MASK_CONV
      else if opc = "arm_ADD_VEC" then
        let d = p521_hmb_scan_qnum (el 0 args) in
        let j = match assoc d sc.scan_states.(p+1) with
            P521_hmb_cnt j -> j | _ -> failwith "P521_HMB_SCAN_STEP_TAC" in
        let target = parse_term(sprintf
          "word_duplicate (word %s:int64):int128"
          (p521_hmb_scan_pos_string sc j)) in
        ALL_TAC,
        P521_HMB_SCAN_REG_CONV_TAC ("Q" ^ string_of_int d)
          (P521_HMB_SCAN_CNT_CONV target)
      else if opc = "arm_BIT" then
        ALL_TAC, P521_HMB_SCAN_FOLD_TAC sc (p521_hmb_scan_qnum (el 0 args))
      else if opc = "arm_ADD" then
        ALL_TAC, P521_HMB_SCAN_PTR_TAC sc (p + 1)
      else ALL_TAC, ALL_TAC in
    (pre THEN ARM_SINGLE_STEP_TAC sc.scan_exec sname THEN post) (asl,w);;

(* All the scan instructions from the current PC on, up to the next
   instruction that is not one. *)

let rec P521_HMB_SCAN_PENDING_TAC sc : tactic =
  fun (asl,w) ->
    let scan = try p521_hmb_scan_index sc (p521_hmb_scan_pc_offset (asl,w))
                   <> None
               with Failure _ -> false in
    if scan then
      (P521_HMB_SCAN_STEP_TAC sc THEN P521_HMB_SCAN_PENDING_TAC sc) (asl,w)
    else ALL_TAC (asl,w);;

(* ARM_ACCSTEPS_TAC, ARM_STEPS_TAC, ARM_SINGLE_STEP_TAC and ARM_SIM_TAC,
   stepping the pending scan instructions before each step. *)

let P521_HMB_SCAN_ACCSTEPS_TAC sc anums snums =
  MAP_EVERY (fun n ->
    P521_HMB_SCAN_PENDING_TAC sc THEN
    ARM_XACCSTEP_TAC sc.scan_exec [`SP`] (mem n anums) ("s"^string_of_int n))
   snums;;

let P521_HMB_SCAN_STEPS_TAC sc snums =
  MAP_EVERY (fun n ->
    P521_HMB_SCAN_PENDING_TAC sc THEN
    ARM_SINGLE_STEP_TAC sc.scan_exec ("s"^string_of_int n)) snums;;

let P521_HMB_SCAN_SINGLE_STEP_TAC sc sname =
  P521_HMB_SCAN_PENDING_TAC sc THEN ARM_SINGLE_STEP_TAC sc.scan_exec sname;;

let P521_HMB_SCAN_SIM_TAC sc snums =
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s0" THEN
  P521_HMB_SCAN_STEPS_TAC sc snums THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The comb digit computation (the combdigit macro of the code). The window  *)
(* x holds bits b, ..., b + 63 of u and y bits b + 75, ..., b + 138, for     *)
(* b = 105 * m + i: teeth 0..4 of block m in round i are bits 0, 15, 30, 45  *)
(* and 60 of x, teeth 5 and 6 bits 0 and 15 of y.                           *)
(* ------------------------------------------------------------------------- *)

(* Bit k of a 64-bit window of u starting at bit p. *)

let P521_HMB_BIT_OF_WINDOW = prove
 (`!u p (x:int64) k.
        val x = (u DIV 2 EXP p) MOD 2 EXP 64 /\ k < 64
        ==> (u DIV 2 EXP (p + k)) MOD 2 = bitval(bit k x)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[BIT_VAL; BITVAL_ODD] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`u DIV 2 EXP p`,`a:num`) THEN GEN_TAC THEN
  REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD; EXP_1]; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < 64 ==> MIN 64 (k + 1) = k + 1`]);;

(* The bf and the mask computed from the windows x and y, in the form the
   simulator gives. *)

let p521_hmb_cd_mask =
  `word_sub (word_subword (y:int64) (15,1)) (word 1):int64`;;

let p521_hmb_cd_bf =
  let v = `word_and (x:int64) (word 1152956690052710401)` in
  let orsh v n = mk_binop `word_or:int64->int64->int64` v
                   (mk_binop `word_ushr:int64->num->int64` v
                             (mk_small_numeral n)) in
  let v3 = orsh (orsh (orsh v 14) 28) 56 in
  let v4 = mk_binop `word_or:int64->int64->int64` v3 `word_shl (y:int64) 5` in
  mk_binop `word_add:int64->int64->int64`
   (mk_binop `word_and:int64->int64->int64`
     (mk_binop `word_xor:int64->int64->int64` v4 p521_hmb_cd_mask)
     `word 63:int64`)
   `word 1:int64`;;

(* From the windows of u at bits 105 * m + i and 105 * m + i + 75, the code
   computes bf = p521_hmb_idx u m i + 1 and the mask that is all ones iff
   p521_hmb_neg u m i. *)

let P521_HMB_COMBDIGIT =
  let r = p521_hmb_cd_bf and m = p521_hmb_cd_mask in
  let w = `bitval(bit 0 (x:int64)) + 2 * bitval(bit 15 x) +
           4 * bitval(bit 30 x) + 8 * bitval(bit 45 x) +
           16 * bitval(bit 60 x) + 32 * bitval(bit 0 (y:int64)) +
           64 * bitval(bit 15 y)` in
  let top = `bit 15 (y:int64)` in
  let ra = lhand r in
  let tha = BITBLAST_RULE
    (subst [ra,`r:int64`; w,`w:num`; top,`b:bool`]
      `b ==> val(r:int64) + 64 = w`)
  and thb = BITBLAST_RULE
    (subst [ra,`r:int64`; w,`w:num`; top,`b:bool`]
      `~b ==> val(r:int64) + w = 63`)
  and thc = BITBLAST_RULE
    (subst [m,`m:int64`; top,`b:bool`]
      `m:int64 = if b then word 0 else word 18446744073709551615`)
  and thw = BITBLAST_RULE
    (subst [w,`w:num`; top,`b:bool`] `w < 64 <=> ~b`) in
  let goal = list_mk_forall([`u:num`; `m:num`; `i:num`; `x:int64`; `y:int64`],
   subst [r,`r:int64`; m,`mm:int64`]
   `val (x:int64) = (u DIV 2 EXP (105 * m + i)) MOD 2 EXP 64 /\
    val (y:int64) = (u DIV 2 EXP (105 * m + i + 75)) MOD 2 EXP 64
    ==> r:int64 = word(p521_hmb_idx u m i + 1) /\
        mm:int64 =
          if p521_hmb_neg u m i then word 18446744073709551615 else word 0`) in
  let hx = `val (x:int64) = (u DIV 2 EXP (105 * m + i)) MOD 2 EXP 64`
  and hy = `val (y:int64) = (u DIV 2 EXP (105 * m + i + 75)) MOD 2 EXP 64` in
  let bitth = MESON[P521_HMB_BIT_OF_WINDOW]
   `val (x:int64) = (u DIV 2 EXP p) MOD 2 EXP 64
    ==> !k. k < 64 ==> (u DIV 2 EXP (p + k)) MOD 2 = bitval(bit k x)` in
  let bits th ks =
    map (fun k -> MP (SPEC (mk_small_numeral k) (MATCH_MP bitth th))
                     (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
                        (mk_small_numeral k) `64`)))) ks in
  prove(goal,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (mk_eq(`p521_hmb_window u m i`,w)) ASSUME_TAC THENL
     [REWRITE_TAC[p521_hmb_window] THEN
      REWRITE_TAC[ARITH_RULE
       `105 * m + 15 * t + i = (105 * m + i) + 15 * t`] THEN
      CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[ARITH_RULE
       `(105 * m + i) + 75 = (105 * m + i + 75) + 0 /\
        (105 * m + i) + 90 = (105 * m + i + 75) + 15`] THEN
      REWRITE_TAC(bits (ASSUME hx) [0;15;30;45;60] @
                  bits (ASSUME hy) [0;15]) THEN
      REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; ADD_AC; MULT_AC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[p521_hmb_idx; p521_hmb_neg] THEN
    REWRITE_TAC[thw] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
      REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN
      MP_TAC tha THEN MP_TAC thb THEN
      ASM_CASES_TAC top THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC;
      REWRITE_TAC[thc] THEN ASM_CASES_TAC top THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The array of (bf,mask) pairs written by the code: pair j < 75 is for      *)
(* block m = 4 - j MOD 5 in round i = 14 - j DIV 5 (the order of use), and   *)
(* pair 75 is the dummy (1,0) of the fixup. Word k of the array is the bf    *)
(* (k even) or the mask (k odd) of pair k DIV 2.                             *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_pbf = new_definition
 `p521_hmb_pbf u j:int64 =
    if j = 75 then word 1
    else word(p521_hmb_idx u (4 - j MOD 5) (14 - j DIV 5) + 1)`;;

let p521_hmb_pmask = new_definition
 `p521_hmb_pmask u j:int64 =
    if j = 75 then word 0
    else if p521_hmb_neg u (4 - j MOD 5) (14 - j DIV 5)
    then word 18446744073709551615 else word 0`;;

let p521_hmb_dword = new_definition
 `p521_hmb_dword u k =
    if EVEN k then p521_hmb_pbf u (k DIV 2) else p521_hmb_pmask u (k DIV 2)`;;

let p521_hmb_digits = new_definition
 `p521_hmb_digits u =
    bignum_of_wordlist (list_of_seq (p521_hmb_dword u) 152)`;;

(* ------------------------------------------------------------------------- *)
(* The digit computation: from u in x1..x9, the 76 (bf,mask) pairs.          *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_EXTR_WINDOW = prove
 (`!u p l (lo:int64) (hi:int64) sh.
        u DIV 2 EXP p = bignum_of_wordlist (CONS lo (CONS hi l)) /\ sh < 64
        ==> val(word_subword (word_join hi lo:int128) (sh,64):int64) =
            (u DIV 2 EXP (p + sh)) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN; DIMINDEX_64; LE_REFL] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  ONCE_REWRITE_TAC[ARITH_RULE
   `a + b * (c + d * e):num = (a + b * c) + (b * d) * e`] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  SUBGOAL_THEN `2 EXP (64 + 64) = 2 EXP sh * 2 EXP (128 - sh)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  SUBGOAL_THEN `2 EXP (128 - sh) = 2 EXP 64 * 2 EXP (64 - sh)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC; MOD_MULT_ADD] THEN
  REWRITE_TAC[ADD_SYM; MULT_SYM]);;

(* The 9 words of u and the facts u DIV 2^(64k) = words k.. of u. *)

let p521_hmb_hs = map (fun i -> mk_var("h" ^ string_of_int i,`:int64`)) (0--8);;

let p521_hmb_u_tm =
  mk_comb(`bignum_of_wordlist`,mk_list(p521_hmb_hs,`:int64`));;

let P521_HMB_U_DIV_THMS =
  let mk_th k =
    let p = mk_small_numeral(64 * k) in
    let tm = mk_eq(mk_binop `DIV` p521_hmb_u_tm (mk_binop `EXP` `2` p),
                   mk_comb(`bignum_of_wordlist`,
                           mk_list(snd(chop_list k p521_hmb_hs),`:int64`))) in
    if k = 0 then prove(tm,REWRITE_TAC[EXP; DIV_1]) else
    let prod = end_itlist (fun a b -> mk_binop `( * ):num->num->num` a b)
                 (replicate `2 EXP 64` k) in
    prove(tm,
      SUBST1_TAC(EQT_ELIM(NUM_REDUCE_CONV
        (mk_eq(mk_binop `EXP` `2` p,prod)))) THEN
      REWRITE_TAC[GSYM DIV_DIV; BIGNUM_OF_WORDLIST_DIV]) in
  map mk_th (0--7);;

(* The window of u at bit p (p + 64 <= 576) as the extr term and its val. *)

let p521_hmb_window_thm p =
  let k = p / 64 and sh = p mod 64 in
  let lo = el k p521_hmb_hs and hi = el (k + 1) p521_hmb_hs in
  let dth = el k P521_HMB_U_DIV_THMS in
  let eth = MP (SPECL [p521_hmb_u_tm; mk_small_numeral(64 * k);
                       mk_list(snd(chop_list (k + 2) p521_hmb_hs),`:int64`);
                       lo; hi; mk_small_numeral sh] P521_HMB_EXTR_WINDOW)
               (CONJ dth (EQT_ELIM(NUM_REDUCE_CONV
                  (mk_binop `(<):num->num->bool` (mk_small_numeral sh)
                            `64`)))) in
  CONV_RULE(RAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) eth;;

(* The theorem for the digit pair j < 75: the two stored terms are bf and
   mask. *)

let p521_hmb_digit_thm j =
  let m = 4 - j mod 5 and i = 14 - j / 5 in
  let p = 105 * m + i in
  let thx = p521_hmb_window_thm p and thy = p521_hmb_window_thm (p + 75) in
  let x = rand(lhand(concl thx)) and y = rand(lhand(concl thy)) in
  let cth = SPECL [p521_hmb_u_tm; mk_small_numeral m; mk_small_numeral i;
                   x; y] P521_HMB_COMBDIGIT in
  let cth' = CONV_RULE(LAND_CONV(DEPTH_CONV(NUM_MULT_CONV ORELSEC
                                            NUM_ADD_CONV))) cth in
  MP cth' (CONJ thx thy);;

let p521_hmb_digit_thms = map p521_hmb_digit_thm (0--74);;

(* The theorem in the list ths with the term as its left side. *)

let P521_HMB_ASSOC_CONV ths =
  let prs = map (fun th -> lhs(concl th),th) ths in
  fun tm -> try assoc tm prs with Failure _ -> failwith "P521_HMB_ASSOC_CONV";;

(* Reading one pair back from the array. *)

let P521_HMB_DIGITS_READ = prove
 (`!d u s j.
     read (memory :> bytes(d,1216)) s = p521_hmb_digits u /\ j < 76
     ==> read (memory :> bytes64 (word_add d (word(16 * j)))) s =
         p521_hmb_pbf u j /\
         read (memory :> bytes64 (word_add d (word(16 * j + 8)))) s =
         p521_hmb_pmask u j`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ARITH_RULE `1216 = 8 * 152`) THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`152`; `d:int64`; `s:armstate`]
    BIGDIGIT_BIGNUM_FROM_MEMORY) THEN
  ASM_REWRITE_TAC[p521_hmb_digits] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `list_of_seq (p521_hmb_dword u) 152`
    BIGDIGIT_BIGNUM_OF_WORDLIST) THEN
  ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN DISCH_TAC THEN
  CONJ_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 * j`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j`);
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j + 1`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `2 * j + 1`)] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ; ARITH_RULE `j < 76 ==> 2 * j < 152`;
               ARITH_RULE `j < 76 ==> 2 * j + 1 < 152`] THEN
  REWRITE_TAC[p521_hmb_dword; EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
  REWRITE_TAC[ARITH_RULE `(2 * j) DIV 2 = j /\ (2 * j + 1) DIV 2 = j`] THEN
  REWRITE_TAC[ARITH_RULE `8 * 2 * j = 16 * j /\
                          8 * (2 * j + 1) = 16 * j + 8`] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Templates for the lemmas about the main code. The statements below are    *)
(* templates in which p521_hmb_main_mc and p521_hmb_main_size stand for the  *)
(* mc and the length of the main code; p521_hmb_code_inst execth            *)
(* instantiates them from the EXEC, and fails if one is left free.           *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_check_inst names tm =
  match filter (fun v -> mem (name_of v) names) (frees tm) with
    [] -> tm
  | v::_ -> failwith ("p521_hmb_check_inst: " ^ name_of v ^
                      " left in a template");;

let p521_hmb_code_of_exec (execth:thm * thm option array) =
  let l,r = dest_eq(concl(fst execth)) in
  fst(strip_comb(rand l)),r;;

let p521_hmb_code_inst execth tm =
  let mc,n = p521_hmb_code_of_exec execth in
  p521_hmb_check_inst ["p521_hmb_main_mc"; "p521_hmb_main_size"]
   (vsubst [mc,`p521_hmb_main_mc:num->num->byte list`;
            n,`p521_hmb_main_size:num`] tm);;

let p521_hmb_offset_inst offs tm =
  vsubst (map (fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`)) offs) tm;;

(* ------------------------------------------------------------------------- *)
(* The digit computation: from u = bignum_of_wordlist [h0; ...; h8] in X1,   *)
(* ..., X9, the 76 (bf,mask) pairs (p521_hmb_digits u, 1216 bytes) at        *)
(* stackpointer + dofs, by 982 instructions from byte offset start.          *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_DIGITS_PROVE execth start dofs =
  let dtm = mk_small_numeral dofs in
  time prove
  (p521_hmb_offset_inst ["start",start; "stop",start + 0xf58]
   (p521_hmb_code_inst execth
   (subst [dtm,`dofs:num`]
   `!pc tables stackpointer (h0:int64) h1 h2 h3 h4 h5 h6 h7 h8.
     nonoverlapping (word pc,p521_hmb_main_size)
                    (word_add stackpointer (word dofs),1216)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc)
             ((p521_hmb_main_mc:num->num->byte list) pc tables) /\
           read PC s = word(pc + start) /\ read SP s = stackpointer /\
           read X1 s = h0 /\ read X2 s = h1 /\ read X3 s = h2 /\
           read X4 s = h3 /\ read X5 s = h4 /\ read X6 s = h5 /\
           read X7 s = h6 /\ read X8 s = h7 /\ read X9 s = h8)
      (\s. read PC s = word(pc + stop) /\
           read (memory :> bytes(word_add stackpointer (word dofs),1216)) s =
           p521_hmb_digits (bignum_of_wordlist [h0;h1;h2;h3;h4;h5;h6;h7;h8]))
      (MAYCHANGE [PC; X0; X10; X11; X12; X13] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word dofs),1216)])`)),
   REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   ARM_STEPS_TAC execth (1--982) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[p521_hmb_digits] THEN
   CONV_TAC(RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV)) THEN
   SUBST1_TAC(ARITH_RULE `1216 = 8 * 152`) THEN
   REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
   CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
   CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
   ASM_REWRITE_TAC[] THEN
   CONV_TAC(ONCE_DEPTH_CONV
     (P521_HMB_ASSOC_CONV(map CONJUNCT1 p521_hmb_digit_thms))) THEN
   CONV_TAC(ONCE_DEPTH_CONV
     (P521_HMB_ASSOC_CONV(map CONJUNCT2 p521_hmb_digit_thms))) THEN
   REWRITE_TAC[p521_hmb_dword] THEN CONV_TAC NUM_REDUCE_CONV THEN
   REWRITE_TAC[p521_hmb_pbf; p521_hmb_pmask] THEN CONV_TAC NUM_REDUCE_CONV THEN
   REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scalar preparation: k = n mod n_521, the fold, the parity and u.      *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_SUBWORD1 = REWRITE_RULE[EXP_1; ARITH_RULE `64 - 1 = 63`]
  (MATCH_MP VAL_WORD_SUBWORD_JOIN_64 (ARITH_RULE `1 <= 64`));;

let P521_HMB_HALVE = prove
 (`!a0 a1 a2 a3 a4 a5 a6 a7 a8:int64.
        bignum_of_wordlist
         [word_subword (word_join a1 a0:int128) (1,64);
          word_subword (word_join a2 a1:int128) (1,64);
          word_subword (word_join a3 a2:int128) (1,64);
          word_subword (word_join a4 a3:int128) (1,64);
          word_subword (word_join a5 a4:int128) (1,64);
          word_subword (word_join a6 a5:int128) (1,64);
          word_subword (word_join a7 a6:int128) (1,64);
          word_subword (word_join a8 a7:int128) (1,64);
          word_ushr a8 1] =
        bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;a7;a8] DIV 2`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `val(a0:int64) MOD 2` THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_USHR; P521_HMB_SUBWORD1; EXP_1] THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  (let avs = map (fun i -> mk_var("a" ^ string_of_int i,`:int64`)) (0--8) in
   MAP_EVERY (fun t -> MP_TAC(SPECL [mk_comb(`val:int64->num`,t); `2`]
                                    (CONJUNCT1 DIVISION_SIMP))) avs THEN
   MAP_EVERY (fun t ->
      let vt = mk_comb(`val:int64->num`,t) and n = name_of t in
      SPEC_TAC(mk_binop `MOD` vt `2`,mk_var("r" ^ n,`:num`)) THEN
      SPEC_TAC(mk_binop `DIV` vt `2`,mk_var("q" ^ n,`:num`))) avs THEN
   MAP_EVERY (fun t ->
      SPEC_TAC(mk_comb(`val:int64->num`,t),
               mk_var("b" ^ String.sub (name_of t) 1 1,`:num`))) avs) THEN
  ARITH_TAC);;

let P521_HMB_EVEN_BIT = prove
 (`!a:int64.
     word_xor (word_and a (word 1)) (word 1):int64 =
     word(bitval(~bit 0 a))`,
  GEN_TAC THEN REWRITE_TAC[WORD_AND_1_BITVAL] THEN
  BOOL_CASES_TAC `bit 0 (a:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P521_HMB_EVEN_BIGNUM = prove
 (`!(a:int64) l. EVEN(bignum_of_wordlist (CONS a l)) <=> ~bit 0 a`,
  REWRITE_TAC[bignum_of_wordlist; BIT_LSB; GSYM NOT_EVEN; EVEN_ADD; EVEN_MULT;
              EVEN_EXP; ARITH_EVEN; ARITH_EQ]);;

(* Setting bit 524 of kf DIV 2 < 2^519 gives u. *)

let P521_HMB_OR_4096 = BITBLAST_RULE
 `!a:int64. val a < 2 EXP 7 ==> val(word_or a (word 4096)) = val a + 4096`;;

let P521_HMB_TOP_OR = prove
 (`!a0 a1 a2 a3 a4 a5 a6 a7 a8:int64.
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;a7;a8] < 2 EXP 519
     ==> bignum_of_wordlist
          [a0;a1;a2;a3;a4;a5;a6;a7;word_or a8 (word 4096)] =
         bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;a7;a8] + 2 EXP 524`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(a8:int64) < 2 EXP 7` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `n < 2 EXP 519 ==> n DIV 2 EXP 512 < 2 EXP 7`)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP P521_HMB_OR_4096) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC]);;

(* Halving a value below 2^520 and setting bit 524, as the code does. *)

let P521_HMB_HALVE_TOP = prove
 (`!a0 a1 a2 a3 a4 a5 a6 a7 a8:int64.
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;a7;a8] < 2 EXP 520
     ==> bignum_of_wordlist
          [word_subword (word_join a1 a0:int128) (1,64);
           word_subword (word_join a2 a1:int128) (1,64);
           word_subword (word_join a3 a2:int128) (1,64);
           word_subword (word_join a4 a3:int128) (1,64);
           word_subword (word_join a5 a4:int128) (1,64);
           word_subword (word_join a6 a5:int128) (1,64);
           word_subword (word_join a7 a6:int128) (1,64);
           word_subword (word_join a8 a7:int128) (1,64);
           word_or (word_ushr a8 1) (word 4096)] =
         bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;a7;a8] DIV 2 + 2 EXP 524`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`word_subword (word_join (a1:int64) (a0:int64):int128) (1,64):int64`;
    `word_subword (word_join (a2:int64) (a1:int64):int128) (1,64):int64`;
    `word_subword (word_join (a3:int64) (a2:int64):int128) (1,64):int64`;
    `word_subword (word_join (a4:int64) (a3:int64):int128) (1,64):int64`;
    `word_subword (word_join (a5:int64) (a4:int64):int128) (1,64):int64`;
    `word_subword (word_join (a6:int64) (a5:int64):int128) (1,64):int64`;
    `word_subword (word_join (a7:int64) (a6:int64):int128) (1,64):int64`;
    `word_subword (word_join (a8:int64) (a7:int64):int128) (1,64):int64`;
    `word_ushr (a8:int64) 1`] P521_HMB_TOP_OR) THEN
  REWRITE_TAC[P521_HMB_HALVE] THEN DISCH_THEN MATCH_MP_TAC THEN
  POP_ASSUM MP_TAC THEN ARITH_TAC);;

(* The fold test of the code: n_521 - k < k. *)

let P521_HMB_FOLD_LT = prove
 (`!k. k < n_521 ==> (n_521 - k < k <=> (n_521 - 1) DIV 2 < k)`,
  REWRITE_TAC[n_521] THEN ARITH_TAC);;

(* Part B, for the main code with EXEC execth, from byte offset start to
   stop: from k = n mod n_521 in X1..X9 to u, the parity and the fold flag
   (59 instructions). *)

let p521_hmb_prep_b_goal execth start stop =
  p521_hmb_offset_inst ["start",start; "stop",stop]
  (p521_hmb_code_inst execth
  `!res n pc tables.
     ensures arm
      (\s. aligned_bytes_loaded s (word pc)
             ((p521_hmb_main_mc:num->num->byte list) pc tables) /\
           read PC s = word(pc + start) /\
           read X21 s = res /\
           bignum_of_wordlist [read X1 s; read X2 s; read X3 s; read X4 s;
                               read X5 s; read X6 s; read X7 s; read X8 s;
                               read X9 s] = n MOD n_521)
      (\s. read PC s = word(pc + stop) /\
           read X21 s = res /\
           bignum_of_wordlist [read X1 s; read X2 s; read X3 s; read X4 s;
                               read X5 s; read X6 s; read X7 s; read X8 s;
                               read X9 s] = p521_hmb_u n /\
           read X24 s = word(bitval(p521_hmb_even n)) /\
           read X25 s = word(bitval(p521_hmb_fold n)))
      (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                  X13; X14; X15; X16; X17; X19; X20; X24; X25] ,,
       MAYCHANGE SOME_FLAGS)`);;

let P521_HMB_PREP_B_PROVE execth start stop = time prove
 (p521_hmb_prep_b_goal execth start stop,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("k0",`read X1 s0`); ("k1",`read X2 s0`); ("k2",`read X3 s0`);
    ("k3",`read X4 s0`); ("k4",`read X5 s0`); ("k5",`read X6 s0`);
    ("k6",`read X7 s0`); ("k7",`read X8 s0`); ("k8",`read X9 s0`)] THEN
  ABBREV_TAC `k = n MOD n_521` THEN
  SUBGOAL_THEN `k < n_521` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC execth (20--37) (1--59) THEN
  SUBGOAL_THEN
   `carry_s37 <=>
    bignum_of_wordlist [sum_s20; sum_s21; sum_s22; sum_s23; sum_s24;
                        sum_s25; sum_s26; sum_s27; sum_s28] <
    bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6; k7; k8]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `carry_s28 <=> n_521 < k` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6; k7; k8] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n_521 < k)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; BITVAL_CLAUSES])) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s20; sum_s21; sum_s22; sum_s23; sum_s24;
                        sum_s25; sum_s26; sum_s27; sum_s28] = n_521 - k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6; k7; k8] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_iff(concl th) && lhand(concl th) = `carry_s37:bool` then
      SUBGOAL_THEN `carry_s37 <=> (n_521 - 1) DIV 2 < k` SUBST_ALL_TAC THENL
       [SUBST1_TAC th THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[P521_HMB_FOLD_LT];
        ALL_TAC]
    else failwith "carry_s37") THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p521_hmb_u; p521_hmb_kf; p521_hmb_even; p521_hmb_fold] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(n_521 - 1) DIV 2 < k` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; P521_HMB_EVEN_BIT] THENL
   [SUBGOAL_THEN `n_521 - k < 2 EXP 520` ASSUME_TAC THENL
     [MP_TAC P521_HMB_N521_HALF THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_THEN
     `bignum_of_wordlist [sum_s20; sum_s21; sum_s22; sum_s23; sum_s24;
                          sum_s25; sum_s26; sum_s27; sum_s28] = n_521 - k`
     (SUBST_ALL_TAC o SYM);
    SUBGOAL_THEN `k < 2 EXP 520` ASSUME_TAC THENL
     [MP_TAC P521_HMB_N521_HALF THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_THEN `bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6; k7; k8] = k`
     (SUBST_ALL_TAC o SYM)] THEN
  ASM_SIMP_TAC[P521_HMB_HALVE_TOP; P521_HMB_EVEN_BIGNUM]);;

(* ------------------------------------------------------------------------- *)
(* The two constant-time scan loops for the first two lookups: entry e is    *)
(* taken iff bf > e, so the last one taken is entry bf - 1. The loop body    *)
(* at byte offset off is described by p521_hmb_sel_scan (a scan description  *)
(* with base i, the iteration number), and the loop ends at off + 0x48 with  *)
(* subs x3, x3, #1 / b.ne.                                                   *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_sel_regs =
  {scan_acc = 16; scan_mask = 25; scan_cnt = 26; scan_bf = 27;
   scan_one = 28; scan_tmp = (0--7) @ [29]};;

let p521_hmb_sel_scan execth off =
  let sc = p521_hmb_scan_analyse p521_hmb_sel_regs "X0"
            (Some `i:num`) (Some `i < 64`) execth off (off + 0x44)
            ((map (fun k -> 16 + k,P521_hmb_sel 0) (0--8)) @
             [26,P521_hmb_cnt 0; 27,P521_hmb_bf; 28,P521_hmb_one]) in
  let st,ptr = p521_hmb_scan_final sc in
  if p521_hmb_scan_length sc <> 17 || ptr <> 144 ||
     map (fun k -> assoc (16 + k) st) (0--8) <> replicate (P521_hmb_sel 1) 9
  then failwith "p521_hmb_sel_scan: not the expected scan loop" else sc;;

let p521_hmb_sel_inv sc =
  parse_term
   ("\\i s. (" ^ p521_hmb_scan_state sc 0 "s" ^
    " /\\\n read X3 s = word(64 - i)) /\\ (read ZF s <=> i = 64)");;

let p521_hmb_sel_goal execth off =
  let tm = p521_hmb_offset_inst ["off",off; "fin",off + 0x4c]
   (p521_hmb_code_inst execth
   `!pc tables (row:int64) tt (bf:int64).
     ensures arm
      (\s. aligned_bytes_loaded s (word pc)
             ((p521_hmb_main_mc:num->num->byte list) pc tables) /\
           read PC s = word(pc + off) /\
           read X0 s = row /\ read X3 s = word 64 /\
           read (memory :> bytes(row,9216)) s = tt /\
           read Q26 s = word 0 /\
           read Q27 s = word_duplicate bf /\
           read Q28 s = word_duplicate (word 1:int64) /\
           read Q16 s = word 0 /\ read Q17 s = word 0 /\
           read Q18 s = word 0 /\ read Q19 s = word 0 /\
           read Q20 s = word 0 /\ read Q21 s = word 0 /\
           read Q22 s = word 0 /\ read Q23 s = word 0 /\
           read Q24 s = word 0)
      (\s. read PC s = word(pc + fin) /\
           read Q16 s = p521_hmb_scan_sel tt bf 64 0 /\
           read Q17 s = p521_hmb_scan_sel tt bf 64 1 /\
           read Q18 s = p521_hmb_scan_sel tt bf 64 2 /\
           read Q19 s = p521_hmb_scan_sel tt bf 64 3 /\
           read Q20 s = p521_hmb_scan_sel tt bf 64 4 /\
           read Q21 s = p521_hmb_scan_sel tt bf 64 5 /\
           read Q22 s = p521_hmb_scan_sel tt bf 64 6 /\
           read Q23 s = p521_hmb_scan_sel tt bf 64 7 /\
           read Q24 s = p521_hmb_scan_sel tt bf 64 8)
      (MAYCHANGE [PC; X0; X3] ,,
       MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                  Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q29] ,,
       MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events])`) in
  tm;;

let P521_HMB_DUP0 = prove
 (`word_duplicate (word 0:int64):int128 = word 0`, CONV_TAC WORD_BLAST);;

let P521_HMB_SEL_PROVE execth off =
  let sc = p521_hmb_sel_scan execth off in
  let pc1 = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)
  and pc2 =
    mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral (off+0x48)) in
  time prove
  (p521_hmb_sel_goal execth off,
   REPEAT STRIP_TAC THEN
   ENSURES_WHILE_PUP_TAC `64` pc1 pc2 (p521_hmb_sel_inv sc) THEN
   REPEAT CONJ_TAC THENL
    [ARITH_TAC;

     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
     ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; P521_HMB_SCAN_SEL_0;
                 P521_HMB_DUP0];

     X_GEN_TAC `i:num` THEN STRIP_TAC THEN
     ENSURES_INIT_TAC "s0" THEN
     P521_HMB_SCAN_STEPS_TAC sc [1] THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `word_sub (word (64 - i)) (word 1):int64 = word(64 - (i + 1))`
      SUBST1_TAC THENL
      [REWRITE_TAC[ARITH_RULE `64 - (i + 1) = (64 - i) - 1`] THEN
       GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
       ASM_SIMP_TAC[ARITH_RULE `i < 64 ==> 1 <= 64 - i`];
       REWRITE_TAC[]] THEN
     SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64;
              ARITH_RULE `64 - (i + 1) < 2 EXP 64`] THEN
     UNDISCH_TAC `i < 64` THEN ARITH_TAC;

     X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     ENSURES_INIT_TAC "s0" THEN
     ARM_STEPS_TAC execth (1--1) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

     REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
     ARM_STEPS_TAC execth (1--1) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The storeentry blocks: store the selected entry in v16, ..., v24 to the   *)
(* stack at stackpointer + pofs, negating y (p_521 - y, the complement of    *)
(* its 521 bits) if the mask in x28 is all ones. 25 instructions.            *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_XOR_NEG = prove
 (`!y0 y1 y2 y3 y4 y5 y6 y7 y8:int64.
     bignum_of_wordlist [y0;y1;y2;y3;y4;y5;y6;y7;y8] < p_521
     ==> bignum_of_wordlist
          [word_xor y0 (word 18446744073709551615);
           word_xor y1 (word 18446744073709551615);
           word_xor y2 (word 18446744073709551615);
           word_xor y3 (word 18446744073709551615);
           word_xor y4 (word 18446744073709551615);
           word_xor y5 (word 18446744073709551615);
           word_xor y6 (word 18446744073709551615);
           word_xor y7 (word 18446744073709551615);
           word_xor y8 (word 511)] =
         p_521 - bignum_of_wordlist [y0;y1;y2;y3;y4;y5;y6;y7;y8]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(y8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `n < 2 EXP 521 - 1 ==> n DIV 2 EXP 512 < 2 EXP 9`) o
     REWRITE_RULE[P_521]) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
  SUBGOAL_THEN `!x:int64. word_xor x (word 18446744073709551615) = word_not x`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[p_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
  SUBGOAL_THEN
   `&(val(word_xor y8 (word 511):int64)):real =
    &(val(word 511:int64)) - &(val(y8:int64))`
  SUBST1_TAC THENL[ALL_TAC; CONV_TAC WORD_REDUCE_CONV THEN REAL_ARITH_TAC] THEN
  ONCE_REWRITE_TAC[WORD_XOR_SYM] THEN
  REWRITE_TAC[ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
  ASM_SIMP_TAC[WORD_XOR_MASK_WORD; VAL_WORD_SUB_CASES] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE `n < 2 EXP 9 ==> n <= 511`)) THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  SIMP_TAC[REAL_OF_NUM_SUB]);;

let p521_hmb_stack_addr ofs =
  if ofs = 0 then `stackpointer:int64`
  else mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
               mk_comb(`word:num->int64`,mk_small_numeral ofs));;

let p521_hmb_storeentry_goal execth off pofs =
  let pt = p521_hmb_stack_addr pofs
  and pt72 = p521_hmb_stack_addr (pofs + 72) in
  list_mk_forall
   ([`pc:num`; `tables:num`; `stackpointer:int64`; `row:int64`; `idx:num`;
     `x:num`; `y:num`; `b:bool`],
  p521_hmb_offset_inst ["off",off; "fin",off + 0x64]
  (p521_hmb_code_inst execth
  (subst [pt,`pt:int64`; pt72,`pt72:int64`]
  `aligned 16 stackpointer /\
   nonoverlapping (word pc,p521_hmb_main_size) (pt:int64,144) /\ y < p_521
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 ((p521_hmb_main_mc:num->num->byte list) pc tables) /\
               read PC s = word(pc + off) /\ read SP s = stackpointer /\
               read Q16 s = p521_hmb_sel_entry row (idx + 1) 0 s /\
               read Q17 s = p521_hmb_sel_entry row (idx + 1) 1 s /\
               read Q18 s = p521_hmb_sel_entry row (idx + 1) 2 s /\
               read Q19 s = p521_hmb_sel_entry row (idx + 1) 3 s /\
               read Q20 s = p521_hmb_sel_entry row (idx + 1) 4 s /\
               read Q21 s = p521_hmb_sel_entry row (idx + 1) 5 s /\
               read Q22 s = p521_hmb_sel_entry row (idx + 1) 6 s /\
               read Q23 s = p521_hmb_sel_entry row (idx + 1) 7 s /\
               read Q24 s = p521_hmb_sel_entry row (idx + 1) 8 s /\
               bignum_from_memory (word_add row (word(144 * idx)),9) s = x /\
               bignum_from_memory (word_add row (word(144 * idx + 72)),9) s =
               y /\
               read X28 s =
               (if b then word 18446744073709551615 else word 0:int64))
          (\s. read PC s = word(pc + fin) /\
               bignum_from_memory (pt,9) s = x /\
               bignum_from_memory (pt72,9) s = (if b then p_521 - y else y))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pt,144)])`)));;

(* The storeentry block at byte offset off, storing to stackpointer + pofs:  *)
(* P521_HMB_QRULE_TAC applies a rule to the facts about Q registers.       *)

let p521_hmb_is_qread tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),_) ->
       String.length c >= 2 && c.[0] = 'Q'
   | _ -> false);;

let P521_HMB_QRULE_TAC rule =
  RULE_ASSUM_TAC(fun th ->
    if p521_hmb_is_qread(concl th) then rule th else th);;

let P521_HMB_STOREENTRY_PROVE execth off pofs =
  time prove(p521_hmb_storeentry_goal execth off pofs,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[p521_hmb_sel_entry; ADD_SUB; BIGNUM_FROM_MEMORY_BYTES] THEN
    BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
    (ENSURES_INIT_TAC "s0" THEN
     ABBREV_TAC `ent = word_add row (word(144 * idx)):int64` THEN
     SUBGOAL_THEN
      `!c. word_add row (word (144 * idx + 16 * c)):int64 =
           word_add ent (word (16 * c))`
     (fun th -> P521_HMB_QRULE_TAC(REWRITE_RULE[th])) THENL
      [GEN_TAC THEN EXPAND_TAC "ent" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
     SUBGOAL_THEN
      `word_add row (word (144 * idx + 72)):int64 = word_add ent (word 72)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
      [EXPAND_TAC "ent" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
     P521_HMB_QRULE_TAC(REWRITE_RULE[WORD_ADD_0] o
                        CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
     P521_HMB_QRULE_TAC
      (REWRITE_RULE[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)]) THEN
     P521_HMB_QRULE_TAC
      (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
     BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(ent,8 * 9)) s0` THEN
     BIGNUM_LDIGITIZE_TAC "y_"
      `read (memory :> bytes(word_add ent (word 72),8 * 9)) s0` THEN
     ARM_STEPS_TAC execth (1--5) THEN
     MEMORY_SPLIT_TAC 1 THEN
     RULE_ASSUM_TAC(REWRITE_RULE[P521_HMB_SCAN_JOIN_SUBWORD]) THEN
     ARM_STEPS_TAC execth (6--25) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
     CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
     ASM_REWRITE_TAC[WORD_XOR_0; WORD_AND_0] THEN
     TRY(FIRST_ASSUM(SUBST1_TAC o SYM o
          check (fun th -> rand(concl th) = `y:num`)) THEN
         MATCH_MP_TAC P521_HMB_XOR_NEG THEN ASM_REWRITE_TAC[])));;

(* ------------------------------------------------------------------------- *)
(* The precomputed table (46224 bytes) has entries of 144 bytes (x then y, 9 *)
(* little-endian words each): 64 for each block m = 4, 3, 2, 1, 0, then -G   *)
(* (the same table as in x86/p521/p521_jscalarmulbase.S). Entry idx of block *)
(* m is the affine form of p521_hmb_entry m idx * G (P521_HMB_ENTRY_THM).    *)
(* As in x86/proofs/utils/p521_scalarmulbase_common.ml, with represents2_p521 *)
(* the affine representation of arm/proofs/p521_jmixadd.ml.                 *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_REPRESENTS2 = prove
 (`!P x y. x < p_521 /\ y < p_521 /\ P = SOME(&x,&y)
           ==> represents2_p521 P (x,y)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[represents2_p521; paired; modular_decode] THEN
  ASM_SIMP_TAC[INT_REM_LT; INT_POS; INT_OF_NUM_LT]);;

let P521_HMB_REPRESENTS2_RULE =
  let red = REWRITE_CONV[p_521] THENC NUM_REDUCE_CONV in
  fun th ->
    let p,r = dest_eq(concl th) in
    let x,y = dest_pair(rand r) in
    let th1 = SPECL [p; rand x; rand y] P521_HMB_REPRESENTS2 in
    let ant = lhand(concl th1) in
    MP th1 (CONJ (EQT_ELIM(red(lhand ant)))
                 (CONJ (EQT_ELIM(red(lhand(rand ant)))) th));;

let P521_HMB_BYTES_LOADED_TAC datadef =
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` datadef)];;

let p521_hmb_table_entries () =
  P521_HMB_REPRESENTS2_RULE
   (SIMP_RULE[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_521]
     P521_HMB_NEG_G_THM) ::
  flat(map (fun m -> map (fun idx ->
                            P521_HMB_REPRESENTS2_RULE(P521_HMB_ENTRY_THM m idx))
                         (0--63))
           (0--4));;

let P521_HMB_TABLE_TAC bldth datadef =
  let tbl = Hashtbl.create 10000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith "P521_HMB_TABLE_TAC: read not found"
    else failwith "P521_HMB_TABLE_TAC" in
  let FILL_TAC (asl,w) =
    Hashtbl.clear tbl;
    List.iter
     (fun c -> Hashtbl.replace tbl (string_of_term(lhs(concl c))) c)
     (CONJUNCTS(snd(hd asl)));
    ALL_TAC (asl,w) in
  REWRITE_TAC[GSYM bldth; datadef] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  FILL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC(p521_hmb_table_entries ()) THEN CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The (bf,mask) pairs: pair 5 * (14 - i) + (4 - m) is for block m in round  *)
(* i (i < 15, m < 5); pair 75 is the dummy (1,0).                            *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_PAIR = prove
 (`!u i m. i < 15 /\ m < 5
           ==> p521_hmb_pbf u (5 * (14 - i) + (4 - m)) =
               word(p521_hmb_idx u m i + 1) /\
               p521_hmb_pmask u (5 * (14 - i) + (4 - m)) =
               (if p521_hmb_neg u m i then word 18446744073709551615
                else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_hmb_pbf; p521_hmb_pmask] THEN
  SUBGOAL_THEN `~(5 * (14 - i) + (4 - m) = 75)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(5 * (14 - i) + (4 - m)) MOD 5 = 4 - m /\
                (5 * (14 - i) + (4 - m)) DIV 5 = 14 - i`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `14 - i`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `4 - m`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `4 - (4 - m) = m /\ 14 - (14 - i) = i`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

let P521_HMB_PAIR_DUMMY = prove
 (`!u. p521_hmb_pbf u 75 = word 1 /\ p521_hmb_pmask u 75 = word 0`,
  REWRITE_TAC[p521_hmb_pbf; p521_hmb_pmask]);;

let P521_HMB_VAL_BF = prove
 (`!u m i. val(word(p521_hmb_idx u m i + 1):int64) = p521_hmb_idx u m i + 1 /\
           1 <= val(word(p521_hmb_idx u m i + 1):int64) /\
           val(word(p521_hmb_idx u m i + 1):int64) <= 64`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] P521_HMB_IDX_BOUND) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word(p521_hmb_idx u m i + 1):int64) = p521_hmb_idx u m i + 1`
   SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    UNDISCH_TAC `p521_hmb_idx u m i < 64` THEN ARITH_TAC;
    UNDISCH_TAC `p521_hmb_idx u m i < 64` THEN ARITH_TAC]);;

let P521_HMB_PBF_RANGE = prove
 (`!u j. 1 <= val(p521_hmb_pbf u j) /\ val(p521_hmb_pbf u j) <= 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_hmb_pbf] THEN COND_CASES_TAC THEN
  REWRITE_TAC[P521_HMB_VAL_BF; VAL_WORD_1] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The digit pair reads in the address form of the ldp at the digit pointer
   word_add sp (word(d + 16 * j)), the array being at sp + d. *)

let P521_HMB_DIGITS_READ_OFFSET = prove
 (`!d sp u s j.
      read (memory :> bytes(word_add sp (word d),1216)) s =
      p521_hmb_digits u /\ j < 76
      ==> read (memory :> bytes64 (word_add sp (word(d + 16 * j)))) s =
          p521_hmb_pbf u j /\
          read (memory :> bytes64 (word_add sp (word((d + 16 * j) + 8)))) s =
          p521_hmb_pmask u j`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP P521_HMB_DIGITS_READ) THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add sp (word d)) (word(16 * j)):int64 =
    word_add sp (word(d + 16 * j))`;
   WORD_RULE
   `word_add (word_add sp (word d)) (word(16 * j + 8)):int64 =
    word_add sp (word((d + 16 * j) + 8))`]);;

(* The selected, possibly negated, entry represents d(m,i) * G: the form     *)
(* consumed by the mixed addition. The negation p_521 - y needs y <> 0.      *)

let P521_HMB_REPRESENTS2_ALT = prove
 (`!P x y. represents2_p521 P (x,y) <=>
           x < p_521 /\ y < p_521 /\ P = SOME(&x,&y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents2_p521; paired; modular_decode] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b ==> (c <=> d)) ==> (a /\ b /\ c <=> a /\ b /\ d)`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&x rem &p_521 = &x /\ &y rem &p_521 = &y`
   (fun th -> REWRITE_TAC[th] THEN MESON_TAC[]) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_REM_LT THEN
  ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]);;

let P521_HMB_COMB_REPRESENTS2 = prove
 (`!u m i x y.
        represents2_p521
         (group_zpow p521_group G_521 (p521_hmb_entry m (p521_hmb_idx u m i)))
         (x,y)
        ==> represents2_p521
             (group_zpow p521_group G_521 (p521_hmb_comb u m i))
             (x,if p521_hmb_neg u m i then p_521 - y else y)`,
  REWRITE_TAC[P521_HMB_REPRESENTS2_ALT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P521_HMB_COMB_AFFINE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&x:int`; `&y:int`] P521_HMB_P521_Y_NONZERO) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_ZPOW THEN
    REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_521];
    REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Representation lemmas: an affine point as a Jacobian one (z = 1) and the  *)
(* negation of a Jacobian point, as in x86/proofs/utils/                     *)
(* p521_scalarmulbase_common.ml.                                             *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_REPRESENTS_AFFINE = prove
 (`!P x y. represents2_p521 P (x,y) ==> represents_p521 P (x,y,1)`,
  REWRITE_TAC[represents2_p521; represents_p521; paired; tripled] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[modular_decode; weierstrass_of_affine_p521] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REM_CONV) THEN
  REWRITE_TAC[weierstrass_of_affine_p521]);;

let P521_HMB_REPRESENTS_NEG = prove
 (`!P x y z.
        represents_p521 P (x,y,z)
        ==> P IN group_carrier p521_group
            ==> represents_p521 (group_inv p521_group P)
                   (x,(if y = 0 then 0 else p_521 - y),z)`,
  REWRITE_TAC[represents_p521] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_521`; `ring_neg (integer_mod_ring p_521) (&3)`;
    `&b_521:int`;
    `tripled (modular_decode (576,p_521)) (x,y,z)`]
   WEIERSTRASS_OF_JACOBIAN_NEG) THEN
  ASM_REWRITE_TAC[jacobian_point; GSYM nistp521; P521_GROUP; tripled] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521] THEN
    REWRITE_TAC[b_521; IN_INTEGER_MOD_RING_CARRIER; p_521;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM p_521] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THEN
    MATCH_MP_TAC MODULAR_DECODE THEN
    REWRITE_TAC[p_521] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[jacobian_neg; INTEGER_MOD_RING_CLAUSES; nistp521] THEN
    REWRITE_TAC[PAIR_EQ] THEN REWRITE_TAC[modular_decode] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_LNEG] THEN
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM; MOD_LT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ABS_NUM; MOD_0] THEN
    ASM_SIMP_TAC[INT_OF_NUM_SUB; LT_IMP_LE; INT_OF_NUM_EQ] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for a mixed addition with the scan as a local subroutine.         *)
(* ------------------------------------------------------------------------- *)

(* The setup code leaves v28 = 1 in both lanes as a numeral. *)

let P521_HMB_DUP1_NUM = prove
 (`word 18446744073709551617:int128 = word_duplicate (word 1:int64)`,
  CONV_TAC WORD_REDUCE_CONV);;

(* At the end of the scan: v_(16+k) = p521_hmb_scan_sel tt bf 64 k as
   p521_hmb_sel_entry row (val bf) k in the current state. *)

let P521_HMB_SCAN_SEL_TO_ENTRY_TAC : tactic =
  fun (asl,w) ->
    let s = rand w in
    let rowth = p521_hmb_scan_find_row asl s in
    let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
    let find_th tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if is_eq c && is_comb(lhs c) && rand(lhs c) = s then
        match rhs c with
          Comb(Comb(Comb(Comb(Const("p521_hmb_scan_sel",_),tt),bf),e),k)
            when e = `64` ->
             let vbf = mk_comb(`val:int64->num`,bf) in
             let kth = EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (k,`9`))) in
             TRANS th (MP (SPECL [row; tt; s; bf; k] P521_HMB_SCAN_SEL_64)
               (CONJ rowth (CONJ (find_th (mk_binary "<=" (`1`,vbf)))
                  (CONJ (find_th (mk_binary "<=" (vbf,`64`))) kth))))
        | _ -> th
      else th) (asl,w);;

(* ARM_ADD_RETURN_STACK_TAC, except that X29, an input of the mixed addition
   with the scan (the row pointer, read X29 s = row in the precondition),
   is preserved as an existing value like SP and X30 rather than through a
   fresh init_X29 variable. *)

let P521_JSMB_ADD_RETURN_STACK_TAC =
  let sp_tm = `SP` and x30_tm = `X30` and x29_tm = `X29`
  and dqd_thm = WORD_BLAST `(word_zx:int128->int64)(word_zx(x:int64)) = x` in

  fun ?(pre_post_nsteps:(int*int) option) execth coreth reglist stackoff ->
    let is_coreth_safety = is_exists (concl coreth) in
    let regs = dest_list reglist in

    (* is_coreth_safety must hold iff the current goalstate is
       `exists ...`. *)
    (fun (asl,w) ->
      if is_coreth_safety <> (is_exists w) then
        failwith "coreth must be `exists ..` iff the conclusion is"
      else ALL_TAC (asl,w)) THEN

    (* The number of steps that ARM_STEPS will take before/after BIGSTEP. *)
    let pre_n,post_n =
      match pre_post_nsteps with
      | Some (a,b) -> a,b
      | None ->
        let n = let n0 = (length regs + 1 (* +1 if len is odd *)) / 2 in
                    if 16 * n0 = stackoff then n0 else n0 + 1 in
        (n,n) in
    (if is_coreth_safety then
      ASSUME_CALLEE_SAFETY_TAC coreth "" THEN
      (* f_events of the current goal will have additional args, compared to
         f_events of coreth: returnaddress and stackpointer. This will be
         filled in later. *)
      META_EXISTS_TAC THEN
      check_forallvars_tac THEN
      FIRST_X_ASSUM (fun th -> MP_TAC (ONCE_REWRITE_RULE[append_lemma]th))
     else
      (* th is functional correctness *)
      check_forallvars_tac THEN
      MP_TAC coreth) THEN

    REWRITE_TAC [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                 MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                 MODIFIABLE_UPPER_SIMD_REGS;
                 fst execth (* Length of mc *)] THEN
    (if is_coreth_safety then
      (* push e_stack_spill to the innermost var of forall *)
      REPEAT(CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV[swap_forall])) THEN
             MATCH_MP_TAC mono3lemma THEN GEN_TAC) THEN
      CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV[swap_forall]))
     else
      REPEAT(MATCH_MP_TAC mono2lemma THEN GEN_TAC)) THEN
    (if vfree_in sp_tm (concl coreth) then
      DISCH_THEN(fun th -> WORD_FORALL_OFFSET_TAC stackoff THEN MP_TAC th) THEN
      MATCH_MP_TAC MONO_FORALL THEN GEN_TAC
     else
      MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
      DISCH_THEN(fun th ->
        WORD_FORALL_OFFSET_TAC stackoff THEN MP_TAC th)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
    REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
    DISCH_THEN(fun th ->
      REPEAT GEN_TAC THEN
      TRY(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
      MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    (if is_coreth_safety then
      (* Finally turn '(forall e_stack_spill. ..) ==> ...' to
         'exists e_stack_spill. .. ==> ...' *)
      ONCE_REWRITE_TAC[GSYM LEFT_EXISTS_IMP_THM] THEN
      META_EXISTS_TAC
     else
      ALL_TAC) THEN
    TRY(ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ALIGNED_WORD_TAC THEN
      TRY DISJ2_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC]) THEN
    DISCH_THEN(fun th ->
      ((ENSURES_EXISTING_PRESERVED_TAC sp_tm THEN
       (if mem x30_tm regs then ENSURES_EXISTING_PRESERVED_TAC x30_tm
        else ALL_TAC) THEN
       (if mem x29_tm regs then ENSURES_EXISTING_PRESERVED_TAC x29_tm
        else ALL_TAC) THEN
       MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC
                             ("init_"^fst(dest_const c)) c)
                 (subtract regs [x30_tm; x29_tm]))
        ORELSE
        FAIL_TAC ("callee-save registers are still in MAYCHANGE, or " ^
          "`read X30 s` does not exist in precondition")) THEN
      REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC execth (1--pre_n) THEN
      MP_TAC th) THEN
    ARM_BIGSTEP_TAC execth ("s"^string_of_int(pre_n+1)) THEN
    (* ARM_BIGSTEP_TAC may leave an additional subgoal about precondition.
       If the precondition is about event trace, solve here. *)
    (if is_coreth_safety then
      TRY
        (TRY (GEN_REWRITE_TAC I [append_e2_nil]) THEN
         TRY (CONV_TAC (LAND_CONV CONS_TO_APPEND_CONV)) THEN
         BINOP_TAC THENL [ UNIFY_REFL_TAC; REFL_TAC ] THEN
         NO_TAC)
     else ALL_TAC) THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN
    ARM_STEPS_TAC execth ((pre_n+2)--(pre_n+post_n+2)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[dqd_thm];;

(* ------------------------------------------------------------------------- *)
(* General tactics for the main proofs. Those that depend on the frame or    *)
(* on the representation of the accumulator are in the function files.       *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_pc_plus n =
  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n);;

(* The current state number of the goal (eventually arm P sN). *)

let p521_hmb_state_num (asl,w) =
  let sname = name_of(rand w) in
  int_of_string (String.sub sname 1 (String.length sname - 1));;

let P521_HMB_CALL_TAC tac =
  W(fun g -> tac (p521_hmb_state_num g + 1));;

(* Abbreviate the reads of 9 words at stackpointer + ofs in the state sname
   as the variables v, for the pairs (v,ofs) in the list vofs. *)

let P521_HMB_ABBREV_STACK_TAC sname vofs =
  let sv = mk_var(sname,`:armstate`) in
  MAP_EVERY (fun (v,ofs) ->
    ABBREV_TAC (mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral ofs,`ofs:num`; sv,`s:armstate`]
       `read (memory :> bytes(word_add stackpointer (word ofs),8 * 9)) s`)))
   vofs;;

(* Rewrite only the assumptions that mention the given state. *)

let P521_HMB_STATE_ASM_REWRITE_TAC sname ths =
  let sv = mk_var(sname,`:armstate`) in
  RULE_ASSUM_TAC(fun th -> if free_in sv (concl th) then REWRITE_RULE ths th
                           else th);;

(* word_add (word_add x (word a)) (word b) = word_add x (word c), a + b = c. *)

let P521_HMB_PTR_EQ_TAC =
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;;

(* The mixed-addition result assumption. *)

let p521_hmb_is_madd_result th =
  is_forall(concl th) &&
  can (find_term (fun t -> is_const t && fst(dest_const t) = "group_mul"))
      (concl th);;

(* ------------------------------------------------------------------------- *)
(* The digit pairs used in the code: pair 5 * (14 - i) + (4 - m) for block m *)
(* in round i, in round 14 the pairs 0..4 and in the loop iteration j        *)
(* (round 13 - j) the pairs 5 * j + 5 + r for block 4 - r.                   *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_PAIR_LOOP = prove
 (`!u j r. j < 14 /\ r < 5
           ==> p521_hmb_pbf u (5 * j + 5 + r) =
               word(p521_hmb_idx u (4 - r) (13 - j) + 1) /\
               p521_hmb_pmask u (5 * j + 5 + r) =
               (if p521_hmb_neg u (4 - r) (13 - j)
                then word 18446744073709551615 else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `13 - j`; `4 - r`] P521_HMB_PAIR) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `5 * (14 - (13 - j)) + (4 - (4 - r)) = 5 * j + 5 + r`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let P521_HMB_PAIR_ROUND14 =
  map (fun r ->
    let th = SPECL [`u:num`; `14`; mk_small_numeral (4 - r)] P521_HMB_PAIR in
    GEN `u:num` (CONV_RULE NUM_REDUCE_CONV
      (MP th (ARITH_RULE(lhand(concl th))))))
  (0--4);;

let P521_HMB_PAIR_LOOPS =
  map (fun r ->
    let th = SPECL [`u:num`; `j:num`; mk_small_numeral r] P521_HMB_PAIR_LOOP in
    GENL [`u:num`; `j:num`]
     (CONV_RULE (DEPTH_CONV NUM_RED_CONV THENC REWRITE_CONV[]) th))
  (0--4);;

(* ------------------------------------------------------------------------- *)
(* The stored table entries and the mixed-addition results.                  *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_is_entry_fact th =
  let c = concl th in
  not(is_forall c) &&
  can (find_term (fun t -> try fst(dest_const t) = "p521_hmb_entry"
                           with Failure _ -> false)) c;;

(* Given the madd-scan result assumption, prove the represents goal for
   group_zpow G (p521_hmb_acc u i m) from p1 and p2, with the no-doubling
   fact nodbl, the group step accstep and arithmetic rewrites arith. *)

let P521_HMB_MADD_RESULT_TAC p1 p2 nodbl accstep arith =
  FIRST_X_ASSUM(MP_TAC o SPECL [p1; p2] o check p521_hmb_is_madd_result) THEN
  MP_TAC nodbl THEN MP_TAC accstep THEN
  REWRITE_TAC arith THEN ASM_REWRITE_TAC[ADD_CLAUSES; ARITH] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* The represents2 fact for the entry just stored (comb form), from the
   table fact for p521_hmb_entry m idx. *)

let P521_HMB_COMB_FACT_TAC =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> try fst(dest_const t) = "p521_hmb_entry"
                                with Failure _ -> false)) (concl th) &&
       not(is_forall(concl th))
    then ASSUME_TAC(MATCH_MP P521_HMB_COMB_REPRESENTS2 th)
    else failwith "P521_HMB_COMB_FACT_TAC") THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "p521_hmb_entry"
                             with Failure _ -> false)) (concl th) &&
    not(is_forall(concl th))));;

(* ------------------------------------------------------------------------- *)
(* Housekeeping for the straight-line parts of the main proof.               *)
(* ------------------------------------------------------------------------- *)

(* Whether a fact mentions a state. *)

let p521_hmb_has_state tm =
  exists (fun v -> type_of v = `:armstate`) (frees tm);;

(* Facts that are no longer needed once an entry has been stored and its     *)
(* represents2 fact derived: the 64-bit reads, the table facts, nonzero      *)
(* y coordinates and the reads of table entries and scan rows.               *)

let P521_HMB_CLEAN_TAC =
  let pats =
   [`read (memory :> bytes64 a) s = x`;
    `read (memory :> bytes (word_add (word t) (word a),8 * 9)) s = x`;
    `read (memory :> bytes (word t,8 * 9)) s = x`;
    `read (memory :> bytes (p,9216)) s = x`] in
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    let c = concl th in
    p521_hmb_is_entry_fact th ||
    (is_neg c && is_eq(rand c) && rand(rand c) = `0`) ||
    exists (fun p -> can (term_match [] p) c) pats);;

(* ------------------------------------------------------------------------- *)
(* The postlude: the fixup addition of -G (used if the scalar is even) and   *)
(* the negation of y (if the scalar was folded and y is nonzero).            *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_TRIPLE_BYTES = prove
 (`!a s. bignum_triple_from_memory (a,9) s =
         (read (memory :> bytes(a,8 * 9)) s,
          read (memory :> bytes(word_add a (word 72),8 * 9)) s,
          read (memory :> bytes(word_add a (word 144),8 * 9)) s)`,
  REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[]);;

let P521_HMB_ZPOW_MINUS1 = prove
 (`group_zpow p521_group G_521 (-- &1) = group_inv p521_group G_521`,
  REWRITE_TAC[P521_HMB_ZPOW_NEG] THEN
  SIMP_TAC[GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_521]);;

(* The conditional negation of the output: y is complemented within its 521
   bits iff it is nonzero (the mask from the or of its words). *)

let P521_HMB_POST_NEG =
  let ys = map (fun i -> mk_var("y" ^ string_of_int i,`:int64`)) (0--8) in
  let bn = mk_comb(`bignum_of_wordlist`,mk_list(ys,`:int64`)) in
  let m =
   `if val (word_sub
             (word_or
               (word_or (word_or (word_or (y0:int64) y1) (word_or y2 y3)) y8)
               (word_or (word_or y4 y5) (word_or y6 y7)))
             (word 0)) = 0
    then word 0 else word 18446744073709551615:int64` in
  let xs = map (fun y -> mk_comb(mk_comb(`word_xor:int64->int64->int64`,y),m))
               (butlast ys) @
           [mk_comb(mk_comb(`word_xor:int64->int64->int64`,last ys),
                    mk_comb(mk_comb(`word_and:int64->int64->int64`,m),
                            `word 511:int64`))] in
  let ltm = mk_comb(`bignum_of_wordlist`,mk_list(xs,`:int64`)) in
  let rtm = mk_cond(mk_eq(bn,`0`),`0`,mk_binary "-" (`p_521`,bn)) in
  prove
  (list_mk_forall(ys,mk_imp(mk_binary "<" (bn,`p_521`),mk_eq(ltm,rtm))),
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[WORD_SUB_0; VAL_EQ_0] THEN
   ASM_CASES_TAC (mk_eq(bn,`0`)) THEN ASM_REWRITE_TAC[] THENL
    [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIGNUM_OF_WORDLIST_EQ_0]) THEN
     REWRITE_TAC[ALL] THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[WORD_OR_0; WORD_XOR_0; WORD_AND_0] THEN
     REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
     ALL_TAC] THEN
   W(fun (asl,w) ->
     let c = find_term (fun t -> is_eq t && rand t = `word 0:int64` &&
                        is_comb(lhs t) &&
                        (try fst(dest_const(fst(strip_comb(lhs t)))) = "word_or"
                         with Failure _ -> false)) w in
     SUBGOAL_THEN (mk_neg c) (fun th -> REWRITE_TAC[th])) THENL
    [REWRITE_TAC[WORD_OR_EQ_0] THEN
     FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [BIGNUM_OF_WORDLIST_EQ_0]) THEN
     REWRITE_TAC[ALL] THEN CONV_TAC TAUT;
     ALL_TAC] THEN
   REWRITE_TAC[WORD_REDUCE_CONV
    `word_and (word 18446744073709551615) (word 511):int64`] THEN
   MATCH_MP_TAC P521_HMB_XOR_NEG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Safety proofs: loops counted down in a register, pointer updates.         *)
(* ------------------------------------------------------------------------- *)

(* The trace before a call may use the public arguments, the loop counters *)
(* and the f_ev* functions.                                                *)

let P521_HMB_EXISTS_E2_TAC : tactic =
  fun (asl,w) ->
    let ok v =
      let n = name_of v in
      mem n ["scalar"; "res"; "tables"; "pc"; "stackpointer"; "i"; "j"] ||
      (String.length n >= 4 && String.sub n 0 4 = "f_ev") in
    EXISTS_E2_TAC (ref (filter ok (frees w))) (asl,w);;

(* The PC after the conditional branch closing a loop counted down in a
   register from k: back to the start unless i + 1 = k. *)

let P521_HMB_LOOP_PC_TAC k =
  let tm = subst [k,`k:num`]
    `~(val (word_sub (word (k - i)) (word 1):int64) = 0) <=> i + 1 < k` in
  fun i ->
    let tm' = subst [i,`i:num`] tm in
    SUBGOAL_THEN tm' SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      W(fun (asl,w) ->
        let t = lhand(rand(lhand w)) in
        SUBGOAL_THEN (mk_eq(t,rand(rand t))) SUBST1_TAC) THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN REFL_TAC];;

(* A loop counter: word_sub (word a) (word b) = word c with a - b = c. *)

let P521_HMB_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

(* The remaining register equations of a final state: pointers (sums of
   offsets) and loop counters. *)

let P521_HMB_SAFE_REGS_TAC =
  REPEAT(CONJ_TAC THENL
   [FIRST [P521_HMB_PTR_EQ_TAC; P521_HMB_COUNTER_TAC; CONV_TAC WORD_RULE];
    ALL_TAC]);;
