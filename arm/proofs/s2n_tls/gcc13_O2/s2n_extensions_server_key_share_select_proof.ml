(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extensions_server_key_share_select_spec.ml:   *)
(* the paths by the tests of conn, the configuration, the policy, the        *)
(* strongly preferred groups (gp) and whether a strongly preferred group has *)
(* a slot, simulated by S2N_RUN_TAC with the splits on sc, skg, ckg, ckm and *)
(* cc at the branches that depend on them. The search of the strongly        *)
(* preferred groups is the lemma S2N_SKSEL_OUTER, from the header of the     *)
(* outer loop, by induction on the number of groups left, whose iteration    *)
(* uses the lemma S2N_SKSEL_INNER for the 4 slots (the loop unrolled). Both  *)
(* are used as big steps. The call of s2n_set_hello_retry_required is split  *)
(* on the version and the state machine before the call, since its frame and *)
(* its result depend on them.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extensions_server_key_share_select_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_extensions_server_key_share_select"; "plt_tls_get_addr"];;

let S2N_SKSEL_EX = S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas. A zero extension of a zero extension; the comparison of two       *)
(* 16-bit codes after the loads and the CMP of 32-bit registers (the branch  *)
(* condition of the inner loop); the differences of the pointer into the     *)
(* array of slots and its end (the other branch of the inner loop); the      *)
(* comparison of the index of the outer loop with the count; the first index *)
(* with a property; the code of group i of the array, from the bytes of the  *)
(* array; and that the local variable of the policy is not at address 0.     *)
(* ------------------------------------------------------------------------- *)

let S2N_SKSEL_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_SKSEL_ZX_EQ = prove
 (`!x y:int16. word_zx x:int32 = word_zx y <=> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_16; DIMINDEX_32; ARITH]);;

let S2N_SKSEL_CMP = prove
 (`!x y:int16.
     val(word_sub (word_zx(word_zx(word_zx x:int32):int64):int32)
                  (word_zx(word_zx(word_zx y:int32):int64):int32)) = 0 <=>
     x = y`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SIMP_TAC[S2N_SKSEL_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[S2N_SKSEL_ZX_EQ]);;

let S2N_SKSEL_X1_624 = prove
 (`!x:int64. word_sub (word_add x (word 624)) (word_add x (word 648)) =
             word_neg (word 24)`, GEN_TAC THEN CONV_TAC WORD_RULE);;
let S2N_SKSEL_X1_632 = prove
 (`!x:int64. word_sub (word_add x (word 632)) (word_add x (word 648)) =
             word_neg (word 16)`, GEN_TAC THEN CONV_TAC WORD_RULE);;
let S2N_SKSEL_X1_640 = prove
 (`!x:int64. word_sub (word_add x (word 640)) (word_add x (word 648)) =
             word_neg (word 8)`, GEN_TAC THEN CONV_TAC WORD_RULE);;
let S2N_SKSEL_X1S = [S2N_SKSEL_X1_624; S2N_SKSEL_X1_632; S2N_SKSEL_X1_640];;

let S2N_SKSEL_CMPI = prove
 (`!(c:byte) i. i <= val c
        ==> (val(word_sub (word_zx(word_zx c:int32):int64) (word i)) = 0 <=>
             val c = i)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[S2N_SKSEL_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_SKSEL_FIRST_UNIQUE = prove
 (`!n P m. m <= n /\ (!j. j < m ==> ~P j) /\ (m < n ==> P m)
           ==> s2n_sks_first_gcc13_O2 n P = m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `P:num->bool`] S2N_SKSEL_FIRST_PROPS) THEN
  ABBREV_TAC `q = s2n_sks_first_gcc13_O2 n P` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM; GSYM NOT_LT] THEN CONJ_TAC THEN
  DISCH_TAC THEN ASM_MESON_TAC[LTE_TRANS]);;

let S2N_SKSEL_INDEX_UNIQUE = prove
 (`!p0 p1 p2 p3 c0 c1 c2 c3 idv n k.
     k <= n /\
     (!j. j < k
          ==> s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
               (s2n_sks_code_gcc13_O2 idv j) = word 0) /\
     (k < n ==> ~(s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
                   (s2n_sks_code_gcc13_O2 idv k) = word 0))
     ==> s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv n = k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sks_index_gcc13_O2] THEN
  MATCH_MP_TAC S2N_SKSEL_FIRST_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SKSEL_READ16 = prove
 (`!(a:int64) n i s. i < n
     ==> read (memory :> bytes16 (word_add a (word (2 * i)))) s =
         (word(read (memory :> bytes(a,2 * n)) s DIV 2 EXP (16 * i)):int16)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bytes16; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  ABBREV_TAC `m = read memory (s:armstate)` THEN
  SUBGOAL_THEN
   `read (bytes(word_add (a:int64) (word (2 * i)),2)) (m:int64->byte) =
    (read (bytes(a,2 * n)) m DIV 2 EXP (16 * i)) MOD 2 EXP 16`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `2 * n`; `2 * i`; `m:int64->byte`]
      READ_BYTES_DIV) THEN
    REWRITE_TAC[ARITH_RULE `8 * 2 * i = 16 * i`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`word_add a (word (2 * i)):int64`; `2 * n - 2 * i`; `2`;
                  `m:int64->byte`] READ_BYTES_MOD) THEN
    SUBGOAL_THEN `MIN (2 * n - 2 * i) 2 = 2` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `MIN a b = if a <= b then a else b`] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `8 * 2 = 16`] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    REWRITE_TAC[CONV_RULE (ONCE_DEPTH_CONV DIMINDEX_CONV)
      (INST_TYPE [`:16`,`:N`] WORD_MOD_SIZE)]]);;

let S2N_SKSEL_SP = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 64)) (word 56) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 64)) (word 56) =
                         word_sub sp (word 8):int64`; WORD_SUB_EQ_0] THEN
  ASM_CASES_TAC `sp:int64 = word 8` THEN
  ASM_REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64; DIVIDES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* S2N_RUN_TAC (common.ml) with a list of PC offsets at which the run stops  *)
(* (the exits of the loops), used for the lemmas about the loops. Then       *)
(* S2N_SKSEL_PC_TAC resolves the branch at the current state, after a case   *)
(* split, with the word reductions that a branch on a flag needs (CMP of a   *)
(* register with zero or with another value, and the CSET of the test of the *)
(* groups); S2N_SKSEL_VAL_FACT adds the fact val p <> 0 of a pointer p known *)
(* to be non-NULL, which resolves CBZ; S2N_SKSEL_RW_ASM rewrites the         *)
(* assumptions with a fact (not the fact itself).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SKSEL_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_SKSEL_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_SKSEL_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_SKSEL_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if mem n stops then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_SKSEL_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_SKSEL_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_SKSEL_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC(WORD_SUB_0::VAL_WORD_0::WORD_ZX_0::ths) THEN
    CONV_TAC(LAND_CONV(TOP_DEPTH_CONV WORD_RED_CONV THENC
                       TOP_DEPTH_CONV NUM_RED_CONV)) THEN
    REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_SKSEL_VAL_FACT = FIRST_X_ASSUM(fun th ->
   let c = concl th in
   if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
   then ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th)
   else failwith "S2N_SKSEL_VAL_FACT");;

let S2N_SKSEL_RW_ASM th0 =
  RULE_ASSUM_TAC(fun th -> if concl th = concl th0 then th
                           else REWRITE_RULE[th0] th);;

let S2N_SKSEL_IS_ENSURES th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
      (concl th);;

(* ------------------------------------------------------------------------- *)
(* The inner loop (from its header loop2), for the 4 slots of the mutually   *)
(* supported curves: the slot is loaded, a NULL slot ends the search, the    *)
(* code of the curve is compared with the code g, and the loop continues     *)
(* until the end of the array. It is simulated for each of the slots in turn *)
(* (the loop unrolled), with splits on the slot being NULL and on its code   *)
(* being g. The result is s2n_sks_slot of the 4 slots: found (the slot in    *)
(* X2) or not.                                                               *)
(* ------------------------------------------------------------------------- *)

(* INNER *)
let S2N_SKSEL_INNER_STMT =
 `!pc conn p0 p1 p2 p3 c0 c1 c2 c3 g.
    aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
              read PC s =
              word(pc + s2n_extensions_server_key_share_select_loop2) /\
              read X0 s = word_zx(word_zx(g:int16):int32) /\
              read X1 s = word_add conn (word 616) /\
              read X5 s = word_add conn (word 648) /\
              read (memory :> bytes64(word_add conn (word 616))) s = p0 /\
              read (memory :> bytes64(word_add conn (word 624))) s = p1 /\
              read (memory :> bytes64(word_add conn (word 632))) s = p2 /\
              read (memory :> bytes64(word_add conn (word 640))) s = p3 /\
              read (memory :> bytes16(p0)) s = c0 /\
              read (memory :> bytes16(p1)) s = c1 /\
              read (memory :> bytes16(p2)) s = c2 /\
              read (memory :> bytes16(p3)) s = c3)
         (\s. if ~(s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g = word 0)
              then read PC s =
                   word(pc +
                    s2n_extensions_server_key_share_select_loop2_exit2) /\
                   read X2 s =
                   s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g /\
                   read X0 s = word_zx(word_zx g:int32)
              else read PC s =
                   word(pc +
                    s2n_extensions_server_key_share_select_loop2_exit1))
         (MAYCHANGE [PC] ,, MAYCHANGE [X1; X2; X3] ,,
          MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events])`;;

let S2N_SKSEL_INNER_TAC =
  let ex = S2N_SKSEL_EX in
  let stops = [layout "s2n_extensions_server_key_share_select_loop2_exit1";
               layout "s2n_extensions_server_key_share_select_loop2_exit2"] in
  let run = S2N_SKSEL_RUN_TAC (ex,[],stops) in
  let fin =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[s2n_sks_slot_gcc13_O2] in
  let rec slot j =
    let mj = mk_var("p" ^ string_of_int j,`:int64`)
    and midj = mk_var("c" ^ string_of_int j,`:int16`) in
    ASM_CASES_TAC (mk_eq(mj,`word 0:int64`)) THENL
     [S2N_SKSEL_PC_TAC[] THEN fin;
      TRY S2N_SKSEL_VAL_FACT THEN S2N_SKSEL_PC_TAC[] THEN run THEN
      ASM_CASES_TAC (mk_eq(midj,`g:int16`)) THENL
       [S2N_SKSEL_PC_TAC[S2N_SKSEL_CMP] THEN fin;
        S2N_SKSEL_PC_TAC[S2N_SKSEL_CMP] THEN run THEN
        S2N_SKSEL_PC_TAC S2N_SKSEL_X1S THEN
        (if j = 3 then fin else run THEN slot (j+1))]] in
  slot 0;;
let S2N_SKSEL_INNER = prove(S2N_SKSEL_INNER_STMT,
  let ex = S2N_SKSEL_EX in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_SKSEL_RUN_TAC
   (ex,[],[layout "s2n_extensions_server_key_share_select_loop2_exit1";
           layout "s2n_extensions_server_key_share_select_loop2_exit2"]) THEN
  S2N_SKSEL_INNER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The outer loop (from its header loop1) over the n = val cnt strongly      *)
(* preferred groups, by induction on the number of groups left: with i       *)
(* groups already tried, none of which has a slot, either i is the count     *)
(* (the loop ends: none found) or the code of group i is loaded (from the    *)
(* bytes of the array) and the inner loop is a big step: if it finds a slot  *)
(* the loop ends there (group i is the first), and otherwise the induction   *)
(* hypothesis is a big step from the header with i + 1.                      *)
(* ------------------------------------------------------------------------- *)

(* OUTER *)
let S2N_SKSEL_OUTER_STMT =
 `!pc conn gp cnt ids idv p0 p1 p2 p3 c0 c1 c2 c3.
    aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
    ==> !d i. i <= val(cnt:byte) /\ val cnt <= i + d /\
              (!j. j < i
                   ==> s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
                        (s2n_sks_code_gcc13_O2 idv j) = word 0)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    s2n_tls_libs2n_gcc13_O2_mc /\
                  read PC s =
                  word(pc + s2n_extensions_server_key_share_select_loop1) /\
                  read X19 s = conn /\
                  read X4 s = word i /\
                  read X5 s = word_add conn (word 648) /\
                  read X6 s = word_zx(word_zx cnt:int32) /\
                  read X7 s = gp /\
                  read (memory :> bytes64(word_add gp (word 8))) s = ids /\
                  read (memory :> bytes(ids,2 * val cnt)) s = idv /\
                  read (memory :> bytes64(word_add conn (word 616))) s = p0 /\
                  read (memory :> bytes64(word_add conn (word 624))) s = p1 /\
                  read (memory :> bytes64(word_add conn (word 632))) s = p2 /\
                  read (memory :> bytes64(word_add conn (word 640))) s = p3 /\
                  read (memory :> bytes16(p0)) s = c0 /\
                  read (memory :> bytes16(p1)) s = c1 /\
                  read (memory :> bytes16(p2)) s = c2 /\
                  read (memory :> bytes16(p3)) s = c3)
             (\s. if s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv
                      (val cnt) < val cnt
                  then read PC s =
                       word(pc +
                        s2n_extensions_server_key_share_select_loop1_exit1) /\
                       read X2 s =
                       s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
                        (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv
                          (val cnt)) /\
                       read X0 s =
                       word_zx(word_zx(s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0
                                        c1 c2 c3 idv (val cnt)):int32)
                  else read PC s =
                       word(pc +
                        s2n_extensions_server_key_share_select_loop1_exit2))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_SKSEL_OUTER = prove
 (S2N_SKSEL_OUTER_STMT,
  let ex = S2N_SKSEL_EX in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN INDUCT_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THENL
   [(* d = 0: the loop ends with i = val cnt *)
    SUBGOAL_THEN `i = val(cnt:byte)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val(cnt:byte)) =
      val cnt`
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SKSEL_INDEX_UNIQUE THEN
      REWRITE_TAC[LE_REFL; LT_REFL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    S2N_SKSEL_PC_TAC[MP (SPECL [`cnt:byte`; `i:num`] S2N_SKSEL_CMPI)
                      (ASSUME `i <= val(cnt:byte)`)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LT_REFL];
    ALL_TAC] THEN
  (* d = SUC d': the index i is either the count or below it *)
  ASM_CASES_TAC `i = val(cnt:byte)` THENL
   [SUBGOAL_THEN
     `s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val(cnt:byte)) =
      val cnt`
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SKSEL_INDEX_UNIQUE THEN
      REWRITE_TAC[LE_REFL; LT_REFL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    S2N_SKSEL_PC_TAC[MP (SPECL [`cnt:byte`; `i:num`] S2N_SKSEL_CMPI)
                      (ASSUME `i <= val(cnt:byte)`)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `i < val(cnt:byte)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_SKSEL_PC_TAC[MP (SPECL [`cnt:byte`; `i:num`] S2N_SKSEL_CMPI)
                    (ASSUME `i <= val(cnt:byte)`);
                 ARITH_RULE `i < n ==> ~(n = i)`;
                 ASSUME `i < val(cnt:byte)`] THEN
  ARM_STEPS_TAC ex (3--4) THEN
  (* The code of the group i, from the bytes of the array *)
  SUBGOAL_THEN
   `read (memory :> bytes16 (word_add ids (word (2 * val (word i:int64)))))
         s4 = s2n_sks_code_gcc13_O2 idv i` ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word i:int64) = i` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      MP_TAC(ISPEC `cnt:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[s2n_sks_code_gcc13_O2] THEN
    MP_TAC(SPECL [`ids:int64`; `val(cnt:byte)`; `i:num`; `s4:armstate`]
      S2N_SKSEL_READ16) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (5--6) THEN
  (* The search among the slots of the mutually supported curves *)
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `p0:int64`; `p1:int64`; `p2:int64`;
                `p3:int64`; `c0:int16`; `c1:int16`; `c2:int16`; `c3:int16`;
                `s2n_sks_code_gcc13_O2 idv i`] S2N_SKSEL_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARM_BIGSTEP_TAC ex "s7" THEN
  ASM_CASES_TAC
   `s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
     (s2n_sks_code_gcc13_O2 idv i) = word 0` THENL
   [(* No slot with the code of group i: the next index *)
    S2N_SKSEL_RW_ASM
     (ASSUME `s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
               (s2n_sks_code_gcc13_O2 idv i) = word 0`) THEN
    ARM_STEPS_TAC ex (8--9) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o
      check (fun th -> is_forall(concl th) && S2N_SKSEL_IS_ENSURES th)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC; ASM_ARITH_TAC;
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        ASM_CASES_TAC `j:num = i` THENL
         [ASM_REWRITE_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]) THEN
    ARM_BIGSTEP_TAC ex "s10" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* The slot of group i is the first: found *)
    S2N_SKSEL_RW_ASM
     (ASSUME `~(s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
                 (s2n_sks_code_gcc13_O2 idv i) = word 0)`) THEN
    SUBGOAL_THEN
     `s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val(cnt:byte)) = i`
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SKSEL_INDEX_UNIQUE THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(K ALL_TAC) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[s2n_sks_group_gcc13_O2]]);;

(* ------------------------------------------------------------------------- *)
(* The policy pointer is not NULL when one of the two policies is set (it is *)
(* override if that is set, and cpolicy otherwise).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SKSEL_POL_NZ = prove
 (`!override cpolicy pol:int64.
     ~(override = word 0 /\ cpolicy = word 0) /\
     (if override = word 0 then cpolicy else override) = pol
     ==> ~(val pol = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[VAL_EQ_0] THEN ASM_CASES_TAC `override:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: tactics.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SKSEL_VARS =
  [`conn:int64`; `config:int64`; `override:int64`; `cpolicy:int64`;
   `pol:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
   `htype:int32`; `sm:int32`; `eds:int32`; `sc:int64`; `skg:int64`;
   `skm:int64`; `scv:int64`; `cc:int64`; `ckg:int64`; `ckm:int64`;
   `ckc:int64`; `gp:int64`; `cnt:byte`; `ids:int64`; `idv:num`;
   `p0:int64`; `p1:int64`; `p2:int64`; `p3:int64`; `c0:int16`; `c1:int16`;
   `c2:int16`; `c3:int16`; `cid:int16`; `kd:num`; `x2:int64`;
   `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_SKSEL_START =
  MAP_EVERY X_GEN_TAC S2N_SKSEL_VARS THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    ASSUME_TAC(MATCH_MP S2N_SKSEL_SP spal) THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest);;

let S2N_SKSEL_SPLIT t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;

(* Split on a pointer being NULL, with the fact val p <> 0 in the other case *)
let S2N_SKSEL_SPLIT0 v =
  ASM_CASES_TAC (mk_eq(v,`word 0:int64`)) THENL
   [ALL_TAC; TRY S2N_SKSEL_VAL_FACT];;

(* For each assumption ~(p = word 0), the fact ~(val p = 0), which resolves *)
(* CBZ and CBNZ.                                                           *)
let S2N_SKSEL_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_SKSEL_PRES =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22`;;

(* A conjunction of facts about the current state that begins with the PC   *)
(* (the result of a lemma) is split into facts.                              *)
let S2N_SKSEL_SPLIT_PC_CONJ =
  W(fun (asl,w) ->
    let pcr = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_conj c && is_eq(lhand c) && lhand(lhand c) = pcr
      then STRIP_ASSUME_TAC th else failwith "S2N_SKSEL_SPLIT_PC_CONJ"));;

let S2N_SKSEL_SUBS =
  let ex = S2N_SKSEL_EX in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gsp =
    sim S2N_CONNECTION_GET_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and hrr =
    sim S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let hrr_args = [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                  `sv:byte`; `htype:int32`; `sm:int32`; `eds:int32`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  (* The frame and the result of the callee depend on the version and the   *)
  (* state machine: split before the call.                                   *)
  let hrr_entry k =
    ASM_CASES_TAC `val(actual:byte) <= 33` THENL
     [hrr hrr_args k;
      ASM_CASES_TAC `sm:int32 = word 1` THENL
       [hrr hrr_args k; hrr hrr_args k]] in
  let found =
    `s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val(cnt:byte)) <
     val cnt` in
  let outer_entry k =
    MP_TAC(SPECL [`pc:num`; `conn:int64`; `gp:int64`; `cnt:byte`; `ids:int64`;
                  `idv:num`; `p0:int64`; `p1:int64`; `p2:int64`; `p3:int64`;
                  `c0:int16`; `c1:int16`; `c2:int16`; `c3:int16`]
                 S2N_SKSEL_OUTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`val(cnt:byte)`; `0`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LE_REFL; LE_0; ADD_CLAUSES] THEN
      REWRITE_TAC[LT; ADD_CLAUSES]; ALL_TAC] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC ex ("s" ^ string_of_int k) THEN
    W(fun (asl,_) ->
      if exists (fun (_,th) -> concl th = found) asl
      then S2N_SKSEL_RW_ASM (ASSUME found)
      else S2N_SKSEL_RW_ASM (ASSUME(mk_neg found))) THEN
    TRY S2N_SKSEL_SPLIT_PC_CONJ in
  [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_connection_get_security_policy",
    (fun k -> gsp [`conn:int64`; `read X1 s`; `config:int64`;
                   `override:int64`; `cpolicy:int64`; `pc:num`;
                   `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                   `ea:int64`; `el:num`; `ev:num`] k);
   layout "s2n_set_hello_retry_required", hrr_entry;
   layout "s2n_extensions_server_key_share_select_loop1", outer_entry];;

let S2N_SKSEL_RUN = S2N_RUN_TAC (S2N_SKSEL_EX,S2N_SKSEL_SUBS);;

(* The policy pointer is not NULL: the policy is override if set, else      *)
(* cpolicy, and one of them is set.                                         *)
let S2N_SKSEL_POLFACT =
  W(fun (asl,w) ->
    let case_th = snd(find (fun (_,th) -> concl th =
      `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)`) asl)
    and eq_th = snd(find (fun (_,th) -> concl th =
      `(if override:int64 = word 0 then cpolicy else override) = pol`) asl) in
    ASSUME_TAC(MATCH_MP S2N_SKSEL_POL_NZ (CONJ case_th eq_th)));;

let S2N_SKSEL_LEAF =
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC[s2n_sks_kind_gcc13_O2; ARITH_EQ] THEN
  TRY(CONV_TAC WORD_RULE);;

(* The policy pointer is NULL when neither policy is set (and is then      *)
(* replaced by word 0, as its equation would rewrite word 0 into pol).      *)
let S2N_SKSEL_POL0 =
  TRY(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if c = `word 0:int64 = pol` then SUBST_ALL_TAC(SYM th)
    else if c = `pol:int64 = word 0` then SUBST_ALL_TAC th
    else failwith "S2N_SKSEL_POL0"));;

let S2N_SKSEL_PATH =
  STRIP_TAC THEN S2N_SKSEL_POL0 THEN S2N_SKSEL_VALS_TAC THEN
  S2N_SKSEL_PRES THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* ------------------------------------------------------------------------- *)
(* The paths.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SKSEL_PATHP =
  STRIP_TAC THEN S2N_SKSEL_VALS_TAC THEN S2N_SKSEL_POLFACT THEN
  S2N_SKSEL_VALS_TAC THEN S2N_SKSEL_PRES THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* Resolve the branch, run to the end of the function and check the result *)

let S2N_SKSEL_LEAFRUN =
  S2N_SKSEL_PC_TAC[] THEN S2N_SKSEL_RUN THEN S2N_SKSEL_LEAF;;

(* The client sent a key share for a hybrid group: after the test of ckg *)

let S2N_SKSEL_KEM =
  S2N_SKSEL_PC_TAC[] THEN S2N_SKSEL_RUN THEN
  S2N_SKSEL_SPLIT0 `ckm:int64` THENL [S2N_SKSEL_LEAFRUN; S2N_SKSEL_LEAFRUN];;

(* No group of the strongly preferred ones is found, or none exists: the    *)
(* client's curve is kept if there is one, and otherwise HRR                *)

let S2N_SKSEL_NOMATCH =
  S2N_SKSEL_SPLIT0 `cc:int64` THENL [S2N_SKSEL_LEAFRUN; S2N_SKSEL_LEAFRUN];;

(* A strongly preferred group is found, whose slot is p: the client's curve *)
(* is kept if it has the code of the group, and otherwise HRR for the slot  *)

let S2N_SKSEL_FOUND =
  S2N_SKSEL_SPLIT0 `cc:int64` THENL
   [S2N_SKSEL_LEAFRUN;
    S2N_SKSEL_PC_TAC[] THEN S2N_SKSEL_RUN THEN
    ASM_CASES_TAC
     `cid:int16 = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv
                   (val(cnt:byte))` THENL
     [S2N_SKSEL_PC_TAC[S2N_SKSEL_CMP] THEN S2N_SKSEL_RUN THEN S2N_SKSEL_LEAF;
      S2N_SKSEL_PC_TAC[S2N_SKSEL_CMP] THEN S2N_SKSEL_RUN THEN
      S2N_SKSEL_LEAF]];;

(* The server's choice is a curve (skg is NULL): ckg, then the loop *)

let S2N_SKSEL_CURVE tail =
  S2N_SKSEL_PC_TAC[] THEN S2N_SKSEL_RUN THEN
  S2N_SKSEL_SPLIT0 `ckg:int64` THENL
   [S2N_SKSEL_PC_TAC[] THEN S2N_SKSEL_RUN THEN tail; S2N_SKSEL_KEM];;

(* The server's choice is a hybrid group (sc is NULL) *)

let S2N_SKSEL_HYBRID =
  S2N_SKSEL_PC_TAC[] THEN S2N_SKSEL_RUN THEN
  S2N_SKSEL_SPLIT0 `ckg:int64` THENL [S2N_SKSEL_LEAFRUN; S2N_SKSEL_KEM];;

(* The first test of the function after the policy: sc and skg *)

let S2N_SKSEL_XOR cont_h cont_c =
  S2N_SKSEL_SPLIT0 `sc:int64` THENL
   [S2N_SKSEL_SPLIT0 `skg:int64` THENL [S2N_SKSEL_LEAFRUN; cont_h];
    S2N_SKSEL_SPLIT0 `skg:int64` THENL [cont_c; S2N_SKSEL_LEAFRUN]];;

let S2N_SKSEL_MAIN_TAC =
  S2N_SKSEL_START THEN
  S2N_SKSEL_SPLIT `conn:int64 = word 0` THENL
   [(* NULL conn *)
    S2N_SKSEL_PATH THEN S2N_SKSEL_RUN THEN S2N_FINAL_TAC THEN
    TRY(CONV_TAC WORD_RULE);
    S2N_SKSEL_SPLIT `config:int64 = word 0` THENL
     [(* NULL config: the call of s2n_connection_get_security_policy fails *)
      S2N_SKSEL_PATH THEN S2N_SKSEL_RUN THEN
      S2N_SKSEL_XOR S2N_SKSEL_LEAFRUN S2N_SKSEL_LEAFRUN;
      S2N_SKSEL_SPLIT `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
       [(* no policy *)
        S2N_SKSEL_PATH THEN S2N_SKSEL_RUN THEN
        S2N_SKSEL_XOR S2N_SKSEL_LEAFRUN S2N_SKSEL_LEAFRUN;
        S2N_SKSEL_SPLIT `gp:int64 = word 0` THENL
         [(* no strongly preferred groups *)
          S2N_SKSEL_PATHP THEN S2N_SKSEL_RUN THEN
          S2N_SKSEL_XOR S2N_SKSEL_HYBRID (S2N_SKSEL_CURVE S2N_SKSEL_NOMATCH);
          S2N_SKSEL_SPLIT
           `s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv
              (val(cnt:byte)) < val cnt` THENL
           [S2N_SKSEL_PATHP THEN S2N_SKSEL_RUN THEN
            S2N_SKSEL_XOR S2N_SKSEL_HYBRID (S2N_SKSEL_CURVE S2N_SKSEL_FOUND);
            S2N_SKSEL_PATHP THEN S2N_SKSEL_RUN THEN
            S2N_SKSEL_XOR S2N_SKSEL_HYBRID
             (S2N_SKSEL_CURVE S2N_SKSEL_NOMATCH)]]]]];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SKSEL_MAIN_TAC);;
