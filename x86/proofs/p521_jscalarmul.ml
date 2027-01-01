(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Jacobian scalar multiplication for NIST P-521 in radix 2^58: signed odd   *)
(* 6-bit windows over a table of the 32 odd multiples at one common scale F  *)
(* (no inversion), dword-plane lookups of eight digits at a time. The table, *)
(* the start and the end use integer field kernels with folded linear terms  *)
(* (kmul, ksqr, ladd and lsub); the windows keep the chain state in a vector *)
(* form (the limbs grouped mod 3) and use hybrid kernels (the routines hdbl  *)
(* and hadd: word products by MULX; sums, the Karatsuba recombination and    *)
(* the carries by AVX2). The main code recodes the scalar and calls local    *)
(* routines placed after it, whose theorems are stated for the routines'     *)
(* code at any pc (so that a byte-identical copy in another function can     *)
(* reuse them). The routines compute let-chains of field operations (each    *)
(* binding reduced mod p_521), proved with the hint-driven method of         *)
(* x86/proofs/utils/p521_radix58.ml and its hybrid layer                     *)
(* x86/proofs/utils/p521_hybrid58.ml; the mathematics of the chains (states  *)
(* of the windows at the scale F, the table entries, the recoding) gives the *)
(* final theorem. The routines and the mathematics (the part of the proof    *)
(* that does not depend on the code of the main function) are in             *)
(* x86/proofs/utils/p521_jscalarmul_routines.ml.                             *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/p521_jscalarmul_routines.ml";;

(* The overloading for the proof of the main function, as for the routines'
   proofs before it: arithmetic on num and & as int_of_num (the routines file
   ends with & as real_of_num). *)

prioritize_int();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Code: the function and its trimmed form.                                  *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "x86/p521/p521_jscalarmul.o";;
 ****)

let p521_jscalarmul_mc = define_from_elf "p521_jscalarmul_mc" "x86/p521/p521_jscalarmul.o";;

let p521_jscalarmul_tmc = define_trimmed "p521_jscalarmul_tmc" p521_jscalarmul_mc;;

let P521_JSCALARMUL_EXEC = X86_MK_EXEC_RULE p521_jscalarmul_tmc;;
let v5j_main_goal = `!res scalar point n xyz pc stackpointer.
   ALL (nonoverlapping (stackpointer,15456))
       [(word pc,0x11790); (res,216); (scalar,72); (point,216)] /\
   nonoverlapping (res,216) (word pc,0x11790)
   ==> ensures x86
        (\s. bytes_loaded s (word pc) p521_jscalarmul_tmc /\
             read RIP s = word(pc + 0x11) /\
             read RSP s = word_add stackpointer (word 32) /\
             C_ARGUMENTS [res;scalar;point] s /\
             bignum_from_memory (scalar,9) s = n /\
             bignum_triple_from_memory (point,9) s = xyz)
        (\s. read RIP s = word (pc + 0x801) /\
             !P. P IN group_carrier p521_group /\ represents_p521 P xyz
                 ==> represents_p521 (group_pow p521_group P n)
                                     (bignum_triple_from_memory(res,9) s))
        (MAYCHANGE [RIP] ,, MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                    ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
         MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
         MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
         MAYCHANGE [memory :> bytes(res,216); memory :> bytes(stackpointer,15456)])`;;


(* the main code's blob for the call tactics: the whole trimmed code, the
   constant table at frame + CT = B + 32 + 1904 *)
r58_blob := (p521_jscalarmul_tmc, P521_JSCALARMUL_EXEC);;

let V5J_MAIN_A_TAC =
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC P521_JSCALARMUL_EXEC (1--113) THEN
  X86_SUBROUTINE_SIM_TAC
   (p521_jscalarmul_tmc,P521_JSCALARMUL_EXEC,70908,bignum_mod_n521_9_alt_tmc,V5J_MODN_TH)
   [`read RDI s`; `read RSI s`; `read(memory :> bytes(read RSI s,8 * 9)) s`;
    `pc + 70908`; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] 114 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  ASM_REWRITE_TAC[] THEN V5J_CTAB_TAC;;

let V5J_MAIN_B_TAC =
  V5J_SECTION_INIT_TAC THEN
  BIGNUM_LDIGITIZE_TAC "k_" `read (memory :> bytes (word_add B (word 608),8 * 9)) s0` THEN
  X86_ACCSTEPS_TAC P521_JSCALARMUL_EXEC [2;5;8;11;14;17;20;23;26] (1--68) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8] < n_521`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s26` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `carry_s26 <=> n_521 < bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8]`
     SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
      REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s2; sum_s5; sum_s8; sum_s11; sum_s14; sum_s17; sum_s20;
                        sum_s23; sum_s26] =
    n_521 - bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
     `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8] < n_521`] THEN
    REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    REWRITE_TAC[BITVAL_CLAUSES; ASSUME `~carry_s26`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[v5j_kk; v5j_flip] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n MOD n_521`)) THEN
  REWRITE_TAC[V5J_EVEN_WORD; WORD_AND_1_BITVAL] THEN
  REPEAT CONJ_TAC THENL
   [BOOL_CASES_TAC `bit 0 (k_0:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `n MOD n_521`
                          then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    REWRITE_TAC[WORD_AND_1_BITVAL] THEN
    BOOL_CASES_TAC `bit 0 (k_0:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
    REWRITE_TAC[] THENL
     [MATCH_MP_TAC V5J_TOP_OR THEN MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `n_521` THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_521] THEN ARITH_TAC;
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) &&
           rhs(concl th) = `n_521 - bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5;
                                                        k_6; k_7; k_8]`
        then REWRITE_TAC[GSYM th] THEN MATCH_MP_TAC V5J_TOP_OR THEN
             REWRITE_TAC[th; n_521] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC
        else NO_TAC)]];;

(* a call of a library copy or leaf routine (own mc at offset off of the tmc) *)
let V5J_MLEAF_TAC (off, submc, th) ilist : tactic = fun (asl,w as gl) ->
  let n = r58_state_num (asl,w) in
  let s1 = r58_svar (n + 1) in
  (R58_HIDE_BOUNDS_TAC (X86_STEPS_TAC P521_JSCALARMUL_EXEC [n + 1]) THEN
   R58_HIDE_BOUNDS_TAC
    (X86_SUBROUTINE_SIM_TAC (p521_jscalarmul_tmc, P521_JSCALARMUL_EXEC, off, submc, th)
       ilist (n + 2)) THEN
   FILTER_ASSUM_TAC (fun th -> not (vfree_in s1 (concl th))) THEN
   R58_NESTED_ADDR_TAC THEN
   RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
   R58X_COMPACT_MAYCHANGE_TAC) gl;;
let V5J_MMODP_TAC =
  V5J_MLEAF_TAC (v5j_offmodp, bignum_mod_p521_9_tmc, V5J_MODP_TH) (v5j_lib_ilist v5j_offmodp);;

let V5J_MFROMSAT_TAC =
  let off = v5j_tmcoff v5j_off_r_fromsat in
  V5J_MLEAF_TAC (off, p521_jscalarmul_fromsat_mc, P521_JSCALARMUL_FROMSAT_CALL)
    (v5j_lib_ilist off);;


let V5J_MSEL_TAC m : tactic =
  V5J_MLEAF_TAC (v5j_offsel, p521_jscalarmul_sel_mc, P521_JSCALARMUL_SEL_CALL)
    [`read RSI s`; v5j_mframe; `tab:num`; v5j_d8v m; v5j_pcplus v5j_offsel;
     `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

let V5J_MPICK_TAC c : tactic = fun (asl,w as gl) ->
  let n = r58_state_num (asl,w) in
  let sv = r58_svar n in
  let m = c / 8 and j = c mod 8 in
  let e = mk_comb(mk_comb(`v5j_seln`, `tab:num`), v5j_d8v m) in
  let sg = subst [mk_small_numeral c, `c:num`] `v5j_sg Dsg c` in
  let dfact = v5j_find_fact asl (subst [sv,`s:x86state`]
       `read (memory :> bytes (word_add B (word 8448),96)) s = Dsg`) in
  let bth = CONV_RULE (LAND_CONV (V5J_WORDRED_CONV THENC
                                  ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THENC
                       REWRITE_CONV[GSYM v5j_sg])
     (MP (SPECL [`word_add B (word 8448):int64`; mk_small_numeral c; `96`; `Dsg:num`; sv]
                V5J_READ_BYTES8_SUB)
         (CONJ dfact (ARITH_RULE(subst [mk_small_numeral c, `c:num`] `c + 1 <= 96`)))) in
  let sgok = snd(find (fun (_,th) -> is_forall(concl th) &&
               can (find_term ((=) `v5j_sg Dsg j`)) (concl th) &&
               can (find_term ((=) `255`)) (concl th)) asl) in
  let sth = MP (SPEC (mk_small_numeral c) sgok)
               (ARITH_RULE(mk_binop `(<):num->num->bool` (mk_small_numeral c) `87`)) in
  (ASSUME_TAC bth THEN ASSUME_TAC sth THEN
   V5J_MLEAF_TAC (v5j_offpick, p521_jscalarmul_pick_mc, V5J_PICK_SPEC c)
    [mk_comb(mk_comb(`v5j_ex`, e), mk_small_numeral j);
     mk_comb(mk_comb(`v5j_ey`, e), mk_small_numeral j); sg;
     v5j_pcplus v5j_offpick; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) gl;;

let H58_BATCH_TAC m : tactic =
  let c = 8 * m + 7 in
   (V5J_MSTEPS_TAC 1 THEN V5J_MSEL_TAC m THEN V5J_MSTEPS_TAC 1 THEN H58_MWINDOWS_TAC c);;

let V5J_MTOSAT_TAC : tactic =
  V5J_MLEAF_TAC (v5j_offtosat, p521_jscalarmul_tosat_mc, P521_JSCALARMUL_TOSAT_CALL)
    (v5j_lib_ilist v5j_offtosat) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     can (find_term ((=) `r58_bounded`)) (lhand(concl th)))) THEN
  ANTS_TAC THENL [V5J_WEAKEN_BOUND_TAC; DISCH_TAC];;

let V5J_MOPTNEG_TAC : tactic =
  V5J_MLEAF_TAC (v5j_offoptneg, bignum_optneg_p521_tmc, V5J_OPTNEG_TH)
    [`read RDI s`; `read RSI s`; `read RDX s`; `read(memory :> bytes(read RDX s,8 * 9)) s`;
     v5j_pcplus v5j_offoptneg; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     can (find_term ((=) `p_521`)) (lhand(concl th)))) THEN
  ANTS_TAC THENL [REWRITE_TAC[MOD_LT_EQ; p_521] THEN ARITH_TAC; DISCH_TAC];;

let V5J_MAIN_C_TAC : tactic =
  V5J_SECTION_INIT_TAC THEN H58_MAIN_HB_TAC THEN
  V5J_MBLOB_TAC P521_JSCALARMUL_DIGITS [720] I [] THEN
  V5J_MSTEPS_TAC 2 THEN V5J_MMODP_TAC THEN
  V5J_MSTEPS_TAC 2 THEN V5J_MFROMSAT_TAC THEN V5J_FROMSAT_POST_TAC "xv" THEN
  V5J_MSTEPS_TAC 3 THEN V5J_MMODP_TAC THEN
  V5J_MSTEPS_TAC 2 THEN V5J_MFROMSAT_TAC THEN V5J_FROMSAT_POST_TAC "yv" THEN
  V5J_MSTEPS_TAC 3 THEN V5J_MMODP_TAC THEN
  V5J_MSTEPS_TAC 2 THEN V5J_MFROMSAT_TAC THEN V5J_FROMSAT_POST_TAC "zv" THEN
  V5J_MBLOB_TAC P521_JSCALARMUL_TABLE [7888; 7960; 7024] I [(2416, "tF"); (2488, "tC")] THEN
  V5J_MTAB_TAC THEN
  V5J_MBLOB_TAC P521_JSCALARMUL_PLANES [] (fun _ -> [`tab:num`]) [] THEN
  V5J_MDIG_TAC THEN
  V5J_MSTEPS_TAC 2 THEN V5J_MSEL_TAC 10 THEN
  V5J_SELENT_TAC 10 6 THEN V5J_MPICK_TAC 86 THEN
  V5J_MABBREV_TAC "ye0" 504 THEN
  V5J_MBLOB_TAC P521_JSCALARMUL_START [432; 504; 2488] I
    (map (fun (k,nm) -> (k, nm ^ "0")) v5j_stslots) THEN
  ASSUME_TAC V5J_BOUNDED_2 THEN
  H58_MHSTART_TAC THEN
  V5J_MSTEPS_TAC 1 THEN H58_MABBREV_X3_TAC "x3i" THEN
  H58_MWINDOWS_TAC 85 THEN
  MAP_EVERY H58_BATCH_TAC [9;8;7;6;5;4;3;2;1;0] THEN
  H58_MHSTOUT_TAC THEN
  V5J_MBLOB_TAC P521_JSCALARMUL_END [360; 2416] I [(2632, "Zo")] THEN
  V5J_MSTEPS_TAC 2 THEN V5J_MTOSAT_TAC THEN V5J_MABBREV_AT_TAC "rx" `res:int64` THEN
  V5J_MSTEPS_TAC 2 THEN V5J_MMODP_TAC THEN
  V5J_MSTEPS_TAC 3 THEN V5J_MTOSAT_TAC THEN
  V5J_MABBREV_AT_TAC "ry" `word_add (res:int64) (word 72)` THEN
  V5J_MSTEPS_TAC 3 THEN V5J_MMODP_TAC THEN
  V5J_MSTEPS_TAC 3 THEN V5J_MTOSAT_TAC THEN
  V5J_MABBREV_AT_TAC "rz" `word_add (res:int64) (word 144)` THEN
  V5J_MSTEPS_TAC 3 THEN V5J_MMODP_TAC THEN
  V5J_MSTEPS_TAC 4 THEN V5J_MOPTNEG_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  H58_MAIN_BRIDGE_TAC THEN V5J_MAIN_MATH_TAC;;

let P521_JSCALARMUL_CORRECT = time prove
 (v5j_main_goal,
  V5J_MAIN_INIT_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x3c1` v5j_main_a THEN CONJ_TAC THENL
   [V5J_MAIN_A_TAC; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x587` v5j_main_b THEN CONJ_TAC THENL
   [V5J_MAIN_B_TAC; V5J_MAIN_C_TAC]);;

let p521_jscalarmul_noibt_goal =
 `!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15504),15504))
            [(word pc,LENGTH p521_jscalarmul_tmc); (scalar,72); (point,216)] /\
        ALL (nonoverlapping (res,216))
            [(word pc,LENGTH p521_jscalarmul_tmc); (word_sub stackpointer (word 15504),15512)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p521_jscalarmul_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,9) s = n /\
                  bignum_triple_from_memory (point,9) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p521_group /\
                      represents_p521 P xyz
                      ==> represents_p521
                            (group_pow p521_group P n)
                            (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,216);
                     memory :> bytes(word_sub stackpointer (word 15504),15504)])`;;

let P521_JSCALARMUL_NOIBT_SUBROUTINE_LEMMA = time prove
 (v5j_simd_frame 15 p521_jscalarmul_noibt_goal,
  REWRITE_TAC[fst P521_JSCALARMUL_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P521_JSCALARMUL_EXEC
   (REWRITE_RULE[fst P521_JSCALARMUL_EXEC] P521_JSCALARMUL_CORRECT)
   `[RBX; RBP; R12; R13; R14; R15]` 15504);;

let P521_JSCALARMUL_NOIBT_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15504),15504))
            [(word pc,LENGTH p521_jscalarmul_tmc); (scalar,72); (point,216)] /\
        ALL (nonoverlapping (res,216))
            [(word pc,LENGTH p521_jscalarmul_tmc); (word_sub stackpointer (word 15504),15512)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p521_jscalarmul_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,9) s = n /\
                  bignum_triple_from_memory (point,9) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p521_group /\
                      represents_p521 P xyz
                      ==> represents_p521
                            (group_pow p521_group P n)
                            (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,216);
                     memory :> bytes(word_sub stackpointer (word 15504),15504)])`,
  V5J_FRAME_WEAKEN_TAC P521_JSCALARMUL_NOIBT_SUBROUTINE_LEMMA);;

let P521_JSCALARMUL_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15504),15504))
            [(word pc,LENGTH p521_jscalarmul_mc); (scalar,72); (point,216)] /\
        ALL (nonoverlapping (res,216))
            [(word pc,LENGTH p521_jscalarmul_mc); (word_sub stackpointer (word 15504),15512)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p521_jscalarmul_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,9) s = n /\
                  bignum_triple_from_memory (point,9) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p521_group /\
                      represents_p521 P xyz
                      ==> represents_p521
                            (group_pow p521_group P n)
                            (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,216);
                     memory :> bytes(word_sub stackpointer (word 15504),15504)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE P521_JSCALARMUL_NOIBT_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Correctness of the Windows ABI version.                                   *)
(* ------------------------------------------------------------------------- *)

let p521_jscalarmul_windows_mc = define_from_elf "p521_jscalarmul_windows_mc"
      "x86/p521/p521_jscalarmul.obj";;

let p521_jscalarmul_windows_tmc = define_trimmed "p521_jscalarmul_windows_tmc" p521_jscalarmul_windows_mc;;

let WINDOWS_P521_JSCALARMUL_EXEC = X86_MK_EXEC_RULE p521_jscalarmul_windows_tmc;;

let P521_JSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15696),15696))
            [(word pc,LENGTH p521_jscalarmul_windows_tmc); (scalar,72); (point,216)] /\
        ALL (nonoverlapping (res,216))
            [(word pc,LENGTH p521_jscalarmul_windows_tmc); (word_sub stackpointer (word 15696),15704)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p521_jscalarmul_windows_tmc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,9) s = n /\
                  bignum_triple_from_memory (point,9) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p521_group /\
                      represents_p521 P xyz
                      ==> represents_p521
                            (group_pow p521_group P n)
                            (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,216);
                     memory :> bytes(word_sub stackpointer (word 15696),15696)])`,
  V5J_WINDOWS_CORRECT_TAC
   (p521_jscalarmul_windows_tmc,WINDOWS_P521_JSCALARMUL_EXEC)
   (p521_jscalarmul_tmc,P521_JSCALARMUL_NOIBT_SUBROUTINE_LEMMA)
   15696 (15,0xc0,18,32));;

let P521_JSCALARMUL_WINDOWS_SUBROUTINE_CORRECT = time prove
 (`!res scalar point n xyz pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15696),15696))
            [(word pc,LENGTH p521_jscalarmul_windows_mc); (scalar,72); (point,216)] /\
        ALL (nonoverlapping (res,216))
            [(word pc,LENGTH p521_jscalarmul_windows_mc); (word_sub stackpointer (word 15696),15704)]
        ==> ensures x86
             (\s. bytes_loaded s (word pc) p521_jscalarmul_windows_mc /\
                  read RIP s = word pc /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  WINDOWS_C_ARGUMENTS [res;scalar;point] s /\
                  bignum_from_memory (scalar,9) s = n /\
                  bignum_triple_from_memory (point,9) s = xyz)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  !P. P IN group_carrier p521_group /\
                      represents_p521 P xyz
                      ==> represents_p521
                            (group_pow p521_group P n)
                            (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE [RSP] ,, WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE[memory :> bytes(res,216);
                     memory :> bytes(word_sub stackpointer (word 15696),15696)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE P521_JSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_CORRECT));;

(* a call from the main code, off the entry offset (the blob's routines are
   simulated with the blob at its offset) *)
let V5J_MAIN_SAFE_CALL_TAC allowed (off,blob,submc) args th_name n =
  let simoff = if blob then v5j_mblob else off in
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p521_jscalarmul_tmc,P521_JSCALARMUL_EXEC,simoff,submc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral simoff)] @
       (if blob then [] else [`read RSP s`]) @
       [`read (memory :> bytes64(read RSP s)) s`]) n THENL
     [(fun (asl,w) ->
        let tv = filter (fun v -> starts_with "trace_" (name_of v))
                   (freesl (w :: map (concl o snd) asl)) in
        EXISTS_E2_TAC(ref (allowed @ tv)) (asl,w));
      LABEL_TAC th_name safety_th THEN V5J_SUBST_E2_TAC]);;

(* a call of a hybrid callee (hb among its arguments): the simulation's
   NONOVERLAPPING_TAC does not take hb of the form word_and ... as a base, so
   for the call hb is a variable hb_main with the assumptions
   word_and ... = hb_main (the callee's antecedent on hb), its separation from
   the integer frame and from the code (by H58_HB_NONOV_TAC); after the call
   hb_main is replaced by hb (normalized) everywhere, the separation facts
   dropped, so that the traces are functions of the public variables *)
let H58_MAIN_SAFE_CALL_TAC allowed (off,blob,submc) args th_name n =
  if not (exists (fun a -> aconv a h58_hbw) args)
  then V5J_MAIN_SAFE_CALL_TAC allowed (off,blob,submc) args th_name n else
  let hbv = `hb_main:int64` in
  let args' = map (fun a -> if aconv a h58_hbw then hbv else a) args in
  let eqtm = mk_eq(h58_hbw, hbv) in
  let f1 = subst [mk_small_numeral (h58_f0 + 32), `n:num`; mk_small_numeral h58_hsize, `m:num`]
             `nonoverlapping (stackpointer:int64,n) (hb_main:int64,m)`
  and f2 = subst [mk_small_numeral (v5j_textsize - 4), `n:num`; mk_small_numeral h58_hsize, `m:num`]
             `nonoverlapping (word pc:int64,n) (hb_main:int64,m)` in
  X_CHOOSE_THEN hbv (fun eqth ->
      ASSUME_TAC eqth THEN
      SUBGOAL_THEN f1 ASSUME_TAC THENL
       [REWRITE_TAC[GSYM eqth] THEN H58_HB_NONOV_TAC; ALL_TAC] THEN
      SUBGOAL_THEN f2 ASSUME_TAC THENL
       [REWRITE_TAC[GSYM eqth] THEN H58_HB_NONOV_TAC; ALL_TAC])
    (EXISTS (mk_exists(hbv, eqtm), h58_hbw) (REFL h58_hbw)) THEN
  V5J_MAIN_SAFE_CALL_TAC allowed (off,blob,submc) args' th_name n THEN
  DISCARD_ASSUMPTIONS_TAC (fun th -> concl th = f1 || concl th = f2) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = eqtm then
      SUBST_ALL_TAC(SYM(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV
        NORMALIZE_RELATIVE_ADDRESS_CONV)) th))
    else NO_TAC);;

let V5J_MAIN_SAFE_RUN_TAC : tactic = fun g ->
  let allowed = [`scalar:int64`; `point:int64`; `res:int64`; `pc:num`;
                 `stackpointer:int64`] in
  let pubs = `e:(uarch_event)list` :: allowed in
  let entry off = mk_comb(`word:num->int64`,
                    mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let calls = map (fun (off,blob,submc,_,nm,args) ->
      entry off, H58_MAIN_SAFE_CALL_TAC allowed (off,blob,submc) args nm)
      v5j_main_safe_callees @
    [entry(v5j_mblob + v5j_brel v5j_off_r_windows),
     (fun n (asl,w) ->
        let sv = mk_var("s" ^ string_of_int(n - 1),`:x86state`) in
        let lhsc = subst [sv,`s:x86state`]
          `read (memory :> bytes64 (word_add stackpointer (word 8552))) s` in
        let th = snd(find (fun (_,th) -> let c = concl th in
                       is_eq c && lhs c = lhsc) asl) in
        let ct = rand(rhs(concl th)) in
        H58_MAIN_SAFE_CALL_TAC allowed
          (v5j_mblob + v5j_brel v5j_off_r_windows,true,p521_jscalarmul_routines_mc)
          [ct; v5j_mframe_t; h58_hbw] "H_WINDOWS" n (asl,w))] in
  let stored = ref [] in
  (V5J_SAFE_RUN_TAC ~abbrev:(Some("f_ev_main",stored,H58_MAIN_MEMACCESS_TAC))
     ~compact:H58_MAIN_COMPACT_TAC
     P521_JSCALARMUL_EXEC pubs calls `word(pc + 0x801):int64` THEN
   H58_SAFE_FINISH_TAC stored H58_MAIN_MEMACCESS_TAC) g;;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "p521_jscalarmul" subroutine_signatures)
    P521_JSCALARMUL_CORRECT
    P521_JSCALARMUL_EXEC;;

let P521_JSCALARMUL_SAFE = time prove
 (`exists f_events.
       forall e res scalar point pc stackpointer.
          ALL (nonoverlapping (stackpointer,15456))
              [(word pc,0x11790); (res,216); (scalar,72); (point,216)] /\
          nonoverlapping (res,216) (word pc,0x11790)
          ==> ensures x86
               (\s. bytes_loaded s (word pc) p521_jscalarmul_tmc /\
                    read RIP s = word(pc + 0x11) /\
                    read RSP s = word_add stackpointer (word 32) /\
                    C_ARGUMENTS [res;scalar;point] s /\
                    read events s = e)
               (\s. read RIP s = word (pc + 0x801) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar point res pc stackpointer /\
                         memaccess_inbounds e2
                            [scalar,72; point,216; res,216; stackpointer,15456]
                            [res,216; stackpointer,15456]))
               (MAYCHANGE [RIP] ,,
                MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                           ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
                MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
                MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
                MAYCHANGE [memory :> bytes(res,216);
                            memory :> bytes(stackpointer,15456)])`,
  ASSERT_CONCL_TAC full_spec THEN
  MAP_EVERY (fun (_,_,_,th,nm,_) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm)
    v5j_main_safe_callees THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JSCALARMUL_WINDOWS_SAFE "H_WINDOWS" THEN
  CONCRETIZE_F_EVENTS_TAC
   `\(scalar:int64) (point:int64) (res:int64) (pc:num) (stackpointer:int64).
      f_ev_main scalar point res pc stackpointer:(uarch_event)list` THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  V5J_SAFE_DISCARD_TAC [`e:(uarch_event)list`; `scalar:int64`; `point:int64`;
                        `res:int64`; `pc:num`; `stackpointer:int64`] THEN
  V5J_MAIN_SAFE_RUN_TAC);;

let p521_jscalarmul_noibt_safe_goal =
 `exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15504),15504))
        [word pc,LENGTH p521_jscalarmul_tmc; scalar,72; point,216] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH p521_jscalarmul_tmc;
         word_sub stackpointer (word 15504),15512]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p521_jscalarmul_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 15504))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,72; point,216; res,216;
                       word_sub stackpointer (word 15504),15512]
                      [res,216; word_sub stackpointer (word 15504),15504]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 15504),15504)])`;;

let P521_JSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA = time prove
 (v5j_simd_frame 15 p521_jscalarmul_noibt_safe_goal,
  REWRITE_TAC[fst P521_JSCALARMUL_EXEC] THEN
  X86_ADD_RETURN_STACK_TAC P521_JSCALARMUL_EXEC
   (REWRITE_RULE[fst P521_JSCALARMUL_EXEC] P521_JSCALARMUL_SAFE)
   `[RBX; RBP; R12; R13; R14; R15]` 15504 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P521_JSCALARMUL_NOIBT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15504),15504))
        [word pc,LENGTH p521_jscalarmul_tmc; scalar,72; point,216] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH p521_jscalarmul_tmc;
         word_sub stackpointer (word 15504),15512]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p521_jscalarmul_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 15504))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,72; point,216; res,216;
                       word_sub stackpointer (word 15504),15512]
                      [res,216; word_sub stackpointer (word 15504),15504]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 15504),15504)])`,
  V5J_FRAME_WEAKEN_SAFE_TAC P521_JSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA);;

let P521_JSCALARMUL_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15504),15504))
        [word pc,LENGTH p521_jscalarmul_mc; scalar,72; point,216] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH p521_jscalarmul_mc;
         word_sub stackpointer (word 15504),15512]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p521_jscalarmul_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 15504))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,72; point,216; res,216;
                       word_sub stackpointer (word 15504),15512]
                      [res,216; word_sub stackpointer (word 15504),15504]))
            (MAYCHANGE [RSP] ,,
             MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 15504),15504)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE P521_JSCALARMUL_NOIBT_SUBROUTINE_SAFE));;

(* Windows: as for correctness, the callee with the precise SIMD frame. *)

let V5J_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,th) frame (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[fst P521_JSCALARMUL_EXEC] th) "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[fst wexec] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  V5J_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `read RDX s`;
       pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`scalar:int64`; `point:int64`; `res:int64`;
                       `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  V5J_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let P521_JSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15696),15696))
        [word pc,LENGTH p521_jscalarmul_windows_tmc; scalar,72; point,216] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH p521_jscalarmul_windows_tmc;
         word_sub stackpointer (word 15696),15704]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p521_jscalarmul_windows_tmc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 15696))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,72; point,216; res,216;
                       word_sub stackpointer (word 15696),15704]
                      [res,216; word_sub stackpointer (word 15696),15696]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 15696),15696)])`,
  V5J_WINDOWS_SAFE_TAC
   (p521_jscalarmul_windows_tmc,WINDOWS_P521_JSCALARMUL_EXEC)
   (p521_jscalarmul_tmc,P521_JSCALARMUL_NOIBT_SAFE_SUBROUTINE_LEMMA)
   15696 (15,0xc0,18,32));;

let P521_JSCALARMUL_WINDOWS_SUBROUTINE_SAFE = time prove
 (`exists f_events.
    forall e res scalar point pc stackpointer returnaddress.
        ALL (nonoverlapping (word_sub stackpointer (word 15696),15696))
        [word pc,LENGTH p521_jscalarmul_windows_mc; scalar,72; point,216] /\
        ALL (nonoverlapping (res,216))
        [word pc,LENGTH p521_jscalarmul_windows_mc;
         word_sub stackpointer (word 15696),15704]
        ==> ensures x86
            (\s.
                 bytes_loaded s (word pc) p521_jscalarmul_windows_mc /\
                 read RIP s = word pc /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 WINDOWS_C_ARGUMENTS [res; scalar; point] s /\
                 read events s = e)
            (\s.
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 (exists e2.
                      read events s = APPEND e2 e /\
                      e2 =
                      f_events scalar point res pc
                      (word_sub stackpointer (word 15696))
                      returnaddress /\
                      memaccess_inbounds e2
                      [scalar,72; point,216; res,216;
                       word_sub stackpointer (word 15696),15704]
                      [res,216; word_sub stackpointer (word 15696),15696]))
            (MAYCHANGE [RSP] ,,
             WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE
             [memory :> bytes (res,216);
              memory :> bytes (word_sub stackpointer (word 15696),15696)])`,
  MATCH_ACCEPT_TAC(ADD_IBT_RULE P521_JSCALARMUL_NOIBT_WINDOWS_SUBROUTINE_SAFE));;
