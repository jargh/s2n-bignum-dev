(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the tail P3 of s2n_pg_tails_spec.ml: the code of                 *)
(* s2n_process_client_hello from 0x516a4 (pc + 333476) to the return, for   *)
(* the whole precondition of the function (the heap, the blocks, the pieces  *)
(* of the map of domain names, the policy structures, the extension tables). *)
(*                                                                           *)
(* What the code does. It stores zero in the stack slot at sp + 56, calls    *)
(* s2n_connection_get_ecc_preferences with that slot, and returns -1 if the  *)
(* call fails (the policy of the connection has no ECC preferences, the      *)
(* error being S2N_ERR_NULL). Otherwise it reads the count of curves in the  *)
(* preferences and chooses the curve: none (NULL) for an empty list; for a   *)
(* list that is not empty, the secp256r1 curve (IANA value 23) when          *)
(* s2n_ecc_preferences_includes_curve says that it is in the list, else the  *)
(* first curve of the list. It continues at 0x516cc, where the tail I (an    *)
(* assumed theorem here) takes over with the chosen curve in x1.             *)
(*                                                                           *)
(* The proof. Two segments are proved for the few facts that their code      *)
(* reads and writes: S_A (0x516a4 to 0x516b8, or to the return when the call *)
(* fails) and S_B (0x516b8 to 0x516cc: the count, the call of                *)
(* s2n_ecc_preferences_includes_curve, the choice). The other facts of the   *)
(* precondition (the atoms J, all but the registers) are kept across them    *)
(* by ENSURES_FRAME_INVARIANT: one keeping theorem is proved for the union   *)
(* of the frames of the segments (the callee's window of 16 bytes below the  *)
(* stack pointer, the slot at sp + 56 and the thread-local block), atom by   *)
(* atom, each atom being apart from the regions of the frame because the     *)
(* read set of the function is apart from the stack (s2n_pgp_helpers.ml).    *)
(* The tail then goes through S_A', S_B' (the segments with J) and the       *)
(* tail I; the error exit of S_A' is closed from the atoms (the heap, the    *)
(* blocks, AWS-LC's region are unchanged). The frame of the function has the *)
(* owned regions of the allocator, so the tail I is used as an ensures       *)
(* theorem with the frame rebased (EVENTUALLY_REBASE), not as a simulated    *)
(* call.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_ecc_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_preferences_includes_curve_spec.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgp_helpers.ml";;

(* ------------------------------------------------------------------------- *)
(* The statement taken apart: the variables, the pure facts, the atoms of    *)
(* the precondition (found by their text, so that a change in the order of   *)
(* the atoms of the statement does not matter), the postcondition and the    *)
(* frame; the registers (the atoms that the segments change) and the kept    *)
(* atoms J (all the others).                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_pgp_flat s =
  let b = Buffer.create (String.length s) in
  let last_space = ref false in
  String.iter (fun c ->
    let c = if c = '\n' then ' ' else c in
    if c = ' ' then
      (if not !last_space then Buffer.add_char b c; last_space := true)
    else (Buffer.add_char b c; last_space := false)) s;
  Buffer.contents b;;

let s2n_pgp_contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0;;

let s2n_pgp_s = `s:armstate`;;

let s2n_pgp_ens_const = `ensures:(armstate->armstate->bool)->(armstate->
  bool)->(armstate->bool)->(armstate->armstate->bool)->bool`;;

let s2n_pgp_stmt = S2N_PGG_TAIL_P3_STMT;;

let (s2n_pgp_vars,s2n_pgp_pure,s2n_pgp_ens) =
  s2n_pgc_stmt3_parts s2n_pgp_stmt;;

let (s2n_pgp_pre,s2n_pgp_post,s2n_pgp_frame) = s2n_pgc_ens_parts s2n_pgp_ens;;

let s2n_pgp_atoms = conjuncts(snd(dest_abs s2n_pgp_pre));;

let s2n_pgp_find_atom pat =
  let cands = filter (fun c ->
    s2n_pgp_contains (s2n_pgp_flat (string_of_term c)) pat) s2n_pgp_atoms in
  match cands with
    [c] -> c
  | [] -> failwith ("s2n_pgp_find_atom: none: " ^ pat)
  | _ -> failwith ("s2n_pgp_find_atom: several: " ^ pat);;

(* the registers, the connection as a number *)
let s2n_pgp_regs_a = map s2n_pgp_find_atom
  ["aligned_bytes_loaded s (word pc)"; "read PC s = word"; "read SP s = ";
   "read X19 s = conn"; "read (memory :> bytes (conn,4280)) s = cci"];;

(* the atoms that the segment of the call of                                *)
(* s2n_connection_get_ecc_preferences reads: the saved registers, the        *)
(* callee's preconditions, the error report, and the heap representation     *)
(* (for the apartness of the policy from the window)                         *)
let s2n_pgp_seg_a_atoms = map s2n_pgp_find_atom
  ["read (memory :> bytes64 stackpointer) s = x29_init";
   "(word_add stackpointer (word 8))) s = returnaddress";
   "(word_add stackpointer (word 16))) s = x19_init";
   "(word_add stackpointer (word 24))) s = x20_init";
   "read (memory :> bytes64 (word (pc + 1047856))) s = tga";
   "read (memory :> bytes8 (word (pc + 1147304))) s = word 0";
   "read (memory :> bytes (ea,el)) s = ev";
   "read (memory :> bytes64 (word_add config (word 96))) s = cpolicy";
   "read (memory :> bytes64 (word_add pol (word 40))) s = eccp";
   "read (memory :> bytes64 (word_add conn (word 8))) s = config";
   "read (memory :> bytes64 (word_add conn (word 16))) s = override";
   "heap_repr h s"];;

(* the atoms kept: all but the registers and the connection number (which is *)
(* in the pre and the post of the segments)                                  *)
let s2n_pgp_J = filter (fun c -> not(mem c s2n_pgp_regs_a)) s2n_pgp_atoms;;
let s2n_pgp_J_abs = mk_abs(s2n_pgp_s, list_mk_conj s2n_pgp_J);;
let s2n_pgp_J_conj = list_mk_conj s2n_pgp_J;;

(* the error case of the postcondition: the first branch of the last         *)
(* conjunct, a conditional on the pointer to the preferences                 *)
let (s2n_pgp_post_s,s2n_pgp_post_body) = dest_abs s2n_pgp_post;;

let (s2n_pgp_eccp_test,(s2n_pgp_errs,s2n_pgp_elp)) =
  dest_cond (el 3 (conjuncts s2n_pgp_post_body));;

let s2n_pgp_slot56 =
 `read (memory :> bytes64 (word_add stackpointer (word 56))) s =
  (eccp:int64)`;;

(* the first curve of the preferences: the secp256r1 curve when it is in the *)
(* list, else the first one, and NULL for an empty list                      *)
let s2n_pgp_curve0 =
 `(if (ecnt:byte) = word 0 then word 0
   else if (?i. i < val ecnt /\ (eids:num->int16) i = word 23)
        then word(pc + 1017648)
        else (ecv:num->int64) 0):int64`;;

(* ------------------------------------------------------------------------- *)
(* The segment A, from 0x516a4: the call of                                 *)
(* s2n_connection_get_ecc_preferences. Its postcondition: the call           *)
(* succeeded (the pointer to the preferences is not NULL), the PC is 0x516b8 *)
(* and the slot at sp + 56 holds the pointer; or the call failed and the     *)
(* function has returned -1 with the error S2N_ERR_NULL.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_pgp_seg_a_pre = mk_abs(s2n_pgp_s,
  list_mk_conj (s2n_pgp_regs_a @ s2n_pgp_seg_a_atoms));;

let s2n_pgp_seg_a_post = mk_abs(s2n_pgp_s, mk_disj(
  list_mk_conj [`~((eccp:int64) = word 0)`; `read PC s = word(pc + 333496)`;
                `read SP s = stackpointer`; `read X19 s = conn`;
                `read (memory :> bytes(conn,4280)) s = (cci:num)`;
                s2n_pgp_slot56],
  mk_conj(`(eccp:int64) = word 0`, s2n_pgp_errs)));;

let s2n_pgp_seg_a_frame =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16);
             memory :> bytes(word_add stackpointer (word 56),8);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PGP_SEG_A_STMT =
  list_mk_forall(s2n_pgp_vars, mk_imp(s2n_pgp_pure,
    list_mk_comb(s2n_pgp_ens_const, [`arm:armstate->armstate->bool`;
      s2n_pgp_seg_a_pre; s2n_pgp_seg_a_post; s2n_pgp_seg_a_frame])));;

let S2N_PGP_ECC_THM =
  S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_pgp_ecc_ilist =
 [`conn:int64`; `word_add stackpointer (word 56):int64`; `config:int64`;
  `override:int64`; `cpolicy:int64`; `eccp:int64`; `pc:num`;
  `read X30 s:int64`; `read SP s:int64`; `tga:int64`; `tlsb:int64`;
  `ea:int64`; `el:num`; `ev:num`];;

let s2n_pgp_win16 = `(word_sub stackpointer (word 16),16):int64#num`;;
let s2n_pgp_bigwin = `(word_sub stackpointer (word 65760),65760):int64#num`;;
let s2n_pgp_sp56 = `(word_add (stackpointer:int64) (word 56),8):int64#num`;;
let s2n_pgp_frame64 = `(stackpointer:int64,64):int64#num`;;
let s2n_pgp_tlsbr = `(tlsb:int64,36):int64#num`;;

(* the policy pointer is the value of its equation only for the call *)
let S2N_PGP_POL_SUBST =
  FIRST_X_ASSUM(fun th ->
    if concl th = `pol:int64 = (if override = word 0 then cpolicy else
      override)` then SUBST_ALL_TAC th else NO_TAC);;

(* the start: the apartness of the windows and of the slot from the read set *)
(* of the function (from the image, the first page, the data and the        *)
(* regions of the allocator) and from the other regions of the statement     *)
let S2N_PGP_START_A =
  S2N_PGT_UNGUARD THEN S2N_PGP_EXPAND_ALLPAIRS THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGT_VALS THEN
  S2N_PGT_UNGUARD THEN
  S2N_PGP_RS_FACTS s2n_pgp_win16 s2n_pgp_bigwin (s2n_pgp_cont_win 16) THEN
  S2N_PGP_RS_FACTS s2n_pgp_sp56 s2n_pgp_frame64 (s2n_pgp_cont_frame 56 8) THEN
  SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 16),16)
    (xa:int64,xl)` ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add (stackpointer:int64) (word 56),8)
    (xa:int64,xl)` ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  S2N_PGC_CONTAINED_DRIVERS THEN
  SUBGOAL_THEN `nonoverlapping (word_add (stackpointer:int64) (word 56),8)
    (word_sub stackpointer (word 16),16)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGP_FRAME_SUB_WIN THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 56):int64 = word 0)` ASSUME_TAC
    THENL [MATCH_MP_TAC S2N_PGP_NZ THEN MAP_EVERY EXISTS_TAC [`8`; `4096`] THEN
           REPEAT CONJ_TAC THENL [NONOVERLAPPING_TAC; ARITH_TAC; ARITH_TAC];
           ALL_TAC] THEN
  S2N_PGT_UNGUARD;;

let S2N_PGP_FIN = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PGP_CALL_A =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGT_EXEC,
    S2N_PGP_ECC_THM) s2n_pgp_ecc_ilist 5;;

let S2N_PGP_SEG_A_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
  THEN STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGP_START_A THEN
  ARM_STEPS_TAC S2N_PGT_EXEC (1--4) THEN
  S2N_PGP_POL_SUBST THEN S2N_PGT_UNGUARD THEN
  ASM_CASES_TAC `(eccp:int64) = word 0` THENL
   [S2N_PGP_CALL_A THEN ARM_STEPS_TAC S2N_PGT_EXEC (6--11) THEN S2N_PGP_FIN;
    S2N_PGP_CALL_A THEN ARM_STEPS_TAC S2N_PGT_EXEC [6] THEN S2N_PGP_FIN];;

let S2N_PGP_SEG_A = prove(S2N_PGP_SEG_A_STMT, S2N_PGP_SEG_A_TAC);;

(* ------------------------------------------------------------------------- *)
(* The segment B, from 0x516b8, for a pointer to the preferences that is not *)
(* NULL: the count of curves; for a count that is not zero, the call of      *)
(* s2n_ecc_preferences_includes_curve for the curve 23 and the choice of the *)
(* curve. It ends at 0x516cc with the curve in x1.                           *)
(* ------------------------------------------------------------------------- *)

let s2n_pgp_regs_b =
 [`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`;
  `read PC s = word(pc + 333496)`; `read SP s = stackpointer`;
  `read X19 s = conn`; `read (memory :> bytes(conn,4280)) s = (cci:num)`];;

let s2n_pgp_seg_b_pre = mk_abs(s2n_pgp_s,
  list_mk_conj (s2n_pgp_regs_b @ [s2n_pgp_slot56;
    s2n_pgp_find_atom
      "~(eccp = word 0) ==> read (memory :> bytes8 eccp) s = ecnt";
    s2n_pgp_find_atom
      "read (memory :> bytes64 (word (pc + 1048376))) s = word (pc + 1017648)"
  ]));;

let s2n_pgp_seg_b_post = mk_abs(s2n_pgp_s, list_mk_conj
  [`read PC s = word(pc + 333516)`; `read SP s = stackpointer`;
   `read X19 s = conn`; mk_eq(`read X1 s`, s2n_pgp_curve0);
   `read (memory :> bytes(conn,4280)) s = (cci:num)`]);;

let s2n_pgp_seg_b_frame =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
  MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_PGP_SEG_B_STMT =
  list_mk_forall(s2n_pgp_vars, mk_imp(
    mk_conj(s2n_pgp_pure, `~((eccp:int64) = word 0)`),
    list_mk_comb(s2n_pgp_ens_const, [`arm:armstate->armstate->bool`;
      s2n_pgp_seg_b_pre; s2n_pgp_seg_b_post; s2n_pgp_seg_b_frame])));;

let S2N_PGP_INC_THM =
  S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_pgp_inc_ilist =
 [`eccp:int64`; `word 23:int16`; `ecnt:byte`; `ecurves:int64`;
  `ecv:num->int64`; `eids:num->int16`; `pc:num`; `read X30 s:int64`];;

let S2N_PGP_B_PCS = S2N_PGP_ZX8_EQ0 :: S2N_PGP_ZX_ZX :: S2N_PGP_VAL_ZX8
  :: [VAL_WORD_0; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
  ARITH];;

let S2N_PGP_INC_CALL = S2N_SUBROUTINE_SIM_TAC
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGT_EXEC, S2N_PGP_INC_THM)
    s2n_pgp_inc_ilist 8;;

let S2N_PGP_START_B =
  S2N_PGT_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PGT_VALS THEN S2N_PGT_UNGUARD;;

let S2N_PGP_SEG_B_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
  THEN STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  S2N_PGP_START_B THEN
  ARM_STEPS_TAC S2N_PGT_EXEC (1--5) THEN
  (ASM_CASES_TAC `(ecnt:byte) = word 0` THEN S2N_PGT_VALS) THENL
    [S2N_PGP_PC_SIMP S2N_PGP_B_PCS [ASSUME `(ecnt:byte) = word 0`;
       ASSUME `val (ecnt:byte) = 0`] THEN
     S2N_PGP_FIN;
     S2N_PGP_PC_SIMP S2N_PGP_B_PCS [ASSUME `~((ecnt:byte) = word 0)`;
       ASSUME `~(val (ecnt:byte) = 0)`] THEN
     ARM_STEPS_TAC S2N_PGT_EXEC (6--7) THEN
     (SUBGOAL_THEN `read (W1 :> bottom_16) s7 = word 23:int16` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                        READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                        DIMINDEX_16] THEN
        CONV_TAC WORD_BLAST; ALL_TAC]) THEN
     (SUBGOAL_THEN `read (memory :> bytes64 (ecurves:int64)) s7 =
                    (ecv:num->int64) 0` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th -> is_forall(concl th)
         && can (find_term (fun u -> u = `ecv:num->int64`)) (concl th))) THEN
        REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0] THEN
        ANTS_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (fun th ->
            concl th = `~(val (ecnt:byte) = 0)`)) THEN ARITH_TAC;
          SIMP_TAC[]];
        ALL_TAC]) THEN
     (ASM_CASES_TAC `?i. i < val (ecnt:byte) /\ (eids:num->int16) i = word 23`
       THENL
       [S2N_PGP_INC_CALL THEN ARM_STEPS_TAC S2N_PGT_EXEC [9] THEN
        ARM_STEPS_TAC S2N_PGT_EXEC [10] THEN S2N_ADRP_TAC THEN
        ARM_STEPS_TAC S2N_PGT_EXEC (11--12) THEN S2N_PGP_FIN;
        S2N_PGP_INC_CALL THEN ARM_STEPS_TAC S2N_PGT_EXEC (9--13) THEN
          S2N_PGP_FIN])];;

let S2N_PGP_SEG_B = prove(S2N_PGP_SEG_B_STMT, S2N_PGP_SEG_B_TAC);;

(* ------------------------------------------------------------------------- *)
(* The keeping of the atoms J across the segments. The segments with the     *)
(* atoms: pre and post of the segment, and J. The keeping theorem is proved  *)
(* once, for the frame of the segment A, which has the frame of the segment  *)
(* B (the thread-local block and X30) among its components: the frame of B   *)
(* is subsumed by that of A.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_pgp_prime_pre psi =
  mk_abs(s2n_pgp_s, mk_conj(snd(dest_abs psi), s2n_pgp_J_conj));;

let s2n_pgp_prime_post qsi =
  mk_abs(s2n_pgp_s, mk_conj(snd(dest_abs qsi), s2n_pgp_J_conj));;

let S2N_PGP_SEG_A'_STMT =
  list_mk_forall(s2n_pgp_vars, mk_imp(s2n_pgp_pure,
    list_mk_comb(s2n_pgp_ens_const, [`arm:armstate->armstate->bool`;
      s2n_pgp_prime_pre s2n_pgp_seg_a_pre;
      s2n_pgp_prime_post s2n_pgp_seg_a_post; s2n_pgp_seg_a_frame])));;

let S2N_PGP_SEG_B'_STMT =
  list_mk_forall(s2n_pgp_vars, mk_imp(
    mk_conj(s2n_pgp_pure, `~((eccp:int64) = word 0)`),
    list_mk_comb(s2n_pgp_ens_const, [`arm:armstate->armstate->bool`;
      s2n_pgp_prime_pre s2n_pgp_seg_b_pre;
      s2n_pgp_prime_post s2n_pgp_seg_b_post; s2n_pgp_seg_b_frame])));;

(* the goal of the keeping: !s s'. J s /\ C s s' ==> J s' *)
let S2N_PGP_KEEP_STMT = list_mk_forall(s2n_pgp_vars, mk_imp(s2n_pgp_pure,
  mk_forall(`s:armstate`, mk_forall(`s':armstate`,
    mk_imp(mk_conj(s2n_pgp_J_conj,
             list_mk_comb(s2n_pgp_seg_a_frame,[`s:armstate`;`s':armstate`])),
           vsubst [`s':armstate`,`s:armstate`] s2n_pgp_J_conj)))));;

let s2n_pgp_A_KEEPS = s2n_pgc_mk_keep_lemmas s2n_pgp_seg_a_frame;;

(* the regions of the frame, each with a region that contains it and the     *)
(* tactic for the containment                                                *)
let s2n_pgp_rs_a =
 [(s2n_pgp_win16, s2n_pgp_bigwin, s2n_pgp_cont_win 16);
  (s2n_pgp_sp56, s2n_pgp_frame64, s2n_pgp_cont_frame 56 8);
  (s2n_pgp_tlsbr, s2n_pgp_tlsbr, MATCH_ACCEPT_TAC S2N_PGP_CONTAINED_REFL)];;

(* the atoms on the stack are apart from the window below the frame *)
let S2N_PGP_STACK_EXTRA =
  MAP_EVERY (fun a ->
    let tm = if a = 0 then
        `nonoverlapping (stackpointer:int64,8)
                        (word_sub stackpointer (word 16),16)`
      else mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
        mk_pair(mk_comb(mk_comb(`word_add:int64->int64->int64`,
                                `stackpointer:int64`),
          mk_comb(`word:num->int64`,mk_small_numeral a)),`8`)),
        `(word_sub stackpointer (word 16),16):int64#num`) in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral a; `8`; `16`]
        S2N_PGP_FRAME_SUB_WIN) THEN
      REWRITE_TAC[WORD_ADD_0] THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ARITH_TAC; ARITH_TAC; ARITH_TAC; FIRST_ASSUM ACCEPT_TAC;
          S2N_PGP_SP_BOUND_TAC];
        DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]) [0; 8; 16; 24; 48];;

let S2N_PGP_KEEP = prove(S2N_PGP_KEEP_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  S2N_PGP_KEEP_TAC s2n_pgp_A_KEEPS s2n_pgp_vars s2n_pgp_seg_a_frame
    s2n_pgp_rs_a S2N_PGP_STACK_EXTRA);;

let S2N_PGP_SEG_A' = prove(S2N_PGP_SEG_A'_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_pgp_seg_a_pre; s2n_pgp_seg_a_post; s2n_pgp_seg_a_frame; s2n_pgp_J_abs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL s2n_pgp_vars S2N_PGP_KEEP) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL s2n_pgp_vars S2N_PGP_SEG_A) THEN ASM_REWRITE_TAC[]]);;

(* the frame of B in that of A *)
let S2N_PGP_B_IN_A = prove
 (list_mk_comb(mk_const("subsumed",[`:armstate`,`:A`;`:armstate`,`:B`]),
    [s2n_pgp_seg_b_frame; s2n_pgp_seg_a_frame]),
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC);;

let S2N_PGP_KEEP_SUBSUMED = prove
 (`!(C:armstate->armstate->bool) C' (J:armstate->bool).
     (!s s'. J s /\ C' s s' ==> J s') /\ C subsumed C'
     ==> (!s s'. J s /\ C s s' ==> J s')`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_PGP_SEG_B' = prove(S2N_PGP_SEG_B'_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_pgp_seg_b_pre; s2n_pgp_seg_b_post; s2n_pgp_seg_b_frame; s2n_pgp_J_abs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (BETA_RULE(ISPECL [s2n_pgp_seg_b_frame; s2n_pgp_seg_a_frame;
      s2n_pgp_J_abs] S2N_PGP_KEEP_SUBSUMED)) THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL s2n_pgp_vars S2N_PGP_KEEP) THEN ASM_REWRITE_TAC[];
      ACCEPT_TAC S2N_PGP_B_IN_A];
    MP_TAC(SPECL s2n_pgp_vars S2N_PGP_SEG_B) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tail. The pure equations of the statement with a variable on the left *)
(* are turned round (rewriting with the assumptions would otherwise replace  *)
(* the variables in the instances of the segment theorems); the facts        *)
(* guarded by the case that the call succeeded are discharged by it.         *)
(* ------------------------------------------------------------------------- *)

let S2N_PGP_FLIP_EQS =
  W(fun (asl,_) ->
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if is_eq c && is_var(lhand c) && type_of(lhand c) <> `:bool` &&
         not(vfree_in (lhand c) (rand c)) &&
         mem (fst(dest_var(lhand c))) ["pol"; "cci"; "ccx"; "pt"]
      then FIRST_X_ASSUM(fun t -> if t = th then ASSUME_TAC(SYM th)
                                  else NO_TAC)
      else ALL_TAC) asl);;

let S2N_PGP_ECCP_NZ_TAC =
  FIRST_ASSUM(fun nz ->
    if concl nz = `~(eccp:int64 = word 0)` then
      W(fun (asl,_) ->
        MAP_EVERY (fun (_,th) ->
          let c = concl th in
          if is_imp c && lhand c = concl nz then
            FIRST_X_ASSUM(fun t ->
              if t = th then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP th nz))
              else NO_TAC)
          else ALL_TAC) asl)
    else NO_TAC);;

(* the snapshot of the blocks gives what the postcondition says of them *)
let S2N_PGP_KEPT_OF = prove
 (`!(blocks:(int64#num)list) cont (sec:int64) (s:armstate).
     ALL (\b. read (memory :> bytes b) s = cont b) blocks
     ==> S2N_CHV2_KEPT blocks cont sec s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_CHV2_KEPT] THEN
  SUBGOAL_THEN `!b. MEM b blocks ==> read (memory :> bytes b) (s:armstate) =
                                      cont b` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\b. read (memory :> bytes b) (s:armstate) = cont b)
                      blocks` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(sec:int64,k:num)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; READ_BYTES_DIV]]);;

(* the regions of the frames of the segments are in those of the function *)
let S2N_PGP_CONT_FACTS =
  SUBGOAL_THEN `contained (word_sub (stackpointer:int64) (word 16),16)
                  (word_sub stackpointer (word 65760),65760)` ASSUME_TAC THENL
   [s2n_pgp_cont_win 16; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (stackpointer:int64) (word 56),8)
                  (stackpointer,64)` ASSUME_TAC THENL
   [s2n_pgp_cont_frame 56 8; ALL_TAC] THEN
  SUBGOAL_THEN `contained (tlsb:int64,36) (tlsb,36)` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC S2N_PGP_CONTAINED_REFL; ALL_TAC];;

(* the frame of a segment is subsumed by that of the function (as           *)
(* ALLOC_SUBSUMED_TAC of alloc_call.ml, with the unfolding of EX that the    *)
(* regions of the frame need, and the containments among the assumptions)    *)
let S2N_PGP_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ALLOC_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN REWRITE_TAC[EX] THEN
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

let S2N_PGP_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_PGP_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* the frame of the function from a frame fact between the same states *)
let S2N_PGP_MONO =
  W(fun (asl,w) ->
     let idem_th = S2N_ERGA_FRAME_IDEMPOT_RULE (rator(rator w)) in
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_PGP_SUBSUMED_TAC idem_th]);;

(* the end of a path that is closed from the facts of the last state: the    *)
(* postcondition (left to the next tactic) and the frame                     *)
let S2N_PGP_TAIL_FIN =
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL
   [ALL_TAC; S2N_PGP_CONT_FACTS THEN S2N_PGP_MONO];;

(* the error exit of the call of s2n_connection_get_ecc_preferences: the     *)
(* heap, the blocks and AWS-LC's region are those of the precondition        *)
let S2N_PGP_ERR_FIN =
  S2N_PGP_TAIL_FIN THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_PGP_KEPT_OF THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]];;

(* The last step: the tail I, whose frame has the owned regions of the      *)
(* allocator (a simulated call cannot take such a frame apart), is used as   *)
(* an ensures theorem at the state s2, and the frame of the goal is rebased  *)
(* from s0 (EVENTUALLY_REBASE, with the frame of the function idempotent).   *)
let S2N_PGP_LAST_STEP execth contract_th ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`) in
  let ilist = map (vsubst[svar,`s:armstate`]) ilist0 in
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = S2N_ERGA_FRAME_IDEMPOT_RULE f in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; svar]
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [S2N_PGP_CONT_FACTS THEN S2N_PGP_MONO; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     MP_TAC(SPECL ilist contract_th) THEN
     ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                     MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                     MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
     REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
     CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
     REWRITE_TAC[ensures] THEN
     DISCH_THEN(MP_TAC o SPEC svar) THEN
     ANTS_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
     X_GEN_TAC `s':armstate` THEN BETA_TAC THEN
     DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
     CONJ_TAC THENL [ASM_REWRITE_TAC[];
                     S2N_PGP_CONT_FACTS THEN S2N_PGP_MONO])
    gl;;

(* the arguments of the tail I: the pure equation of the curve gives the     *)
(* choice of the segment B                                                   *)
let s2n_pgp_i_ilist =
  map (fun v -> if v = `curve0:int64` then s2n_pgp_curve0 else v)
      (S2N_PGT_ILIST S2N_PGG_TAIL_I);;

let S2N_PGP_TAIL_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  S2N_PGT_SPLIT_CONJS THEN S2N_PGP_FLIP_EQS THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PGT_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PGT_EXEC S2N_PGP_SEG_A'
    (S2N_PGT_ILIST S2N_PGP_SEG_A') 1 THENL
   [S2N_PGP_ECCP_NZ_TAC THEN
    S2N_CONTRACT_SIM_TAC S2N_PGT_EXEC S2N_PGP_SEG_B'
      (S2N_PGT_ILIST S2N_PGP_SEG_B') 2 THEN
    S2N_PGP_ECCP_NZ_TAC THEN
    S2N_PGP_LAST_STEP S2N_PGT_EXEC S2N_PGG_TAIL_I s2n_pgp_i_ilist 3;
    S2N_PGP_ERR_FIN];;

let S2N_PGG_TAIL_P3 = prove(S2N_PGG_TAIL_P3_STMT, S2N_PGP_TAIL_TAC);;
