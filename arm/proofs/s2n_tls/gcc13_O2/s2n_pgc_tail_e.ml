(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the tail E of s2n_pg_tails_spec.ml, the tail of the code of      *)
(* s2n_process_client_hello from 0x51738: the copy of the two bytes of the   *)
(* cipher suite that the connection has (the connection has a pointer to the *)
(* secure parameters at offset 176, which has a pointer to the suite, whose  *)
(* IANA value is at offset 24 of the suite) to a buffer of two bytes of the  *)
(* frame, at the stack pointer plus 40. The code clears the buffer, calls    *)
(* s2n_ensure_memmove_trace with the destination, the source and the length  *)
(* 2 (the callee goes through the memmove of the library), and continues at  *)
(* 0x5175c; the callee returns its destination, which is not NULL, so the    *)
(* branch to the error exit at 0x51a20 is not taken. The code from 0x5175c   *)
(* is the tail D (its theorem, assumed in the spec file, is the callee of    *)
(* this proof, at the empty region of AWS-LC, where xl and xv are 0). The    *)
(* proof goes through a segment (the code from 0x51738 to 0x5175c, for the   *)
(* contract of the callee), the same segment with all the other memory facts *)
(* of the tail kept (a frame invariant), and the tail D.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgc_common.ml";;

(* the tail E: from 0x51738, the copy of the 2 bytes of the old suite        *)
let s2n_pgc_te_stmt = S2N_PGG_TAIL_E_STMT;;

let s2n_pgc_te_dedup l =
  let rec go seen = function
      [] -> []
    | x::t -> if mem x seen then go seen t else x :: go (x::seen) t in
  go [] l;;

let s2n_pgc_te_s = `s:armstate`;;

let s2n_pgc_te_ens_const = `ensures:(armstate->armstate->bool)->(armstate->
  bool)->(armstate->bool)->(armstate->armstate->bool)->bool`;;

(* the variables and pure facts of the tail E, the atoms of the precondition *)
(* of the tail D                                                             *)
let (s2n_pgc_te_vars,s2n_pgc_te_pure,s2n_pgc_te_ens) = s2n_pgc_stmt3_parts
  s2n_pgc_te_stmt;;

let (s2n_pgc_teD_vars,s2n_pgc_teD_pure,s2n_pgc_teD_ens) = s2n_pgc_stmt3_parts
  S2N_PGG_TAIL_D_STMT;;

let (s2n_pgc_teD_p,s2n_pgc_teD_q,s2n_pgc_teD_c) = s2n_pgc_ens_parts
  s2n_pgc_teD_ens;;

let s2n_pgc_tdD_pre_atoms = s2n_pgc_te_dedup
  (conjuncts (snd(dest_abs s2n_pgc_teD_p)));;

let s2n_pgc_te_is_reg t = (match t with
    Comb(Comb(Const("aligned_bytes_loaded",_),_),_) -> true |
      Comb(Comb(Comb(Const("aligned_bytes_loaded",_),_),_),_) -> true
  | _ -> false) ||
  (is_eq t && (match lhs t with
      Comb(Comb(Const("read",_),Const(("PC"|"SP"|"X19"|"X20"),_)),_) -> true
    | _ -> false));;

let s2n_pgc_te_la_atom = `read (memory :> bytelist (word_add stackpointer
  (word 40),2)) s = (la:byte list)`;;

(* the atom of the region (xa,xl) of the tail D is not in the tail E (the    *)
(* tail D is applied at the empty region, xl = 0 and xv = 0)                 *)
let s2n_pgc_te_xa_atom = `read (memory :> bytes (xa:int64,xl:num)) (s:armstate)
  = (xv:num)`;;

let s2n_pgc_te_J = filter (fun t -> not(s2n_pgc_te_is_reg t) && t <>
  s2n_pgc_te_la_atom && t <> s2n_pgc_te_xa_atom) s2n_pgc_tdD_pre_atoms;;


(* the atoms of the segment                                                  *)
let s2n_pgc_te_psd_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x51738) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
  read (memory :> bytes64 sec) s = (ocs:int64) /\
  read (memory :> bytelist (word_add ocs (word 24),2)) s = (la:byte list) /\
  read (memory :> bytes64 (word(pc + got_tls_get_addr))) s = tga /\
  read (memory :> bytes64 (word(pc + got_memmove))) s = mmf /\
  read (memory :> bytes8 (word(pc + data_s_s2n_stack_traces_enabled))) s = word
    0 /\
  read (memory :> bytes(ea,el)) s = ev`;;

let s2n_pgc_te_pse = mk_abs(s2n_pgc_te_s, s2n_pgc_te_psd_text);;

let s2n_pgc_te_qse =
 `\s. read PC s = word(pc + 0x5175c) /\ read SP s = stackpointer /\
      read X19 s = conn /\ read X20 s = word_add stackpointer (word 40) /\
      read (memory :> bytelist (word_add stackpointer (word 40),2)) s =
        (la:byte list)`;;

let s2n_pgc_te_c_se =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16);
             memory :> bytes(word_add stackpointer (word 40),2);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;



(* the atom of the region (xa,xl) of the tail D is not in the tail E (the    *)
(* tail D is applied at the empty region, xl = 0 and xv = 0)                 *)
let s2n_pgc_te_xa_atom = `read (memory :> bytes (xa:int64,xl:num)) (s:armstate)
  = (xv:num)`;;

let s2n_pgc_te_J = filter (fun t -> not(s2n_pgc_te_is_reg t) && t <>
  s2n_pgc_te_la_atom && t <> s2n_pgc_te_xa_atom) s2n_pgc_tdD_pre_atoms;;

let s2n_pgc_te_J_body = list_mk_conj s2n_pgc_te_J;;

let s2n_pgc_te_J_abs = mk_abs(s2n_pgc_te_s, s2n_pgc_te_J_body);;

(* the statement of the segment S_E, and of S_E' (with the facts J kept)     *)
let S2N_PGC_SEG_E_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_pgc_te_ens_const,
      [`arm:armstate->armstate->bool`; s2n_pgc_te_pse; s2n_pgc_te_qse;
       s2n_pgc_te_c_se]) in
    list_mk_forall(s2n_pgc_te_vars, mk_imp(s2n_pgc_te_pure, ens)) in
  fun () -> t;;

let s2n_pgc_te_pre' = mk_abs(s2n_pgc_te_s, mk_conj(snd(dest_abs
  s2n_pgc_te_pse), s2n_pgc_te_J_body));;

let s2n_pgc_te_qse' = mk_abs(s2n_pgc_te_s, mk_conj(snd(dest_abs
  s2n_pgc_te_qse), s2n_pgc_te_J_body));;

let S2N_PGC_SEG_E'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_pgc_te_ens_const,
      [`arm:armstate->armstate->bool`; s2n_pgc_te_pre'; s2n_pgc_te_qse';
       s2n_pgc_te_c_se]) in
    list_mk_forall(s2n_pgc_te_vars, mk_imp(s2n_pgc_te_pure, ens)) in
  fun () -> t;;

(* the callee of the segment S_E                                             *)
let S2N_PGC_TE_EX = S2N_PGT_EXEC;;

let S2N_PGC_TE_CALLEE_THM =
  let th = SPECL [`word_add stackpointer (word 40):int64`; `word_add
    (ocs:int64) (word 24)`;
                  `word 2:int64`; `num_of_bytelist (la:byte list)`;
                  `pc:num`; `returnaddress:int64`; `spc:int64`; `tga:int64`;
                  `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
             S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`pc:num`; `returnaddress:int64`; `spc:int64`; `tga:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th);;

(* the tail D at the empty region of AWS-LC: xl = 0 and xv = 0 (the        *)
(* contents of an empty region are 0, the empty regions are apart from      *)
(* everything)                                                               *)
let S2N_PGC_NOV_E0 = prove
 (`(!(b1:int64) (l1:num) (b2:int64). nonoverlapping (b1,l1) (b2,0)) /\
   (!(b1:int64) (b2:int64) (l2:num). nonoverlapping (b1,0) (b2,l2))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
  REWRITE_TAC[]);;

let S2N_PGC_TE_D0 =
  let vars = fst(strip_forall(concl S2N_PGG_TAIL_D)) in
  let xl = `xl:num` and xv = `xv:num` in
  let args = map (fun v -> if v = xl || v = xv then `0` else v) vars in
  let th = SPECL args S2N_PGG_TAIL_D in
  let th' = REWRITE_RULE[ALL; S2N_PGC_NOV_E0; S2N_PGC_BYTES0] th in
  GENL (filter (fun v -> v <> xl && v <> xv) vars) th';;

let S2N_PGC_SEG_E = prove(S2N_PGC_SEG_E_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGT_UNGUARD THEN
  SUBGOAL_THEN `read (memory :> bytes (word_add (ocs:int64) (word 24),2)) s0 =
    num_of_bytelist (la:byte list)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `read (memory :>
     bytelist (word_add (ocs:int64) (word 24),2)) s0 = (la:byte list)`)) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARM_STEPS_TAC S2N_PGC_TE_EX (1--8) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGC_TE_EX, S2N_PGC_TE_CALLEE_THM)
   [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
     `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 9 THEN
  S2N_PGT_VALS THEN ARM_STEPS_TAC S2N_PGC_TE_EX [10] THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    ASM_REWRITE_TAC[]);;

(* S_E' and the tail E                                                       *)
let S2N_PGC_SEG_E_KEEPS = s2n_pgc_mk_keep_lemmas s2n_pgc_te_c_se;;

let S2N_PGC_TE_WIRE_SPLIT =
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [SUBST_ALL_TAC(ASSUME `wire:int64 = word 0`) THEN
    SUBGOAL_THEN `word_subword (csz:int32) (1,16):int16 = word 0` ASSUME_TAC
      THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(word_subword
       (csz:int32) (1,16):int16 = word 0) ==> ~(word 0:int64 = word 0)`)) THEN
      REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; LT]) THEN S2N_PGT_UNGUARD;
    S2N_PGT_UNGUARD];;

let S2N_PGC_SEGE_KEPT_TAC =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  S2N_PGT_SUBWIN_TAC 16 THEN S2N_PGT_UNGUARD THEN S2N_PGC_EXPAND_WIN 16 THEN
  S2N_PGC_DROP_WIN 65760 THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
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
  S2N_PGT_SPLIT_CONJS THEN
  REWRITE_TAC[S2N_PGC_VAL_ZX16_32] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_PGC_VAL_ZX16_32]) THEN
  ASSUME_TAC(ISPEC `word_subword (csz:int32) (1,16):int16`
    S2N_PGC_VAL_BOUND16) THEN
  ASSUME_TAC(ISPEC `ncs:int16` S2N_PGC_VAL_BOUND16) THEN
  S2N_PGC_TE_WIRE_SPLIT THEN
  ASSUME_TAC S2N_PGC_TABLE_BOUNDS THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC THEN
  S2N_PGC_ATOM_TAC S2N_PGC_SEG_E_KEEPS s2n_pgc_te_vars s2n_pgc_te_c_se;;

let S2N_PGC_SEG_E' = prove(S2N_PGC_SEG_E'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_pgc_te_pse; mk_abs(s2n_pgc_te_s,snd(dest_abs s2n_pgc_te_qse));
    s2n_pgc_te_c_se; s2n_pgc_te_J_abs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PGC_SEGE_KEPT_TAC;
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (SPECL s2n_pgc_te_vars S2N_PGC_SEG_E)
      th))]);;

let S2N_PGG_TAIL_E = prove(S2N_PGG_TAIL_E_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PGT_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PGC_TE_EX S2N_PGC_SEG_E' (S2N_PGT_ILIST
    S2N_PGC_SEG_E') 1 THEN
  S2N_PGT_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PGC_TE_EX S2N_PGC_TE_D0 (S2N_PGT_ILIST
    S2N_PGC_TE_D0) 2 THEN
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC[]);;
