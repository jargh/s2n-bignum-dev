(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_process_client_hello(conn) in the image for the generalized chain of  *)
(* the extensions: the proof of the theorem of                               *)
(* s2n_process_client_hello_gen_spec.ml, from the entry of the function to   *)
(* the tail P3 (the label 0x516a4), which the proof of that tail provides    *)
(* (S2N_PGG_TAIL_P3 of s2n_pg_tails_spec.ml, its statement made from the     *)
(* statement of the function).                                               *)
(*                                                                           *)
(* The code from the entry to the label of the tail P3: the function saves   *)
(* the frame pointer, the return address and the registers x19 and x20 in a  *)
(* frame of 64 bytes and keeps the connection in x19; for a NULL connection, *)
(* for NULL secure parameters (the pointer at conn + 176) or a NULL cipher   *)
(* suite in them it reports an error (the statement of the function gives    *)
(* that none of the three is NULL); it calls                                 *)
(* s2n_connection_get_security_policy, which stores the policy at sp + 48,   *)
(* and s2n_connection_supports_tls13, which is true for a connection that is *)
(* not NULL; then it calls s2n_security_policy_supports_tls13 with the       *)
(* policy, and if the policy does not support TLS 1.3 both bytes of the      *)
(* halfword at conn + 162 become the lower of the server version (the byte   *)
(* at 162) and 33 (TLS 1.2). The state at the label is that of the           *)
(* precondition of the function (the registers x19 and x20, the return       *)
(* address and the frame pointer are saved on the stack, the policy at       *)
(* sp + 48), with the contents of the connection changed by the clamp (the   *)
(* number cci of the statement).                                             *)
(*                                                                           *)
(* The proof: two segments, S_P1AB (the prologue, the tests and the first    *)
(* two calls: the label 0x517d4) and S_P1C (the third call and the clamp),   *)
(* each proved for the few facts that its code reads and writes, and then    *)
(* carrying all the other facts of the precondition (the registers apart,    *)
(* the connection kept, the heap, the tables and structures that the         *)
(* function reads through pointers, the map of domain names) with the frame  *)
(* invariant theorem ENSURES_FRAME_INVARIANT, each fact being kept because   *)
(* its region is apart from the regions of the frame of the segment          *)
(* (S2N_PGP_KEEP_SETUP of s2n_pgp_helpers.ml derives the apartness from the  *)
(* statement). The theorem is the two segments followed by the call of the   *)
(* tail P3 as a callee with the heap (the snapshot of the allocator at the   *)
(* start, S2N_ERGA_SUB_TAC).                                                 *)
(*                                                                           *)
(* The files to load before this one, in this order (the tails are proved    *)
(* backwards through the code and each proof file rebinds the theorem of its *)
(* tails): s2n_pg_tails_c.ml, s2n_pgc_tail_c.ml, s2n_pgc_tail_d.ml,          *)
(* s2n_pgc_tail_e.ml, s2n_pg_tails_b.ml, s2n_pg_tails_a.ml (the tail I) and  *)
(* the proof file of the tail P3; the theorem then has as hypotheses only    *)
(* the statements of the callees of the leaves of the whole proof, and this  *)
(* file adds those of s2n_connection_get_security_policy,                    *)
(* s2n_connection_supports_tls13 and s2n_security_policy_supports_tls13.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgb_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgp_helpers.ml";;

(* ------------------------------------------------------------------------- *)
(* The pieces of the statement of the function that the segments use: the    *)
(* conjuncts of the precondition and of the antecedent (each checked against *)
(* its text, so that a change of the statement shows here), the facts that   *)
(* the code reads, and those that the proof carries across the segments.     *)
(* ------------------------------------------------------------------------- *)

let s2n_pgp1_vars = s2n_pgg_vars;;
let s2n_pgp1_pure = s2n_pgg_pure;;
let s2n_pgp1_pre = s2n_pgg_pre;;

let s2n_pgp1_ens_const =
 `ensures:(armstate->armstate->bool)->(armstate->bool)->(armstate->bool)->
          (armstate->armstate->bool)->bool`;;

let s2n_pgp1_flat s =
  let b = Buffer.create (String.length s) in
  let sp = ref false in
  String.iter (fun c ->
    let c = if c = '\n' then ' ' else c in
    if c = ' ' then (if not !sp then Buffer.add_char b c; sp := true)
    else (Buffer.add_char b c; sp := false)) s;
  Buffer.contents b;;

(* conjunct n of the precondition, whose text is txt *)
let s2n_pgp1_atom n txt =
  let t = el n s2n_pgp1_pre in
  if s2n_pgp1_flat (string_of_term t) = txt then t
  else failwith ("s2n_pgp1: the conjunct " ^ string_of_int n ^
                 " of the precondition is not " ^ txt);;

(* conjunct n of the antecedent, which starts with the text txt *)
let s2n_pgp1_pure_el n txt =
  let t = el n s2n_pgp1_pure in
  let s = s2n_pgp1_flat (string_of_term t) in
  if String.length s >= String.length txt &&
     String.sub s 0 (String.length txt) = txt then t
  else failwith ("s2n_pgp1: the conjunct " ^ string_of_int n ^
                 " of the antecedent does not start with " ^ txt);;

let s2n_pgp1_regs_entry = map (fun n -> el n s2n_pgp1_pre) (0--7);;

let s2n_pgp1_a_conn = s2n_pgp1_atom 8
  "read (memory :> bytes (conn,4280)) s = c0";;
let s2n_pgp1_a_tga = s2n_pgp1_atom 13
  "read (memory :> bytes64 (word (pc + 1047856))) s = tga";;
let s2n_pgp1_a_flag = s2n_pgp1_atom 16
  "read (memory :> bytes8 (word (pc + 1147304))) s = word 0";;
let s2n_pgp1_a_ea = s2n_pgp1_atom 17 "read (memory :> bytes (ea,el)) s = ev";;
let s2n_pgp1_a_ocs = s2n_pgp1_atom 38 "read (memory :> bytes64 sec) s = ocs";;
let s2n_pgp1_a_cpol = s2n_pgp1_atom 41
  "read (memory :> bytes64 (word_add config (word 96))) s = cpolicy";;
let s2n_pgp1_a_pcp = s2n_pgp1_atom 44
  "read (memory :> bytes64 (word_add pol (word 8))) s = cp";;
let s2n_pgp1_a_ncs = s2n_pgp1_atom 45 "read (memory :> bytes16 cp) s = ncs";;
let s2n_pgp1_a_suites = s2n_pgp1_atom 46
  "read (memory :> bytes64 (word_add cp (word 8))) s = suites";;
let s2n_pgp1_a_tab1 = s2n_pgp1_atom 85
  ("forall i. i <= ntab ==> read (memory :> bytes64 (word (pc + 1141744 + " ^
   "24 * i))) s = ver i");;
let s2n_pgp1_a_tab2 = s2n_pgp1_atom 86
  ("forall i. i < ntab ==> read (memory :> bytes64 (word (pc + 1141744 + " ^
   "24 * i + 8))) s = ptab i /\\ read (memory :> bytes8 (word (pc + " ^
   "1141744 + 24 * i + 16))) s = ftab i");;
let s2n_pgp1_a_mrv = s2n_pgp1_atom 87
  ("forall j. j < val ncs ==> read (memory :> bytes64 (word_add suites " ^
   "(word (8 * j)))) s = cs j /\\ read (memory :> bytes8 (word_add (cs j) " ^
   "(word 100))) s = mrv j");;
let s2n_pgp1_a_cfg = s2n_pgp1_atom 88
  "read (memory :> bytes64 (word_add conn (word 8))) s = config";;
let s2n_pgp1_a_ovr = s2n_pgp1_atom 89
  "read (memory :> bytes64 (word_add conn (word 16))) s = override";;
let s2n_pgp1_a_sec = s2n_pgp1_atom 90
  "read (memory :> bytes64 (word_add conn (word 176))) s = sec";;
let s2n_pgp1_a_c162 = s2n_pgp1_atom 91
  "read (memory :> bytes8 (word_add conn (word 162))) s = sv0";;

let s2n_pgp1_cci_def = s2n_pgp1_pure_el 1
  "cci = (if s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab ftab cp ncs mrv";;

(* the pure facts that the segments need (the equation of the policy, the    *)
(* alignments and bounds, the apartness of the frame and the window below    *)
(* it from the image, the data, the thread-local block, the regions of the   *)
(* callbacks and of the configuration and the connection, the pointers that  *)
(* the code tests, the table of the named policies)                          *)
let s2n_pgp1_pure_ab = map (fun (n,txt) -> s2n_pgp1_pure_el n txt)
 [0,"pol = (if override = word 0 then cpolicy else override)";
  4,"aligned 4096 (word pc)"; 5,"pc + 846976 <= 2 EXP 64";
  6,"aligned 16 stackpointer"; 8,"tls_get_addr_contract tga ea el ev";
  11,"65760 <= val stackpointer"; 12,"val stackpointer + 64 <= 2 EXP 64";
  16,"~(conn = word 0)"; 17,"val conn + 4280 <= 2 EXP 64";
  19,"ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))";
  20,"ALL (nonoverlapping (tlsb,36))"; 22,"ALL (nonoverlapping (conn,4280))";
  26,"ALL (nonoverlapping (stackpointer,64))";
  31,"contained (config,552) (xa,xl)"; 40,"~(sec = word 0)";
  43,"~(config = word 0)"; 51,"~(override = word 0 /\\ cpolicy = word 0)";
  53,"~(ocs = word 0)"];;

let s2n_pgp1_pure_c = map (fun (n,txt) -> s2n_pgp1_pure_el n txt)
 [1,"cci = (if s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab ftab cp ncs mrv";
  4,"aligned 4096 (word pc)"; 5,"pc + 846976 <= 2 EXP 64";
  6,"aligned 16 stackpointer"; 11,"65760 <= val stackpointer";
  12,"val stackpointer + 64 <= 2 EXP 64"; 16,"~(conn = word 0)";
  17,"val conn + 4280 <= 2 EXP 64"; 22,"ALL (nonoverlapping (conn,4280))";
  26,"ALL (nonoverlapping (stackpointer,64))"; 54,"ver ntab = word 0";
  55,"forall i. i < ntab ==> ~(ver i = word 0)"; 56,"ntab <= 216";
  57,"~(pol = word 0)"];;

(* the kept atoms: all the atoms of the precondition of the statement but    *)
(* the registers and the contents of the connection (the atom of the byte at *)
(* 162 is written by the clamp of the version); the saved registers and the  *)
(* policy that the segments store on the stack are the five atoms of the     *)
(* precondition of the tail P3                                               *)
let s2n_pgp1_K = filter (fun t ->
  not (s2n_pgg_is_entry_reg t) &&
  not (can (find_term (fun u -> u = `aligned_bytes_loaded`)) t) &&
  not (t = s2n_pgp1_a_conn)) s2n_pgp1_pre;;

let s2n_pgp1_K' = filter (fun t -> t <> s2n_pgp1_a_c162) s2n_pgp1_K;;

let s2n_pgp1_stack = s2n_pgg_stack;;
let s2n_pgp1_a_pol = el 4 s2n_pgp1_stack;;

(* the block of the secure parameters is apart from the frame: the proof of  *)
(* the entry derives it from the model of the allocator                      *)
let s2n_pgp1_d_sec = `nonoverlapping (sec:int64,8) (stackpointer:int64,64)`;;

(* ------------------------------------------------------------------------- *)
(* The statements of the segments. The precondition of S_P1AB is that of the *)
(* function (the registers of the entry and the facts that the code reads);  *)
(* its postcondition is the state at 0x517d4 (the connection, the saved      *)
(* registers and the policy on the stack). That of S_P1C is the state at     *)
(* 0x517d4 with the facts about the policy and the table of the policies,    *)
(* and its postcondition is the state at the label of the tail P3, with the  *)
(* contents cci of the connection. The versions with the kept atoms          *)
(* (S2N_PGP1_SEG_AB'_STMT, S2N_PGP1_SEG_C'_STMT) have all the atoms of the   *)
(* precondition of the function in the precondition and the postcondition.   *)
(* ------------------------------------------------------------------------- *)

let s2n_pgp1_psi_ab = s2n_pgp1_regs_entry @ [s2n_pgp1_a_conn; s2n_pgp1_a_tga;
  s2n_pgp1_a_flag; s2n_pgp1_a_ea; s2n_pgp1_a_ocs; s2n_pgp1_a_cpol;
  s2n_pgp1_a_cfg; s2n_pgp1_a_ovr; s2n_pgp1_a_sec];;

let s2n_pgp1_qsi_ab = tl(s2n_pgg_regs `333780`) @ [s2n_pgp1_a_conn] @
  s2n_pgp1_stack;;

let s2n_pgp1_psi_c = s2n_pgg_regs `333780` @ [s2n_pgp1_a_conn;
  s2n_pgp1_a_pol; s2n_pgp1_a_tab1; s2n_pgp1_a_tab2; s2n_pgp1_a_pcp;
  s2n_pgp1_a_ncs; s2n_pgp1_a_suites; s2n_pgp1_a_mrv; s2n_pgp1_a_c162];;

let s2n_pgp1_qsi_c = tl(s2n_pgg_regs `333476`) @
  [mk_eq(lhand s2n_pgp1_a_conn, `cci:num`)];;

let s2n_pgp1_c_ab =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64);
             memory :> bytes(stackpointer,64);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_pgp1_c_c =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X30] ,,
  MAYCHANGE [memory :> bytes(word_add conn (word 162),2)]`;;

let s2n_pgp1_mk_stmt pure pre post frame =
  list_mk_forall(s2n_pgp1_vars, mk_imp(list_mk_conj pure,
    list_mk_comb(s2n_pgp1_ens_const, [`arm:armstate->armstate->bool`;
      mk_abs(`s:armstate`,list_mk_conj pre);
      mk_abs(`s:armstate`,list_mk_conj post); frame])));;

let S2N_PGP1_SEG_AB_STMT = s2n_pgp1_mk_stmt
  (s2n_pgp1_pure_ab @ [s2n_pgp1_d_sec])
  s2n_pgp1_psi_ab s2n_pgp1_qsi_ab s2n_pgp1_c_ab;;

let S2N_PGP1_SEG_C_STMT = s2n_pgp1_mk_stmt s2n_pgp1_pure_c
  s2n_pgp1_psi_c s2n_pgp1_qsi_c s2n_pgp1_c_c;;

let s2n_pgp1_J_ab = s2n_pgp1_K;;
let s2n_pgp1_J_c = s2n_pgp1_K' @ s2n_pgp1_stack;;

let s2n_pgp1_inv_conj psi j = [mk_conj(list_mk_conj psi, list_mk_conj j)];;

let S2N_PGP1_SEG_AB'_STMT = s2n_pgp1_mk_stmt
  (s2n_pgp1_pure @ [s2n_pgp1_d_sec])
  (s2n_pgp1_inv_conj s2n_pgp1_psi_ab s2n_pgp1_J_ab)
  (s2n_pgp1_inv_conj s2n_pgp1_qsi_ab s2n_pgp1_J_ab)
  s2n_pgp1_c_ab;;

let S2N_PGP1_SEG_C'_STMT = s2n_pgp1_mk_stmt s2n_pgp1_pure
  (s2n_pgp1_inv_conj s2n_pgp1_psi_c s2n_pgp1_J_c)
  (s2n_pgp1_inv_conj s2n_pgp1_qsi_c s2n_pgp1_J_c)
  s2n_pgp1_c_c;;

let () = assert (forall (fun t -> frees t = [])
  [S2N_PGP1_SEG_AB_STMT; S2N_PGP1_SEG_C_STMT; S2N_PGP1_SEG_AB'_STMT;
   S2N_PGP1_SEG_C'_STMT]);;

(* ------------------------------------------------------------------------- *)
(* A region that is apart from the first page does not start at 0.           *)
(* ------------------------------------------------------------------------- *)

let S2N_PGP1_NZ = prove
 (`!(a:int64) m (k:num). nonoverlapping (a,m) (word 0,k) /\ 0 < m /\ 0 < k
     ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl
    th) && (let (h,_) = strip_comb(concl th) in is_const h && fst(dest_const h)
    = "nonoverlapping"))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[nonoverlapping_modulo; VAL_WORD_0; DE_MORGAN_THM; NOT_EXISTS_THM]
    THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `0`]) THEN
  REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES; CONG_REFL] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* S_P1AB: the prologue, the tests of the pointers, the call of              *)
(* s2n_connection_get_security_policy and that of                            *)
(* s2n_connection_supports_tls13.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PGP1_START = S2N_PGB_UNGUARD THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_PGB_VALS THEN S2N_PGB_UNGUARD;;

let S2N_PGP1_GSP_ILIST =
 [`conn:int64`; `word_add stackpointer (word 48):int64`; `config:int64`;
  `override:int64`; `cpolicy:int64`; `pc:num`; `read X30 s:int64`;
  `read SP s:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
  `ev:num`];;

let S2N_PGP1_SUP_ILIST =
 [`conn:int64`; `pc:num`; `read X30 s:int64`; `read SP s:int64`; `tga:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_PGP1_FIN = S2N_FINAL_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PGP1_AB_PRE =
  SUBGOAL_THEN `~(word_add (stackpointer:int64) (word 48) = word 0)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGP1_NZ THEN MAP_EVERY EXISTS_TAC [`8`; `4096`] THEN
    REPEAT CONJ_TAC THENL [NONOVERLAPPING_TAC; ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  S2N_PGB_CONTAINED_DRIVERS;;

let S2N_PGP1_SEG_AB = prove(S2N_PGP1_SEG_AB_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  S2N_PGP1_AB_PRE THEN S2N_PGP1_START THEN
  ARM_STEPS_TAC S2N_PGB_EXEC (1--12) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGB_EXEC,
    S2N_CONNECTION_GET_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     S2N_PGP1_GSP_ILIST 13 THEN
  ARM_STEPS_TAC S2N_PGB_EXEC (14--16) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGB_EXEC,
    S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     S2N_PGP1_SUP_ILIST 17 THEN
  ARM_STEPS_TAC S2N_PGB_EXEC [18] THEN S2N_PGP1_FIN);;

(* ------------------------------------------------------------------------- *)
(* S_P1C: the call of s2n_security_policy_supports_tls13 and, if the policy  *)
(* does not support TLS 1.3, the clamp of the server version at 162: both    *)
(* bytes of the halfword at 162 become the lower of the version and 33.      *)
(* ------------------------------------------------------------------------- *)

let S2N_PGP1_PSUP_ILIST =
 [`pol:int64`; `ntab:num`; `ver:num->int64`; `ptab:num->int64`;
  `ftab:num->byte`; `cp:int64`; `ncs:int16`; `suites:int64`;
  `cs:num->int64`; `mrv:num->byte`; `pc:num`; `read X30 s:int64`];;

let s2n_pgp1_sps_pol = `s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab ftab
  cp ncs mrv`;;

let S2N_PGP1_GAPS =
  S2N_PGB_REGION_FACT `s0:armstate` `conn:int64` 4280 `c0:num` 0 162 THEN
  S2N_PGB_REGION_FACT `s0:armstate` `conn:int64` 4280 `c0:num` 164 4116;;

let S2N_PGP1_CLAMP_TAC =
  REWRITE_TAC S2N_PGB_VB_GSYM THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sv0:byte`,`bq0:byte`) THEN GEN_TAC THEN
  SUBGOAL_THEN `val (bq0:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `bq0:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
     CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let n = `n:num` and b = `bq0:byte` in
    let gn = vsubst [mk_comb(`word:num->byte`,n),b] w in
    let stmt = mk_forall(n, mk_imp(`n < 256`, gn)) in
    SUBGOAL_THEN stmt ASSUME_TAC THENL
     [CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
      CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
        INT_RED_CONV)) THEN
      REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `val (bq0:byte)` o check (fun th -> concl th
        = stmt)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[WORD_VAL]]);;

let S2N_PGP1_SPLICE_FULL =
  MATCH_MP_TAC S2N_PGB_SPLICE_STATE THEN S2N_PGB_OK_NORM THEN REPEAT CONJ_TAC
    THEN
  FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
         S2N_PGP1_CLAMP_TAC THEN NO_TAC];;

let S2N_PGP1_SEG_C = prove(S2N_PGP1_SEG_C_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  S2N_PGP1_START THEN S2N_PGP1_GAPS THEN
  ARM_STEPS_TAC S2N_PGB_EXEC (1--2) THEN
  (ASM_CASES_TAC s2n_pgp1_sps_pol THENL
    [S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGB_EXEC,
       S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
        S2N_PGP1_PSUP_ILIST 3 THEN
     ARM_STEPS_TAC S2N_PGB_EXEC (4--5) THEN S2N_PGP1_FIN;
     S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGB_EXEC,
       S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
        S2N_PGP1_PSUP_ILIST 3 THEN
     ARM_STEPS_TAC S2N_PGB_EXEC (4--13) THEN S2N_PGP1_FIN THEN
       S2N_PGP1_SPLICE_FULL]));;

(* ------------------------------------------------------------------------- *)
(* The facts that the proof of the theorem derives in the state of the       *)
(* entry: a block of the heap of the allocator is apart from a region that   *)
(* is apart from the regions of the allocator; the ghosts that the           *)
(* statement defines by an equation are kept as variables (the equations     *)
(* are turned around); the lists of pairs of the statement are expanded;     *)
(* and the block of the secure parameters is apart from the frame and the    *)
(* code.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PGP1_LIVE_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s p n X.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\ ALL (nonoverlapping X) regions
     ==> nonoverlapping (p,n) X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun am -> ASSUME_TAC(CONJUNCT1 am))
                              STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(p:int64,n:num)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th' = CONV_RULE(DEPTH_CONV GEN_BETA_CONV) th in
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th'))) THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

(* the ghosts that the statement defines by an equation are kept as          *)
(* variables, and the equations are turned around, so that the callees'      *)
(* statements, which have the variables, match the facts of the state        *)
let S2N_PGP1_TURN_EQS =
  MAP_EVERY (fun nm ->
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && is_var(lhs c) && fst(dest_var(lhs c)) = nm
      then ASSUME_TAC(SYM th) else NO_TAC)) ["pol"; "cci"; "ccx"; "pt"];;

(* the lists ALLPAIRS nonoverlapping xs ys of the statement, as the facts    *)
(* ALL (nonoverlapping x) ys for each x of xs                                *)
let S2N_PGP1_EXPAND_ALLPAIRS =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      if can (find_term (fun u -> is_const u &&
                                  fst(dest_const u) = "ALLPAIRS")) (concl th)
      then REWRITE_RULE[ALLPAIRS; ALL_APPEND; ALL] th
      else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

let S2N_PGP1_SEC_FACT =
  SUBGOAL_THEN `nonoverlapping (sec:int64,952) (stackpointer:int64,64)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGP1_LIVE_APART THEN
    MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`] THEN
    ASM_REWRITE_TAC[ALLPAIRS; ALL];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (sec:int64,8) (stackpointer:int64,64)`
    ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (sec:int64,952) (word pc:int64,846976)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGP1_LIVE_APART THEN
    MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`] THEN
    ASM_REWRITE_TAC[ALLPAIRS; ALL];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (sec:int64,8) (word pc:int64,846976)`
    ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The end of the proof: the postcondition at the final state is that of the *)
(* tail P3 (no snapshot of the allocator at that state is needed), and the   *)
(* frame of the statement is that of the tail with the owned regions.        *)
(* ------------------------------------------------------------------------- *)

let S2N_PGP1_FINAL_TAC sv =
  S2N_ERGA_IDEMPOT_TAC THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_ERGA_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The segments with their kept atoms: the frame invariant theorem keeps the *)
(* atoms of the precondition that the frame does not touch (S2N_PGP_KEEP_TAC *)
(* of s2n_pgp_helpers.ml derives the apartness of each from the statement).  *)
(* ------------------------------------------------------------------------- *)

let s2n_pgp1_abs tl = mk_abs(`s:armstate`, list_mk_conj tl);;

let S2N_PGP1_AB_KEEPS = s2n_pgc_mk_keep_lemmas s2n_pgp1_c_ab;;
let S2N_PGP1_C_KEEPS = s2n_pgc_mk_keep_lemmas s2n_pgp1_c_c;;

let s2n_pgp1_rs_ab =
 [`(word_sub (stackpointer:int64) (word 64),64)`,
  `(word_sub (stackpointer:int64) (word 65760),65760)`,
  s2n_pgp_cont_win 64;
  `(stackpointer:int64,64)`, `(stackpointer:int64,64)`,
  MATCH_ACCEPT_TAC S2N_PGP_CONTAINED_REFL;
  `(tlsb:int64,36)`, `(tlsb:int64,36)`,
  MATCH_ACCEPT_TAC S2N_PGP_CONTAINED_REFL];;

let s2n_pgp1_rs_c =
 [`(word_add (conn:int64) (word 162),2)`, `(conn:int64,4280)`,
  MATCH_MP_TAC S2N_PGB_CONTAINED_OFFSET THEN CONV_TAC NUM_REDUCE_CONV];;

let s2n_pgp1_inv_th psi qsi c j =
  BETA_RULE(ISPECL [`arm:armstate->armstate->bool`; s2n_pgp1_abs psi;
                    s2n_pgp1_abs qsi; c; s2n_pgp1_abs j]
                   ENSURES_FRAME_INVARIANT);;

let S2N_PGP1_AB_EXTRA = ALL_TAC;;
let S2N_PGP1_C_EXTRA = ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The tactics that keep the atoms of the precondition across a segment: the *)
(* copies of S2N_PGP_ATOM_ONE and the tactics that it uses, with two         *)
(* changes: the instances of the quantified facts at the fresh numbers are   *)
(* not case-split (a disjunction in such an instance stays an assumption: a  *)
(* split multiplies the work of each atom by 16), and the thinning of the    *)
(* context of an atom keeps the quantified facts about the state. The atom   *)
(* of the map of domain names is kept with the apartness of its pieces from  *)
(* each region of the frame (the facts ALL (\r. nonoverlapping r x) of      *)
(* S2N_PGP_RS_FACTS).                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_PGP1_INST_FRESH vars0 =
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
        then MAP_EVERY ASSUME_TAC (CONJUNCTS
               (MP th' (end_itlist CONJ (map (fun x -> snd(find (fun (_,t) ->
                 concl t = x) asl)) (conjuncts (lhand c))))))
        else if is_imp c then ALL_TAC
        else MAP_EVERY ASSUME_TAC (CONJUNCTS th')) fresh) qs);;

let S2N_PGP1_THIN : tactic = fun (asl,w) ->
  let s = `s:armstate` and s' = `s':armstate` in
  let fw = frees w in
  let gv = filter (fun v -> not(mem (fst(dest_var v)) s2n_pgp_globals) &&
                            v <> s && v <> s') fw in
  let keep (_,th) =
    let c = concl th in
    let fvs = frees c in
    not(mem s fvs) && not(mem s' fvs) ||
    s2n_pgp_is_frame_fact s s' th ||
    (mem s fvs &&
     (is_forall c || exists (fun v -> mem v gv) fvs ||
      vsubst [s,s'] w = c)) in
  (null_meta, [(filter keep asl,w)], fun _ [th] -> th);;

let S2N_PGP1_ATOM_TAC keeps vars0 frame =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_PGT_UNGUARD THEN S2N_PGP1_INST_FRESH vars0 THEN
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
      | _ -> failwith "S2N_PGP1_ATOM_TAC: kind" in
    let lem = assoc kind keeps in
    let th0 = match nopt with None -> SPEC e lem | Some n -> SPEC e (SPEC n
      lem) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(f,_),t) -> f = frame && t = s' | _ -> false) (map snd asl) in
    let s = rand(rator(concl fh)) in
    MP_TAC th0 THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MP (SPECL [s;s'] th) fh)) THEN
    S2N_PGT_UNGUARD THEN S2N_PGP1_INST_FRESH vars0 THEN S2N_PGT_UNGUARD THEN
    ASM_REWRITE_TAC[]))];;

let s2n_pgp1_pieces =
 `s2n_map_pieces_gcc13_O2 (map:int64) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mdata:byte list->int64)
    (mval:byte list->byte list)`;;

let S2N_PGP1_MAP_TAC (regs:term list) : tactic =
  MAP_EVERY (fun x ->
    SUBGOAL_THEN (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->
        bool`, mk_comb(`nonoverlapping:int64#num->int64#num->bool`,x)),
        s2n_pgp1_pieces)) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_MIF_SWAP1 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) regs
  THEN S2N_MIF_UPDATE_TAC `s':armstate` THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_PGP1_ATOM_ONE keeps vars0 frame (l:term) (regs:term list) : tactic =
  fun (asl,w as g) ->
    if s2n_pgp_is_heap_goal w then S2N_PGP_HEAP_TAC l g
    else if s2n_pgp_is_map_goal w then S2N_PGP1_MAP_TAC regs g
    else if s2n_pgp_mentions_wire w then
      (S2N_PGP_WIRE_SPLIT THEN S2N_PGP1_THIN THEN
       S2N_PGP1_ATOM_TAC keeps vars0 frame) g
    else (S2N_PGP1_THIN THEN S2N_PGP1_ATOM_TAC keeps vars0 frame) g;;

let S2N_PGP1_KEEP_TAC keeps vars frame (rs:(term*term*tactic) list) extra =
  S2N_PGP_KEEP_SETUP rs extra THEN
  REPEAT STRIP_TAC THEN
  S2N_PGP1_ATOM_ONE keeps vars frame (s2n_pgp_regions_term rs)
    (map (fun (x,_,_) -> x) rs);;

let S2N_PGP1_SEG_AB' = prove(S2N_PGP1_SEG_AB'_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (s2n_pgp1_inv_th s2n_pgp1_psi_ab s2n_pgp1_qsi_ab
    s2n_pgp1_c_ab s2n_pgp1_J_ab) THEN
  CONJ_TAC THENL
   [S2N_PGP1_KEEP_TAC S2N_PGP1_AB_KEEPS s2n_pgp1_vars s2n_pgp1_c_ab
      s2n_pgp1_rs_ab S2N_PGP1_AB_EXTRA;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_pgp1_vars S2N_PGP1_SEG_AB) THEN
      ASM_REWRITE_TAC[])]);;

let S2N_PGP1_SEG_C' = prove(S2N_PGP1_SEG_C'_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (s2n_pgp1_inv_th s2n_pgp1_psi_c s2n_pgp1_qsi_c
    s2n_pgp1_c_c s2n_pgp1_J_c) THEN
  CONJ_TAC THENL
   [S2N_PGP1_KEEP_TAC S2N_PGP1_C_KEEPS s2n_pgp1_vars s2n_pgp1_c_c
      s2n_pgp1_rs_c S2N_PGP1_C_EXTRA;
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(SPECL s2n_pgp1_vars S2N_PGP1_SEG_C) THEN
      ASM_REWRITE_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  S2N_PGB_STRIP_PURE THEN S2N_PGP1_TURN_EQS THEN
  S2N_PGB_EXPAND_COPIES THEN S2N_PGB_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PGB_UNGUARD THEN
  S2N_PGP1_EXPAND_ALLPAIRS THEN S2N_PGP1_SEC_FACT THEN S2N_ERGA_SNAP0_TAC THEN
  S2N_CONTRACT_SIM_TAC S2N_PGB_EXEC S2N_PGP1_SEG_AB'
    (S2N_PGB_ILIST S2N_PGP1_SEG_AB') 1 THEN
  S2N_CONTRACT_SIM_TAC S2N_PGB_EXEC S2N_PGP1_SEG_C'
    (S2N_PGB_ILIST S2N_PGP1_SEG_C') 2 THEN
  S2N_ERGA_SUB_TAC (S2N_PGB_EXEC, S2N_PGG_TAIL_P3)
    (S2N_PGB_ILIST S2N_PGG_TAIL_P3) 3 THEN
  W(fun (asl,w) -> S2N_PGP1_FINAL_TAC (rand w)) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `h1:H` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m1:num` THEN ASM_REWRITE_TAC[]]);;
