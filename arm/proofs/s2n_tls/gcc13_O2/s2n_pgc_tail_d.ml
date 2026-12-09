(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the tail D of s2n_pg_tails_spec.ml, the tail of the code of      *)
(* s2n_process_client_hello from 0x5175c: the choice of the cipher suite.    *)
(* The code loads the flags byte, the pointer and the length of the list of  *)
(* cipher suites that the ClientHello carried, tests the bit of the flags    *)
(* that marks a SSLv2 ClientHello (the tail D is for the other case), calls  *)
(* s2n_set_cipher_as_tls_server with the number of suites (the length of     *)
(* the list in bytes divided by two, as a 16-bit number), and returns -1     *)
(* when the call fails; otherwise it continues at 0x5177c, which is the      *)
(* tail C (its theorem, assumed in the spec file, is the callee of this      *)
(* proof). The proof goes through a segment (the code from 0x5175c to the    *)
(* call and the test of its result, for the callee's contract; its           *)
(* statement is made from the callee's precondition), the same segment with  *)
(* all the other memory facts of the tail kept (a frame invariant), and the  *)
(* tail C, whose precondition is shown from the post of the segment (the     *)
(* suite that the callee chose is one that its candidate function proposed). *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgc_common.ml";;

let s2n_pgc_td_s = `s:armstate`;;

(* flatten a conjunction of pre facts: remove guards that are known, split   *)
(* conjunctions                                                              *)
let rec s2n_pgc_flatten_pre known c =
  if is_conj c then
    let a,b = dest_conj c in s2n_pgc_flatten_pre known a @
      s2n_pgc_flatten_pre known b
  else if is_imp c then
    let p,q = dest_imp c in
    if forall (fun x -> mem x known) (conjuncts p) then s2n_pgc_flatten_pre
      known q
    else [c]
  else [c];;

(* generator of the statement of the segment S_D and the tail D              *)
let s2n_pgc_td_dedup l =
  let rec go seen = function
      [] -> []
    | x::t -> if mem x seen then go seen t else x :: go (x::seen) t in
  go [] l;;

(* variables of the tail C and of the callee                                 *)
let (s2n_pgc_vC4,s2n_pgc_pureC4,s2n_pgc_ensC4) = s2n_pgc_stmt3_parts
  S2N_PGG_TAIL_C_STMT;;

let (s2n_pgc_vD4,s2n_pgc_pureD4,s2n_pgc_ensD4) = s2n_pgc_stmt3_parts
  S2N_PGG_TAIL_D_STMT;;

let (s2n_pgc_pC4,s2n_pgc_qC4,s2n_pgc_cC4) = s2n_pgc_ens_parts
  s2n_pgc_ensC4;;

let (s2n_pgc_sC4,s2n_pgc_pC4body) = dest_abs s2n_pgc_pC4;;

let (s2n_pgc_sQC,s2n_pgc_qC4body) = dest_abs s2n_pgc_qC4;;

let (s2n_pgc_vS,s2n_pgc_pureS,s2n_pgc_preS,s2n_pgc_postS,s2n_pgc_frameS) =
  s2n_pgc_stmt_parts
  S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* the renaming of the callee variables to those of the tail                 *)
let s2n_pgc_td_ren_pairs =
  [`a_v:byte`,`av:byte`; `cv1:byte`,`cv:byte`; `sv1:byte`,`sv:byte`;
   `fex6:byte`,`ex:byte`; `fwc6:byte`,`wcf:byte`;
   `fem6:num->int64`,`em:num->int64`; `fwm6:num->int64`,`wm:num->int64`;
   `flg6:int32`,`flg:int32`];;

let s2n_pgc_td_ren t = vsubst s2n_pgc_td_ren_pairs t;;

(* callee precondition atoms, renamed, flattened under the pure facts        *)
let (_,s2n_pgc_pcsS) = s2n_pgc_pre_conjuncts s2n_pgc_preS;;

let s2n_pgc_knownD = [`~(conn:int64 = word 0)`; `~(sec:int64 = word 0)`];;

let s2n_pgc_atomsS = map s2n_pgc_td_ren (s2n_pgc_flatten_pre s2n_pgc_knownD
  (list_mk_conj s2n_pgc_pcsS));;

(* the statement of the segment S_D (the variables and the pure facts are    *)
(* those of the tail D)                                                      *)
let s2n_pgc_td_vars = s2n_pgc_vD4;;

let s2n_pgc_ens_const = `ensures:(armstate->armstate->bool)->(armstate->
  bool)->(armstate->bool)->(armstate->armstate->bool)->bool`;;

let s2n_pgc_td_res =
  `s2n_prch_res_gcc13_O2 pc wire cnt ncs a_v psk hm fex6 fwc6 fem6 fwm6 dc cs
     csv svv r b cr fs fc ciph boost v rafn cifn e`;;

let s2n_pgc_td_ok = subst [s2n_pgc_td_res,`RES:num#int64`] `(~(val (cv1:byte)
  < val (sv1:byte) /\ s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word
  0x5600)) /\ ~(s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word 0xff) /\ bit
  s2n_connection__handshake__renegotiation_bit (rf:byte)) /\ FST(RES:num#int64)
  = 0)`;;

let s2n_pgc_td_err_cases =
  subst [s2n_pgc_td_res,`RES:num#int64`]
  `(if val (cv1:byte) < val (sv1:byte) /\ s2n_sca_listed_gcc13_O2 e (val
    (cnt:int16)) (word 0x5600)
    then read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_FALLBACK_DETECTED
    else if s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word 0xff) /\
            bit s2n_connection__handshake__renegotiation_bit (rf:byte)
    then read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_BAD_MESSAGE
    else if FST(RES:num#int64) = 1
    then read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_NULL
    else if FST(RES) = 2 then T
    else read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_CIPHER_NOT_SUPPORTED)`;;

let s2n_pgc_td_sd_ok_post =
  subst [s2n_pgc_td_ok,`OK:bool`; s2n_pgc_td_res,`RES:num#int64`]
  `(OK /\ read PC s = word(pc + 0x5177c) /\ read SP s = stackpointer /\
    read X19 s = conn /\ read X20 s = word_add stackpointer (word 40) /\
    read (memory :> bytes64 sec) s = SND(RES:num#int64) /\
    read (memory :> bytes32 conn) s =
    (if s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word 0xff)
     then word_or (flg6:int32) (word 8) else flg6))`;;

let s2n_pgc_td_sd_err_post =
  subst [s2n_pgc_td_ok,`OK:bool`; s2n_pgc_td_err_cases,`ERRS:bool`]
  `(~OK /\ read PC s = returnaddress /\
    read SP s = word_add stackpointer (word 64) /\
    read X30 s = returnaddress /\ read X19 s = x19_init /\
    read X20 s = x20_init /\ read X29 s = x29_init /\
    read X0 s = word 0xffffffff /\ ERRS)`;;

let s2n_pgc_td_qsd = mk_abs(s2n_pgc_td_s, mk_disj(s2n_pgc_td_sd_ok_post,
  s2n_pgc_td_sd_err_post));;

let s2n_pgc_td_psd_text =
 `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x5175c) /\
  read SP s = stackpointer /\
  read X19 s = conn /\
  read (memory :> bytes64 stackpointer) s = x29_init /\
  read (memory :> bytes64(word_add stackpointer (word 8))) s = returnaddress /\
  read (memory :> bytes64(word_add stackpointer (word 16))) s = x19_init /\
  read (memory :> bytes64(word_add stackpointer (word 24))) s = x20_init /\
  read X20 s = word_add stackpointer (word 40) /\
  read (memory :> bytes8 (word_add conn (word 3586))) s = fl8 /\
  read (memory :> bytes64 (word_add conn (word 3512))) s = wire /\
  read (memory :> bytes32 (word_add conn (word 3520))) s = csz`;;

(* the callee's precondition facts that the segment uses                     *)
let s2n_pgc_td_callee_atoms = snd (List.fold_left (fun (k,acc) a -> (k+1, if k
  >= 7 then acc @ [a] else acc)) (0,[]) s2n_pgc_atomsS);;

let s2n_pgc_td_psd = mk_abs(s2n_pgc_td_s, list_mk_conj (conjuncts
  s2n_pgc_td_psd_text @ s2n_pgc_td_callee_atoms));;

let s2n_pgc_td_c_sd =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 704),704);
             memory :> bytes(conn,4);
             memory :> bytes(word_add conn (word 904),8);
             memory :> bytes(sec,8);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

(* the segment S_D: statement                                                *)
(* the count of suites and the policy are expressions of the other variables *)
let s2n_pgc_td_cnt_e = `word_subword (csz:int32) (1,16):int16`;;

let s2n_pgc_td_pol_e = `(if (override:int64) = word 0 then (cpolicy:int64)
  else override)`;;

let s2n_pgc_td_sub t = vsubst [s2n_pgc_td_cnt_e,`cnt:int16`;
  s2n_pgc_td_pol_e,`pol:int64`] t;;

let s2n_pgc_td_pure_sd = conjuncts s2n_pgc_pureD4;;



let s2n_pgc_td_psd = mk_abs(s2n_pgc_td_s, s2n_pgc_td_sub (snd(dest_abs
  s2n_pgc_td_psd)));;

let s2n_pgc_td_qsd = mk_abs(s2n_pgc_td_s, s2n_pgc_td_sub (snd(dest_abs
  s2n_pgc_td_qsd)));;

let S2N_PGC_SEG_D_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_pgc_ens_const, [`arm:armstate->armstate->bool`;
      s2n_pgc_td_psd; s2n_pgc_td_qsd; s2n_pgc_td_c_sd]) in
    list_mk_forall(s2n_pgc_td_vars, mk_imp(list_mk_conj s2n_pgc_td_pure_sd,
      ens)) in
  fun () -> t;;


let s2n_pgc_knownC = [`~(conn:int64 = word 0)`; `~(sec:int64 = word 0)`;
              `~(a_cs:int64 = word 0)`; `~(config:int64 = word 0)`];;

let s2n_pgc_atomsC = s2n_pgc_flatten_pre s2n_pgc_knownC s2n_pgc_pC4body;;

let s2n_pgc_tdD_jidx = [4;5;6;7;9;10;11;12;13;14;15;17;19;20;21;26;28;29;30;
  31;32;33;35;36;37;38;43;44;45;46;47;48;49;50;51;52];;

let s2n_pgc_tdD_J_extra = conjuncts
 `!j. j < val (ncs:int16)
      ==> read (memory :> bytes(s2n_sca_eff_gcc13_O2 (a_v:byte) (cs:num->int64)
        (csv:num->num) j,s2n_cipher_suite_size)) (s:armstate) =
          s2n_sca_effv_gcc13_O2 a_v csv (svv:num->num) j`;;

let s2n_pgc_tdD_J_eph = conjuncts
 `!j. j < val (ncs:int16) /\
      ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 (a_v:byte) (csv:num->num)
        (svv:num->num) j) = word 0)
      ==> read (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
        a_v csv svv j))) (s:armstate) = (eph:num->byte) j`;;

let s2n_pgc_tdD_J = s2n_pgc_td_dedup (map (fun i -> el i s2n_pgc_atomsC)
  s2n_pgc_tdD_jidx @ s2n_pgc_tdD_J_extra @ s2n_pgc_tdD_J_eph);;

(* the statements of the segment S_D', of the tail D                         *)
let s2n_pgc_td_Jbody = list_mk_conj s2n_pgc_tdD_J;;

let s2n_pgc_td_Jabs = mk_abs(s2n_pgc_td_s, s2n_pgc_td_Jbody);;

let s2n_pgc_td_psd_body = snd(dest_abs s2n_pgc_td_psd);;

let s2n_pgc_td_qsd_body = snd(dest_abs s2n_pgc_td_qsd);;

let s2n_pgc_td_pre' = mk_abs(s2n_pgc_td_s, mk_conj(s2n_pgc_td_psd_body,
  s2n_pgc_td_Jbody));;

let s2n_pgc_td_qsd' = mk_abs(s2n_pgc_td_s, mk_conj(s2n_pgc_td_qsd_body,
  s2n_pgc_td_Jbody));;

let S2N_PGC_SEG_D'_STMT_FN =
  let t =
    let ens = list_mk_comb(s2n_pgc_ens_const, [`arm:armstate->armstate->bool`;
      s2n_pgc_td_pre'; s2n_pgc_td_qsd'; s2n_pgc_td_c_sd]) in
    list_mk_forall(s2n_pgc_td_vars, mk_imp(list_mk_conj s2n_pgc_td_pure_sd,
      ens)) in
  fun () -> t;;

(* the suite that the loop of s2n_set_cipher_as_server selects is one that   *)
(* the candidate function g proposes                                         *)
let S2N_PGC_LOOP_MEM_FIN jt =
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         REPEAT DISJ2_TAC THEN EXISTS_TAC jt THEN
         ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];;

let S2N_PGC_LOOP_MEM = prove
 (`!n i (g:num->num#int64#bool) st (f:int64) (l:int64).
     FST(s2n_sca_loop_gcc13_O2 n i g st f l) = 0
     ==> (SND(s2n_sca_loop_gcc13_O2 n i g st f l) = f /\ ~(f = word 0)) \/
         (SND(s2n_sca_loop_gcc13_O2 n i g st f l) = l /\ ~(l = word 0)) \/
         (?j. i <= j /\ j < i + n /\ 3 <= FST(g j) /\
              SND(s2n_sca_loop_gcc13_O2 n i g st f l) = FST(SND(g j)))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[s2n_sca_loop_gcc13_O2] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ; ARITH_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun ih ->
    ASSUME_TAC(SPECL [`i + 1`; `g:num->num#int64#bool`; `st:bool`] ih)) THEN
  REWRITE_TAC[s2n_sca_loop_gcc13_O2] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 0` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:int64`; `l:int64`]) THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN S2N_PGC_LOOP_MEM_FIN `j:num`;
    ALL_TAC] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 1` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 2` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC `FST((g:num->num#int64#bool) i) = 3` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:int64`; `(if l = word 0 then
      FST(SND((g:num->num#int64#bool) i)) else l):int64`]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `l:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST [S2N_PGC_LOOP_MEM_FIN `j:num`; S2N_PGC_LOOP_MEM_FIN `i:num`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `st \/ SND(SND((g:num->num#int64#bool) i))` THENL
   [ASM_REWRITE_TAC[] THEN TRY DISCH_TAC THEN S2N_PGC_LOOP_MEM_FIN `i:num`;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(if f = word 0 then FST(SND((g:num->
    num#int64#bool) i)) else f):int64`; `l:int64`]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `f:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST [S2N_PGC_LOOP_MEM_FIN `j:num`; S2N_PGC_LOOP_MEM_FIN `i:num`]);;

let S2N_PGC_CAND_ELT = prove
 (`!listed vcl avail authok ksnull ksr ksb cfgnull cr pskok lowv p h.
     3 <= FST(s2n_sca_cand_gcc13_O2 listed vcl avail authok ksnull ksr ksb
                cfgnull cr pskok lowv p h)
     ==> FST(SND(s2n_sca_cand_gcc13_O2 listed vcl avail authok ksnull ksr ksb
                   cfgnull cr pskok lowv p h)) = p`,
  REWRITE_TAC[s2n_sca_cand_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ARITH_TAC);;

let S2N_PGC_G_ELT = prove
 (`!e count av psk hm pc ex wcf em wm dc cs csv svv r b cr fs fc ciph j.
     3 <= FST(s2n_sca_g_gcc13_O2 e count av psk hm pc ex wcf em wm dc cs csv
                svv r b cr fs fc ciph j)
     ==> FST(SND(s2n_sca_g_gcc13_O2 e count av psk hm pc ex wcf em wm dc cs
                   csv svv r b cr fs fc ciph j)) = s2n_sca_eff_gcc13_O2 av cs
                     csv j`,
  REWRITE_TAC[s2n_sca_g_gcc13_O2] THEN REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC S2N_PGC_CAND_ELT);;

(* proof of the segment S_D                                                  *)
let S2N_PGC_SD_EX = S2N_PGT_EXEC;;

let S2N_PGC_SD_CALLEE_THM =
  CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
   (REWRITE_RULE[s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2]
     S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_PGC_SD_ILIST =
  map (fun v -> match fst(dest_var v) with
         "returnaddress" -> `read X30 s:int64`
       | "stackpointer" -> `read SP s:int64`
       | _ -> s2n_pgc_td_sub (s2n_pgc_td_ren v)) s2n_pgc_vS;;

let S2N_PGC_SD_RES = rhs(concl(REWRITE_CONV[s2n_prch_res_gcc13_O2]
  (s2n_pgc_td_sub s2n_pgc_td_res)));;

let s2n_pgc_sd_c1 = s2n_pgc_td_sub `val (cv1:byte) < val (sv1:byte) /\
  s2n_sca_listed_gcc13_O2 e (val (cnt:int16)) (word 0x5600)`;;

let s2n_pgc_sd_c2 = s2n_pgc_td_sub `s2n_sca_listed_gcc13_O2 e (val
  (cnt:int16)) (word 0xff) /\ bit s2n_connection__handshake__renegotiation_bit
  (rf:byte)`;;

let s2n_pgc_sd_f n = subst [S2N_PGC_SD_RES,`RES:num#int64`] (subst
  [mk_small_numeral n,`N:num`] `FST(RES:num#int64) = N`);;

let S2N_PGC_SD_RESOLVE_IF ts =
  let ths = map ASSUME ts in
  RULE_ASSUM_TAC(fun th -> if is_cond(concl th) then REWRITE_RULE ths th else
    th) THEN
  S2N_PGT_SPLIT_CONJS;;

let S2N_PGC_SD_FINAL = S2N_FINAL_TAC THEN REWRITE_TAC[s2n_prch_res_gcc13_O2]
  THEN ASM_REWRITE_TAC[];;

let S2N_PGC_SD_ERR_EXIT = ARM_STEPS_TAC S2N_PGC_SD_EX [9] THEN ARM_STEPS_TAC
  S2N_PGC_SD_EX (10--14) THEN S2N_PGC_SD_FINAL;;

let S2N_PGC_SD_OK_EXIT = ARM_STEPS_TAC S2N_PGC_SD_EX [9] THEN
  S2N_PGC_SD_FINAL;;

let S2N_PGC_SD_LEAF = W(fun (asl,_) ->
  if exists (fun (_,th) -> concl th = `read X0 s8 = word 0:int64`) asl
  then S2N_PGC_SD_OK_EXIT else S2N_PGC_SD_ERR_EXIT);;

let rec S2N_PGC_SD_CASES : tactic = fun gl ->
  let (asl,w) = gl in
  match (try Some (find (fun (_,th) -> is_cond(concl th)) asl) with Failure _
    -> None) with
    None -> S2N_PGC_SD_LEAF gl
  | Some (_,th) ->
      let (c,_) = dest_cond (concl th) in
      (ASM_CASES_TAC c THENL
        [S2N_PGC_SD_RESOLVE_IF [c] THEN S2N_PGC_SD_CASES;
         S2N_PGC_SD_RESOLVE_IF [mk_neg c] THEN
         RULE_ASSUM_TAC(REWRITE_RULE[s2n_sca_final_gcc13_O2]) THEN
           S2N_PGC_SD_CASES]) gl;;

let S2N_PGC_SD_AFTER = S2N_PGC_SD_CASES;;

(* if the count is known to be 0 (the list is NULL), rewrite the facts with  *)
(* it                                                                        *)
let S2N_PGC_SD_CNT_NORM =
  W(fun (asl,_) ->
    let eqs = filter (fun th -> let c = concl th in is_eq c && lhs c =
      s2n_pgc_td_cnt_e)
                     (map snd asl) in
    if eqs = [] then ALL_TAC
    else RULE_ASSUM_TAC(fun th -> if mem th eqs then th else REWRITE_RULE eqs
      th));;

let S2N_PGC_SD_BODY ilist =
  S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGT_UNGUARD THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2])
    THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PGT_UNGUARD THEN S2N_PGT_SPLIT_CONJS THEN
  ARM_STEPS_TAC S2N_PGC_SD_EX (1--4) THEN
  S2N_PC_TAC [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  ARM_STEPS_TAC S2N_PGC_SD_EX (5--7) THEN
  (SUBGOAL_THEN `read (W2 :> bottom_16) s7 = word_subword (csz:int32)
    (1,16):int16` ASSUME_TAC THENL
    [FIRST_ASSUM(fun th ->
       if is_eq(concl th) && lhand(concl th) = `read X2 s7:int64`
       then REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                        READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                        DIMINDEX_16; th] THEN CONV_TAC WORD_BLAST
       else NO_TAC);
     ALL_TAC]) THEN
  S2N_PGC_SD_CNT_NORM THEN
  S2N_PGT_SUBWIN_TAC 704 THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGC_SD_EX, S2N_PGC_SD_CALLEE_THM)
     ilist 8 THEN
  S2N_PGC_DROP_WIN 704 THEN
  S2N_PGC_SD_AFTER;;

let s2n_pgc_sd_null_wire = (fun l -> map (vsubst [`word
  0:int64`,`wire:int64`]) l);;

let s2n_pgc_sd_null_psk = (fun l -> map (vsubst [`word 0:int64`,`psk:int64`])
  l);;

let S2N_PGC_SD_SUBST_WIRE = (SUBST_ALL_TAC(ASSUME `wire:int64 = word 0`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN S2N_PGT_UNGUARD THEN
    S2N_PGT_SPLIT_CONJS;;

let S2N_PGC_SD_SUBST_PSK = (SUBST_ALL_TAC(ASSUME `psk:int64 = word 0`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN S2N_PGT_UNGUARD THEN
    S2N_PGT_SPLIT_CONJS;;

let S2N_PGC_SEG_D = prove(S2N_PGC_SEG_D_STMT_FN(),
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [S2N_PGC_SD_SUBST_WIRE THEN
    (ASM_CASES_TAC `psk:int64 = word 0` THENL
      [S2N_PGC_SD_SUBST_PSK THEN S2N_PGC_SD_BODY (s2n_pgc_sd_null_psk
        (s2n_pgc_sd_null_wire S2N_PGC_SD_ILIST));
       S2N_PGC_SD_BODY (s2n_pgc_sd_null_wire S2N_PGC_SD_ILIST)]);
    (ASM_CASES_TAC `psk:int64 = word 0` THENL
      [S2N_PGC_SD_SUBST_PSK THEN S2N_PGC_SD_BODY (s2n_pgc_sd_null_psk
        S2N_PGC_SD_ILIST);
       S2N_PGC_SD_BODY S2N_PGC_SD_ILIST])]);;

(* S_D' = S_D with the facts J_D kept                                        *)
let S2N_PGC_SEG_D_KEEPS = s2n_pgc_mk_keep_lemmas s2n_pgc_td_c_sd;;

let S2N_PGC_SEGD_KEPT_TAC =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  S2N_PGT_SUBWIN_TAC 704 THEN S2N_PGT_UNGUARD THEN S2N_PGC_EXPAND_WIN 704 THEN
  S2N_PGC_DROP_WIN 65760 THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]) THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PGT_SPLIT_CONJS THEN
  ABBREV_TAC `pol:int64 = (if override = word 0 then cpolicy else override)`
    THEN
  REPEAT STRIP_TAC THEN
  S2N_PGC_ATOM_TAC S2N_PGC_SEG_D_KEEPS s2n_pgc_td_vars s2n_pgc_td_c_sd;;

let S2N_PGC_SEG_D' = prove(S2N_PGC_SEG_D'_STMT_FN(),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    mk_abs(s2n_pgc_td_s,s2n_pgc_td_psd_body);
    mk_abs(s2n_pgc_td_s,s2n_pgc_td_qsd_body);
    s2n_pgc_td_c_sd; s2n_pgc_td_Jabs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THENL
   [S2N_PGC_SEGD_KEPT_TAC;
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (SPECL s2n_pgc_td_vars S2N_PGC_SEG_D)
      th))]);;

(* the statement of the tail D: post and frame                               *)
(* the ghosts of the tail C for the suite j chosen by the loop               *)
let s2n_pgc_td_effj = `s2n_sca_eff_gcc13_O2 (a_v:byte) (cs:num->int64)
  (csv:num->num) (j:num)`;;

let s2n_pgc_td_effvj = `s2n_sca_effv_gcc13_O2 (a_v:byte) (csv:num->num)
  (svv:num->num) (j:num)`;;

let s2n_pgc_td_kexj = subst [s2n_pgc_td_effvj,`V:num`] `s2n_sca_kex_gcc13_O2
  (V:num)`;;

let s2n_pgc_td_authj = subst [s2n_pgc_td_effvj,`V:num`]
  `(word(s2n_sca_field_gcc13_O2 (V:num) 40 4)):int32`;;

let s2n_pgc_td_ephj = `(eph:num->byte) (j:num)`;;

let s2n_pgc_td_flags' = s2n_pgc_td_sub `(if s2n_sca_listed_gcc13_O2 (e:num->
  int16) (val (cnt:int16)) (word 0xff) then word_or (flg6:int32) (word 8) else
  flg6):int32`;;

let s2n_pgc_td_cflagsj = subst [s2n_pgc_td_flags',`FL:int32`] `(word_subword
  (FL:int32) (0,8)):byte`;;

let s2n_pgc_td_lbj = subst [s2n_pgc_td_effvj,`V:num`] `tls_u16
  (s2n_sca_iana_gcc13_O2 (V:num))`;;

let s2n_pgc_td_aokj =
  subst [s2n_pgc_td_authj,`a_auth:int32`; s2n_pgc_td_kexj,`a_kex:int64`;
    s2n_pgc_td_ephj,`a_eph:byte`; s2n_pgc_td_cflagsj,`a_cflags:byte`]
  `(\i. s2n_sig_scheme_ok_gcc13_O2 a_v (bit 2 (a_cflags:byte) \/
    ~((config:int64) = word 0) /\ bit 1 (fflags:byte)) mode a_auth a_kex a_eph
    (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t))
    a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash i)
    (a_alg i) (a_lnid i) (a_cnid i)):num->bool`;;

let s2n_pgc_td_ghost_subst =
  [s2n_pgc_td_effj,`a_cs:int64`; s2n_pgc_td_kexj,`a_kex:int64`;
    s2n_pgc_td_authj,`a_auth:int32`;
   s2n_pgc_td_ephj,`a_eph:byte`; s2n_pgc_td_cflagsj,`a_cflags:byte`;
     s2n_pgc_td_lbj,`lb:byte list`;
   s2n_pgc_td_aokj,`a_ok:num->bool`];;



let S2N_PGC_TD_EX = S2N_PGT_EXEC;;

let (_,[s2n_pgc_td_nn;s2n_pgc_td_ii;s2n_pgc_td_gg;s2n_pgc_td_stt;
  s2n_pgc_td_ff;s2n_pgc_td_ll]) = strip_comb S2N_PGC_SD_RES;;

let s2n_pgc_td_jlt = `j < val (ncs:int16)`;;

let s2n_pgc_td_gj = mk_comb(s2n_pgc_td_gg,`j:num`);;

let s2n_pgc_td_gelt_tm =
  vsubst [s2n_pgc_td_gj,`g:num#int64#bool`]
   (mk_eq(`FST(SND(g:num#int64#bool)):int64`, `s2n_sca_eff_gcc13_O2 a_v cs csv
     (j:num)`));;

let s2n_pgc_td_sndeff = mk_eq(mk_comb(`SND:num#int64->int64`,S2N_PGC_SD_RES),
  s2n_pgc_td_effj);;

let s2n_pgc_td_inst_j =
  W(fun (asl,_) ->
    let jlt_th = ASSUME s2n_pgc_td_jlt in
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if is_forall c &&
         (let (x,b) = dest_forall c in
          type_of x = `:num` && is_imp b &&
          mem (mk_comb(mk_comb(`(<):num->num->bool`,x),`val (ncs:int16)`))
              (conjuncts(lhand b)))
      then STRIP_ASSUME_TAC (REWRITE_RULE[jlt_th] (SPEC `j:num` th))
      else ALL_TAC) asl);;

let s2n_pgc_td_static = `read (memory :> bytes (s2n_sca_eff_gcc13_O2
  (a_v:byte) (cs:num->int64) (csv:num->num) (j:num),104)) s1 =
  s2n_sca_effv_gcc13_O2 a_v csv (svv:num->num) j`;;

let [td_w8;td_w32;td_w64] = CONJUNCTS S2N_PGC_SCA_READ_WORDS;;

let s2n_pgc_td_effvj_t = `s2n_sca_effv_gcc13_O2 (a_v:byte) (csv:num->num)
  (svv:num->num) (j:num)`;;

let s2n_pgc_td_inst_word th k =
  let th1 = ISPECL [s2n_pgc_td_effj; `104`; s2n_pgc_td_effvj_t;
    mk_small_numeral k; `s1:armstate`] th in
  let ant = lhand(concl th1) in
  MP th1 (CONJ (ASSUME s2n_pgc_td_static) (EQT_ELIM(NUM_REDUCE_CONV(rand
    ant))));;

let s2n_pgc_td_a1 = s2n_pgc_td_inst_word td_w64 32;;

let s2n_pgc_td_a2 = s2n_pgc_td_inst_word td_w32 40;;

let s2n_pgc_td_a3 = MP (ISPECL [s2n_pgc_td_effj; `104`; s2n_pgc_td_effvj_t;
  `s1:armstate`] S2N_PGC_SCA_READ_IANA)
                (CONJ (ASSUME s2n_pgc_td_static) (EQT_ELIM(NUM_REDUCE_CONV `26
                  <= 104`)));;

let s2n_pgc_td_data = `(word(pc + libs2n_data):int64),libs2n_data_size`;;

let s2n_pgc_td_img = `(word pc:int64),libs2n_size`;;

let s2n_pgc_td_f3 = subst [s2n_pgc_td_kexj,`K:int64`] `~(K:int64 = word 0)
  ==> ALL (nonoverlapping (K,1)) [word_sub stackpointer (word 65760),65760;
  tlsb,libs2n_tls_size]`;;

let S2N_PGC_TD_USE_IMP = W(fun (asl,w) -> FIRST_ASSUM(fun th ->
  if is_imp(concl th) && rand(concl th) = w
  then MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC));;

let s2n_pgc_td_tc_ghost = [`a_cs:int64`,`p:int64`;
  `a_kex:int64`,s2n_pgc_td_kexj; `a_auth:int32`,s2n_pgc_td_authj;
   `a_eph:byte`,s2n_pgc_td_ephj; `a_cflags:byte`,s2n_pgc_td_cflagsj; `lb:byte
     list`,s2n_pgc_td_lbj;
   `a_ok:num->bool`,s2n_pgc_td_aokj];;

let s2n_pgc_td_tc_ilist = map (fun v -> try assoc v s2n_pgc_td_tc_ghost with
  Failure _ -> v) (fst(strip_forall(concl S2N_PGG_TAIL_C)));;

let S2N_PGC_TD_CONTRA = FIRST_X_ASSUM(fun th -> if concl th = `~(word 0:int64
  = word 0)` then MP_TAC th THEN REWRITE_TAC[] else NO_TAC);;

let S2N_PGC_TD_MERGE =
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_prch_res_gcc13_O2]) THEN S2N_PGT_SPLIT_CONJS
    THEN
  MP_TAC(SPECL [s2n_pgc_td_nn;s2n_pgc_td_ii;s2n_pgc_td_gg;s2n_pgc_td_stt;
    s2n_pgc_td_ff;s2n_pgc_td_ll] S2N_PGC_LOOP_MEM) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THENL [S2N_PGC_TD_CONTRA; S2N_PGC_TD_CONTRA; ALL_TAC] THEN
  SUBGOAL_THEN s2n_pgc_td_gelt_tm ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGC_G_ELT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN s2n_pgc_td_jlt ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `j < 0 + val
     (ncs:int16)`)) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN s2n_pgc_td_sndeff ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]
    THEN
  s2n_pgc_td_inst_j THEN
  STRIP_ASSUME_TAC (REWRITE_RULE[GSYM s2n_sca_kex_gcc13_O2] s2n_pgc_td_a1)
    THEN
  STRIP_ASSUME_TAC s2n_pgc_td_a2 THEN STRIP_ASSUME_TAC s2n_pgc_td_a3 THEN
  ABBREV_TAC `p:int64 = s2n_sca_eff_gcc13_O2 (a_v:byte) (cs:num->int64)
    (csv:num->num) (j:num)` THEN
  SUBGOAL_THEN `ALL (nonoverlapping (p:int64,104)) [word_sub stackpointer (word
    65760),65760; tlsb,libs2n_tls_size]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN CONJ_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING
     THEN
    EXISTS_TAC s2n_pgc_td_data THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN s2n_pgc_td_f3 ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN (subst [s2n_pgc_td_kexj,`K:int64`] `S2N_CHV2_STATIC pc
      (K:int64,1)`) MP_TAC THENL
      [S2N_PGC_TD_USE_IMP; ALL_TAC] THEN
    REWRITE_TAC[S2N_CHV2_STATIC; EX; OR_CLAUSES] THEN STRIP_TAC THEN
    REWRITE_TAC[ALL] THEN CONJ_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING
      THEN
    FIRST [EXISTS_TAC s2n_pgc_td_data THEN CONJ_TAC THEN
             FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC s2n_pgc_td_img THEN CONJ_TAC THEN
             FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  S2N_PGT_EXPAND_COPIES THEN
  SUBGOAL_THEN `nonoverlapping (word_add (p:int64) (word 24),2) (word_sub
    stackpointer (word 65760),65760)` ASSUME_TAC THENL [NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME (mk_eq(`read (memory :> bytes32 conn)
    s1`, s2n_pgc_td_flags'))] (SPECL [`conn:int64`; `s1:armstate`]
    S2N_PGC_BYTE0_OF_32)) THEN
  SUBGOAL_THEN `read (memory :> bytes64 sec) s1 = (p:int64)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_PGT_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PGC_TD_EX S2N_PGG_TAIL_C s2n_pgc_td_tc_ilist 2
    THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[s2n_prch_res_gcc13_O2] THEN ASM_REWRITE_TAC[]
    THEN
  REWRITE_TAC[ARITH_EQ] THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];;

let S2N_PGC_TD_FIN_ERR = S2N_FINAL_TAC THEN REWRITE_TAC[s2n_prch_res_gcc13_O2]
  THEN ASM_REWRITE_TAC[];;

let rec S2N_PGC_TD_ERR_CASES_ ths : tactic = fun gl ->
  let (asl,w) = gl in
  match (try Some (find (fun (_,th) -> is_cond(concl th)) asl) with Failure _
    -> None) with
    None ->
      (RULE_ASSUM_TAC(fun th ->
         if is_neg(concl th) && not(mem th ths) &&
            can (find_term (fun u -> is_const u && fst(dest_const u) =
              "s2n_sca_loop_gcc13_O2")) (concl th)
         then REWRITE_RULE ths th else th) THEN
       S2N_PGT_SPLIT_CONJS THEN S2N_PGC_TD_FIN_ERR) gl
  | Some (_,th) ->
      let (c,_) = dest_cond (concl th) in
      let cp = ASSUME c and cn = ASSUME (mk_neg c) in
      (ASM_CASES_TAC c THENL
        [S2N_PGC_SD_RESOLVE_IF [c] THEN S2N_PGC_TD_ERR_CASES_ (cp::ths);
         S2N_PGC_SD_RESOLVE_IF [mk_neg c] THEN S2N_PGC_TD_ERR_CASES_
           (cn::ths)]) gl;;

let S2N_PGC_TD_ERR_CASES = RULE_ASSUM_TAC(REWRITE_RULE[s2n_prch_res_gcc13_O2])
  THEN S2N_PGC_TD_ERR_CASES_ [];;

let S2N_PGC_TD_ERROR = S2N_PGC_TD_ERR_CASES;;

let S2N_PGG_TAIL_D = prove(S2N_PGG_TAIL_D_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PGT_UNGUARD THEN
  S2N_CONTRACT_SIM_TAC S2N_PGC_TD_EX S2N_PGC_SEG_D' (S2N_PGT_ILIST
    S2N_PGC_SEG_D') 1 THENL
   [S2N_PGC_TD_MERGE; S2N_PGC_TD_ERROR]);;
