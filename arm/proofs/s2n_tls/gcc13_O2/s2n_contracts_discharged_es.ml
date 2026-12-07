(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ======================================================================= *)
(* Discharge of the contract of s2n_client_hello_recv that the statement   *)
(* of s2n_establish_session assumes.                                       *)
(*                                                                         *)
(* The statement of s2n_establish_session (s2n_establish_session_spec.ml)  *)
(* has, for a connection that has no ClientHello yet (bit 0 of the byte at *)
(* s2n_connection__handshake__client_hello_received clear), these premises *)
(* about the call of s2n_client_hello_recv, with the predicates W (on the  *)
(* stack pointer), P (on the state at the call) and Q (on the result r and *)
(* the state after the call):                                              *)
(*  1. the contract s2n_es_chr_contract_gcc13_O2 pc conn secure tlsb W P   *)
(*     Q: for a 16-byte aligned stack pointer with W, called with conn in  *)
(*     x0 in a state with P, the function returns with Q (w0) in the       *)
(*     state, and changes only what the ABI allows, x18, x30, the window   *)
(*     of 4976 bytes below the stack pointer, the connection, the 8 bytes  *)
(*     at secure and the thread-local block;                               *)
(*  2. s2n_es_kept_gcc13_O2 sp P and, for every r, s2n_es_kept_gcc13_O2 sp *)
(*     (Q r): the changes that s2n_establish_session makes around the call *)
(*     (the registers and the 32 bytes of its frame) keep P and Q r;       *)
(*  3. Q r s and ~bit 31 r give the facts s2n_es_atoms_gcc13_O2 about the  *)
(*     connection at s (the fields that the callees of                     *)
(*     s2n_establish_session read), with the values that the call writes   *)
(*     (the state of early data, the state machine, the handshake type);   *)
(*  4. W holds at the stack pointer of the call (the lemma assumes it, as  *)
(*     the statement does).                                                *)
(*                                                                         *)
(* This file defines W, P and Q (s2n_es_chr_stack_gcc13_O2,                *)
(* s2n_es_chr_pre_gcc13_O2 and s2n_es_chr_post_gcc13_O2) from the          *)
(* statement of s2n_client_hello_recv, with the variables of that          *)
(* statement, and proves S2N_ES_CHR_DISCHARGE: for all values of the       *)
(* variables that satisfy the hypotheses of that statement that do not     *)
(* mention the stack pointer, the actual protocol version 34 (TLS 1.3, av0 *)
(* = word 34: the case that s2n_establish_session covers), the equations   *)
(* that give the parameters of s2n_es_atoms_gcc13_O2 that the call changes *)
(* or that the connection fixes (eds, async, widx, ap, scs, sm, htype,     *)
(* cov, ctype, fle, prf, primed or not as in the statement) and the facts  *)
(* of s2n_establish_session about its regions (secure, the configuration,  *)
(* psk, pdata), the premises 1 to 3 hold for W, P and Q. The hypotheses    *)
(* left of the lemma are those of the theorem of s2n_client_hello_recv     *)
(* (callee statements).                                                    *)
(*                                                                         *)
(* - W E: the facts of the statement about the stack, for the stack        *)
(*   pointer E - 96 of the statement (the window of 4880 bytes of the      *)
(*   callees, the 64 bytes of s2n_process_client_hello and the 32 bytes of *)
(*   the frame of s2n_client_hello_recv); the same facts for the 32 bytes  *)
(*   of the frame of s2n_establish_session in place of those of the frame  *)
(*   of the callee (so that the regions that the callee reads are apart    *)
(*   from the frame of the caller, and P is kept by its stores); and that  *)
(*   the PSK structure and the data of its early data protocol are apart   *)
(*   from the window.                                                      *)
(* - P s: the facts of the precondition after the registers (the contents  *)
(*   of the connection, the tables, the cipher suites), with the facts of  *)
(*   s2n_es_atoms_gcc13_O2 about the chosen PSK, the early data callback   *)
(*   and the client authentication fields of the configuration, and the    *)
(*   tables of the handshakes (read-only data of the library).             *)
(* - Q r s: r is negative, or the postcondition of s2n_client_hello_recv   *)
(*   (for the choice of the key exchange group) gives the contents of the  *)
(*   connection (s2n_prch_pieces_gcc13_O2: the bytes at conn + 4 and from  *)
(*   conn + 912 with the writes of the choice of the group and of the      *)
(*   handshake type, the state machine and the state of early data), the   *)
(*   flags word, the pointer at secure (the chosen cipher suite, with its  *)
(*   PRF), and the facts about the memory outside the connection that P    *)
(*   has.                                                                  *)
(*                                                                         *)
(* The proof has the pieces S2N_ESD_KEPT_Q and S2N_ESD_KEPT_P (the changes *)
(* around the call keep Q r and P), S2N_ESD_KEPT_J (the callee keeps the   *)
(* cipher suites and the facts of P outside the connection), S2N_ESD_A     *)
(* (the theorem of the callee at the stack pointer of the call, with those *)
(* facts carried), S2N_ESD_C (its postcondition gives Q), S2N_ESD_CONTRACT *)
(* and S2N_ESD_ATOMS (the fields of the connection from the pieces).       *)
(* ======================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ----------------------------------------------------------------------- *)
(* The pieces of the statement of s2n_client_hello_recv: its               *)
(* variables, the facts that do not mention the stack pointer              *)
(* (data), those that do (stack), the precondition after the               *)
(* registers (atoms) and the postcondition.                                *)
(* ----------------------------------------------------------------------- *)

let s2n_esd_stmt =
  S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let (s2n_esd_vars, s2n_esd_body) = strip_forall s2n_esd_stmt;;

let (s2n_esd_ante, s2n_esd_ens) = dest_imp s2n_esd_body;;

let (s2n_esd_pre, s2n_esd_post, s2n_esd_frame) =
  match strip_comb s2n_esd_ens with
    (_,[_;p;q;c]) -> (p,q,c)
  | _ -> failwith "s2n_esd_ens";;

let s2n_esd_spv = `stackpointer:int64`;;

let s2n_esd_conjs = conjuncts s2n_esd_ante;;

let s2n_esd_stack = filter (free_in s2n_esd_spv) s2n_esd_conjs;;

let s2n_esd_data = filter (fun c -> not(free_in s2n_esd_spv c)) s2n_esd_conjs;;

let s2n_esd_pre_conjs = conjuncts (snd(dest_abs s2n_esd_pre));;

let s2n_esd_regs = fst(chop_list 8 s2n_esd_pre_conjs);;

let s2n_esd_atoms = snd(chop_list 8 s2n_esd_pre_conjs);;

(* ----------------------------------------------------------------------- *)
(* The condition W on the stack pointer of the call, from the              *)
(* facts about the stack.                                                  *)
(* ----------------------------------------------------------------------- *)

let s2n_esd_fun_ty a b = mk_type("fun",[a;b]);;

let s2n_esd_E = `E:int64`;;

(* the 32 bytes of the frame of s2n_client_hello_recv, and the 32 bytes of *)
(* the frame of s2n_establish_session, which lie above them                *)
let s2n_esd_cf = `word_add (stackpointer:int64) (word 64),32`;;
let s2n_esd_esf = `word_add (stackpointer:int64) (word 96),32`;;

let s2n_esd_is_abbr c =
  is_eq c && is_var(lhs c) &&
  (let n = fst(dest_var(lhs c)) in
   String.length n >= 4 && String.sub n 0 4 = "wins");;

let s2n_esd_has_cf c = can (find_term (fun t -> t = s2n_esd_cf)) c;;

let s2n_esd_cf_eqs =
  filter (fun c -> s2n_esd_is_abbr c && s2n_esd_has_cf (rhs c)) s2n_esd_stack;;

let s2n_esd_expand_cf t =
  vsubst (map (fun c -> (rhs c, lhs c)) s2n_esd_cf_eqs) t;;

(* the facts about the regions that are apart from the frame of the callee,  *)
(* for the frame of the caller                                               *)
let s2n_esd_mirror =
  let facts = filter (fun c -> not(s2n_esd_is_abbr c)) s2n_esd_conjs in
  let facts' = map s2n_esd_expand_cf facts in
  let facts'' = filter s2n_esd_has_cf facts' in
  map (subst [s2n_esd_esf, s2n_esd_cf]) facts'';;

let s2n_esd_sp' = `word_sub (E:int64) (word 96)`;;

let s2n_esd_norm =
  WORD_RULE `word_add (word_sub (E:int64) (word 96)) (word 96) = E`;;

(* the PSK structure and the data of its early data configuration are apart *)
(* from the window of the callee, which the facts of the statement of the   *)
(* callee do not say (they are about other regions)                         *)
let s2n_esd_xvars =
 [`maxed:int32`; `pv:byte`; `cs':int64`; `pdata:int64`; `psz:int32`;
  `pal:(byte)list`; `cb:int64`; `fov:byte`; `ftype:int32`; `hs12:num`];;

let s2n_esd_wextra =
 [`~(psk:int64 = word 0)
   ==> ALL (nonoverlapping (word_sub (E:int64) (word 4976),4976))
        [psk,s2n_psk_size;
         pdata:int64,s2n_early_data_alpn_length_gcc13_O2 ap]`];;

let s2n_esd_wbody =
  let t0 = list_mk_conj
    (map (vsubst [s2n_esd_sp', s2n_esd_spv]) (s2n_esd_stack @ s2n_esd_mirror)
     @ s2n_esd_wextra) in
  rhs(concl(DEPTH_CONV(REWR_CONV s2n_esd_norm) t0));;

let s2n_esd_wvars =
  filter (fun v -> free_in v s2n_esd_wbody)
         (s2n_esd_vars @ s2n_esd_xvars @ [`ap:num`]);;


let s2n_es_chr_stack_gcc13_O2 =
  let args = s2n_esd_wvars @ [s2n_esd_E] in
  let c = mk_var("s2n_es_chr_stack_gcc13_O2",
                 itlist (fun v t -> s2n_esd_fun_ty (type_of v) t) args
                   bool_ty) in
  new_definition (mk_eq(list_mk_comb(c,args), s2n_esd_wbody));;

(* ----------------------------------------------------------------------- *)
(* The precondition P and the postcondition Q.                             *)
(* ----------------------------------------------------------------------- *)

let s2n_esd_atoms_body = rhs(concl(SPEC_ALL s2n_es_atoms_gcc13_O2));;

(* the names of the variables of s2n_es_atoms_gcc13_O2 in this lemma         *)
let s2n_esd_ren =
 [`sec:int64`,`secure:int64`; `config:int64`,`cfg:int64`;
  `cv1:byte`,`cv:byte`; `sv1:byte`,`sv:byte`; `flg1:int32`,`fl:int32`;
  `cs':int64`,`cs:int64`; `eds':int32`,`eds:int32`; `sm':int32`,`sm:int32`;
  `fle':byte`,`fle:byte`];;

let s2n_esd_aconjs = conjuncts (vsubst s2n_esd_ren s2n_esd_atoms_body);;


(* the facts of s2n_es_atoms_gcc13_O2 about memory outside the connection    *)
(* other than the cipher suite: the chosen PSK, the configuration, the       *)
(* tables                                                                    *)
let s2n_esd_extra = snd(chop_list 19 s2n_esd_aconjs);;


let s2n_esd_s = `s:armstate`;;

(* the contents of the 900 bytes at conn + 4 and of the 3368 bytes at conn + *)
(* 912 after the choice of the group, as the postcondition of               *)
(* s2n_client_hello_recv gives them for an actual version above TLS 1.2     *)
let (s2n_esd_c1b, s2n_esd_c2b) =
  let ts = find_terms (fun t ->
    match strip_comb t with
      (Const("s2n_prch_pieces_gcc13_O2",_),[_;_;_;_]) -> true | _ -> false)
    s2n_esd_post in
  let t = find (fun t -> free_in `kd:num` t) ts in
  match strip_comb t with
    (_,[_;a;b;_]) -> (a,b)
  | _ -> failwith "esd: pieces";;

let s2n_esd_pieces_b =
  list_mk_comb(`s2n_prch_pieces_gcc13_O2`,
               [`conn:int64`; s2n_esd_c1b; s2n_esd_c2b; s2n_esd_s]);;

let s2n_esd_suite_fact =
 `?j. j < val (ncs:int16) /\
      SND (res_a:num#int64) = s2n_sca_eff_gcc13_O2 av0 cs csv j /\
      read (memory :> bytes32 (word_add (SND res_a) (word 96))) s =
      word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
             96 4)`;;

let s2n_esd_qs =
  list_mk_conj ([s2n_esd_suite_fact; s2n_esd_pieces_b;
    `read (memory :> bytes32 conn) s = flg1`;
    `read (memory :> bytes64 sec) s = SND (res_a:num#int64)`]
    @ s2n_esd_extra);;

let s2n_esd_pvars =
  let body = list_mk_conj (s2n_esd_atoms @ s2n_esd_extra) in
  filter (fun v -> free_in v body)
         (s2n_esd_vars @ s2n_esd_xvars @ [`ap:num`]);;

let s2n_esd_qvars =
  filter (fun v -> free_in v s2n_esd_qs)
         (s2n_esd_vars @ s2n_esd_xvars @ [`ap:num`]);;


let s2n_es_chr_pre_gcc13_O2 =
  let args = s2n_esd_pvars @ [s2n_esd_s] in
  let c = mk_var("s2n_es_chr_pre_gcc13_O2",
                 itlist (fun v t -> s2n_esd_fun_ty (type_of v) t) args
                   bool_ty) in
  new_definition
   (mk_eq(list_mk_comb(c,args),
          list_mk_conj (s2n_esd_atoms @ s2n_esd_extra)));;

let s2n_es_chr_post_gcc13_O2 =
  let r = `r:int32` in
  let args = s2n_esd_qvars @ [r; s2n_esd_s] in
  let c = mk_var("s2n_es_chr_post_gcc13_O2",
                 itlist (fun v t -> s2n_esd_fun_ty (type_of v) t) args
                   bool_ty) in
  new_definition
   (mk_eq(list_mk_comb(c,args), mk_disj(`bit 31 (r:int32)`, s2n_esd_qs)));;

(* ----------------------------------------------------------------------- *)
(* The statement of the lemma: the four premises of the                    *)
(* statement of s2n_establish_session.                                     *)
(* ----------------------------------------------------------------------- *)

let (s2n_esd_esvars, s2n_esd_esbody) =
  strip_forall S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let (s2n_esd_esante, _) = dest_imp s2n_esd_esbody;;
let s2n_esd_esconjs = conjuncts s2n_esd_esante;;

(* the facts of the statement of s2n_establish_session about the regions of  *)
(* the connection, the crypto parameters, the configuration and the chosen   *)
(* PSK (apart from the frame of the function and its callees), as the lemma  *)
(* names the variables                                                       *)
let s2n_esd_esfacts =
  map (fun i -> vsubst s2n_esd_ren (el i s2n_esd_esconjs))
      [10; 11; 12; 15; 16; 17; 18];;

(* the PSK structure and the data of its early data configuration are apart  *)
(* from the crypto parameters that s2n_client_hello_recv writes             *)
let s2n_esd_xfacts =
 [`~(psk:int64 = word 0)
   ==> ALL (nonoverlapping (sec:int64,8))
        [psk,s2n_psk_size;
         pdata:int64,s2n_early_data_alpn_length_gcc13_O2 ap]`];;

(* the ES parameters that the postcondition of s2n_client_hello_recv fixes *)
let s2n_esd_pvars_es =
 [`eds':int32`; `async:int64`; `widx:int16`; `ap:num`; `scs:int64`;
  `sm':int32`; `htype:int32`; `cov:byte`; `ctype:int32`; `fle':byte`;
  `prf:int32`];;

let s2n_esd_kd_cond = `~(kd = 0 \/ kd = 1 \/ kd = 3)`;;

let s2n_esd_eqs =
 [`eds':int32 = (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
                 then if eds = word 1 then word 4 else eds else eds)`;
  `async:int64 = word (s2n_elp_bytes_gcc13_O2 ccp 2048 8)`;
  `widx:int16 = word (s2n_elp_bytes_gcc13_O2 ccp 1586 2)`;
  `ap:num = s2n_elp_bytes_gcc13_O2 ccp 2384 256`;
  `scs:int64 = SND (res_a:num#int64)`;
  `sm':int32 = (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word 2 else sm)`;
  `htype:int32 = (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
                  then word_or htype2 (word 16) else htype2)`;
  `cov:byte = word (s2n_elp_bytes_gcc13_O2 ccp 1616 1)`;
  `ctype:int32 = word (s2n_elp_bytes_gcc13_O2 ccp 1620 4)`;
  `fle':byte = fl8`;
  `!j. j < val (ncs:int16) /\
       SND (res_a:num#int64) = s2n_sca_eff_gcc13_O2 av0 cs csv j
       ==> prf:int32 = word (s2n_sca_field_gcc13_O2
                              (s2n_sca_effv_gcc13_O2 av0 csv svv j) 96 4)`];;

let s2n_esd_lvars =
  filter (fun v -> not(mem (fst(dest_var v))
                         ["returnaddress"; "x19_init"; "x20_init";
                          "x29_init"]))
         s2n_esd_vars @ s2n_esd_xvars @ s2n_esd_pvars_es;;

let s2n_esd_E0 = `word_sub (stackpointer:int64) (word 32)`;;

let s2n_esd_c_of th = fst(strip_comb(lhs(snd(strip_forall(concl th)))));;

let s2n_esd_c_stack = s2n_esd_c_of s2n_es_chr_stack_gcc13_O2;;
let s2n_esd_c_pre = s2n_esd_c_of s2n_es_chr_pre_gcc13_O2;;
let s2n_esd_c_post = s2n_esd_c_of s2n_es_chr_post_gcc13_O2;;

let s2n_esd_Wt = list_mk_comb(s2n_esd_c_stack, s2n_esd_wvars);;
let s2n_esd_Pt = list_mk_comb(s2n_esd_c_pre, s2n_esd_pvars);;
let s2n_esd_Qt = list_mk_comb(s2n_esd_c_post, s2n_esd_qvars);;

let s2n_esd_atoms_inst =
  list_mk_comb(`s2n_es_atoms_gcc13_O2`,
    [`pc:num`; `conn:int64`; `eds':int32`; `async:int64`; `sec:int64`;
     `psk:int64`; `widx:int16`; `mode:int32`; `cv1:byte`; `sv1:byte`; `ap:num`;
     `scs:int64`; `maxed:int32`; `pv:byte`; `cs':int64`; `pdata:int64`;
     `psz:int32`; `pal:(byte)list`; `flg1:int32`; `config:int64`; `cb:int64`;
     `sm':int32`; `htype:int32`; `cov:byte`; `ctype:int32`; `fov:byte`;
     `ftype:int32`; `fflags:byte`; `prf:int32`; `hs12:num`; `fle':byte`;
     `s:armstate`]);;

let s2n_esd_concls =
  [list_mk_comb(`s2n_es_chr_contract_gcc13_O2`,
      [`pc:num`; `conn:int64`; `sec:int64`; `tlsb:int64`; s2n_esd_Wt;
       s2n_esd_Pt; s2n_esd_Qt]);
   list_mk_comb(`s2n_es_kept_gcc13_O2`, [`stackpointer:int64`; s2n_esd_Pt]);
   mk_forall(`r:int32`,
     list_mk_comb(`s2n_es_kept_gcc13_O2`,
       [`stackpointer:int64`; mk_comb(s2n_esd_Qt,`r:int32`)]));
   mk_forall(`r:int32`, mk_forall(`s:armstate`,
     mk_imp(mk_conj(list_mk_comb(s2n_esd_c_post,
                       s2n_esd_qvars @ [`r:int32`; `s:armstate`]),
                    `~bit 31 (r:int32)`),
            s2n_esd_atoms_inst)))];;

let s2n_esd_hyps =
  s2n_esd_data @
  [mk_comb(list_mk_comb(s2n_esd_c_stack, s2n_esd_wvars), s2n_esd_E0)] @
  s2n_esd_esfacts @ s2n_esd_xfacts @ [`av0:byte = word 34`] @ s2n_esd_eqs;;

let s2n_esd_mk_stmt c =
  list_mk_forall(s2n_esd_lvars, mk_imp(list_mk_conj s2n_esd_hyps, c));;

let S2N_ES_CHR_DISCHARGE_STMT =
  s2n_esd_mk_stmt (list_mk_conj s2n_esd_concls);;

(* ----------------------------------------------------------------------- *)
(* Arithmetic: the bytes of a number, of a number after writes             *)
(* (s2n_prch_splice_gcc13_O2), and the words of their values.              *)
(* ----------------------------------------------------------------------- *)

(* the l bytes of a number reduced to its low bytes *)
let S2N_ESD_MOD_DIV = prove
 (`!y n k m. k + m <= n
     ==> ((y MOD 2 EXP (8 * n)) DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m) =
         (y DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (8 * n) (8 * k + 8 * m) = 8 * k + 8 * m` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[]);;

let S2N_ESD_ELP_ELP = prove
 (`!x a n k m. k + m <= n
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 x a n) k m =
         s2n_elp_bytes_gcc13_O2 x (a + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_ESD_MOD_DIV] THEN
  REWRITE_TAC[DIV_DIV; LEFT_ADD_DISTRIB; EXP_ADD]);;

(* the bytes of a sum a + 2^(8s) * w from the byte s on are those of w *)
let S2N_ESD_HIGH1 = prove
 (`!a w s k m. a < 2 EXP (8 * s) /\ s <= k
     ==> s2n_elp_bytes_gcc13_O2 (a + 2 EXP (8 * s) * w) k m =
         s2n_elp_bytes_gcc13_O2 w (k - s) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `a DIV 2 EXP (8 * s) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a + 2 EXP (8 * s) * w) DIV 2 EXP (8 * s) = w`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH; ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `?j. k = s + j` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `k - s` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(s + j) - s = j`; LEFT_ADD_DISTRIB; EXP_ADD;
              GSYM DIV_DIV] THEN
  ASM_REWRITE_TAC[]);;

let S2N_ESD_HIGH2 = prove
 (`!a b r s l k m. a < 2 EXP (8 * s) /\ b < 2 EXP (8 * l) /\ s + l <= k
     ==> s2n_elp_bytes_gcc13_O2 (a + 2 EXP (8 * s) * (b + 2 EXP (8 * l) * r))
           k m =
         s2n_elp_bytes_gcc13_O2 r (k - s - l) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b + 2 EXP (8 * l) * r`; `s:num`; `k:num`; `m:num`]
         S2N_ESD_HIGH1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`b:num`; `r:num`; `l:num`; `k - s:num`; `m:num`]
         S2N_ESD_HIGH1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* the low bytes of a sum a + 2^(8s) * w, with a = a number mod 2^(8s) *)
let S2N_ESD_LOW1 = prove
 (`!c k0 s w k m. k + m <= s
     ==> s2n_elp_bytes_gcc13_O2
           ((c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) + 2 EXP (8 * s) * w) k m =
         s2n_elp_bytes_gcc13_O2 c (k0 + k) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) + 2 EXP (8 * s) * w) MOD
    2 EXP (8 * s) = s2n_elp_bytes_gcc13_O2 c k0 s`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_MULT_ADD] THEN
    REWRITE_TAC[MOD_MOD_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) +
                 2 EXP (8 * s) * w`; `s:num`; `k:num`; `m:num`]
         S2N_ESD_MOD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[GSYM s2n_elp_bytes_gcc13_O2] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC S2N_ESD_ELP_ELP THEN
  ASM_REWRITE_TAC[]);;

(* the four steps for the splice of a list of writes *)
let S2N_ESD_SPLICE_NIL = prove
 (`!c k0 n k m. k + m <= n - k0
     ==> s2n_elp_bytes_gcc13_O2 (s2n_prch_splice_gcc13_O2 c k0 n []) k m =
         s2n_elp_bytes_gcc13_O2 c (k0 + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2] THEN
  REWRITE_TAC[GSYM s2n_elp_bytes_gcc13_O2] THEN
  MATCH_MP_TAC S2N_ESD_ELP_ELP THEN ASM_REWRITE_TAC[]);;

let S2N_ESD_SPLICE_LOW = prove
 (`!c k0 n kw l v rest k m. k + m <= kw - k0
     ==> s2n_elp_bytes_gcc13_O2
           (s2n_prch_splice_gcc13_O2 c k0 n (CONS (kw,l,v) rest)) k m =
         s2n_elp_bytes_gcc13_O2 c (k0 + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  MATCH_MP_TAC S2N_ESD_LOW1 THEN ASM_REWRITE_TAC[]);;

let S2N_ESD_SPLICE_HIGH = prove
 (`!c k0 n kw l v rest k m. (kw - k0) + l <= k
     ==> s2n_elp_bytes_gcc13_O2
           (s2n_prch_splice_gcc13_O2 c k0 n (CONS (kw,l,v) rest)) k m =
         s2n_elp_bytes_gcc13_O2
           (s2n_prch_splice_gcc13_O2 c (kw + l) n rest) (k - (kw - k0) - l) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  MATCH_MP_TAC S2N_ESD_HIGH2 THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH]);;

let S2N_ESD_SPLICE_HIT = prove
 (`!c k0 n kw l v rest.
     s2n_elp_bytes_gcc13_O2
       (s2n_prch_splice_gcc13_O2 c k0 n (CONS (kw,l,v) rest)) (kw - k0) l =
     v MOD 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  MP_TAC(SPECL [`(c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (kw - k0))`;
    `v MOD 2 EXP (8 * l) + 2 EXP (8 * l) *
     s2n_prch_splice_gcc13_O2 c (kw + l) n rest`;
    `kw - k0:num`; `kw - k0:num`; `l:num`] S2N_ESD_HIGH1) THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH; LE_REFL; SUB_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN REWRITE_TAC[MOD_MOD_REFL]);;

(* a word is the word of its value mod 2^size *)
let s2n_esd_word_mod tys n dimth =
  prove(parse_term(Printf.sprintf "!x:%s. word(val x MOD 2 EXP %d) = x" tys n),
    GEN_TAC THEN
    SUBGOAL_THEN (parse_term(Printf.sprintf "val (x:%s) MOD 2 EXP %d = val x"
                              tys n)) SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC (parse_term(Printf.sprintf "x:%s" tys)) VAL_BOUND) THEN
      REWRITE_TAC[dimth];
      ALL_TAC] THEN
    REWRITE_TAC[WORD_VAL]);;

let S2N_ESD_WORD_MOD8 = s2n_esd_word_mod "byte" 8 DIMINDEX_8;;
let S2N_ESD_WORD_MOD16 = s2n_esd_word_mod "int16" 16 DIMINDEX_16;;
let S2N_ESD_WORD_MOD32 = s2n_esd_word_mod "int32" 32 DIMINDEX_32;;
let S2N_ESD_WORD_MOD64 = s2n_esd_word_mod "int64" 64 DIMINDEX_64;;

(* ----------------------------------------------------------------------- *)
(* Tactics for the parts of the proof.                                     *)
(* ----------------------------------------------------------------------- *)

let s2n_esd_subst_names =
  ["av0"; "eds'"; "async"; "widx"; "ap"; "scs"; "sm'"; "htype"; "cov"; "ctype";
   "fle'"; "wins1"; "wins2"; "wins3"; "wins4"; "wins5"; "wins6"; "wins7";
   "wins8"; "wins9"; "wins10"; "wins11"; "wins12"; "wins13"; "wins14";
   "flg1"; "res_a"; "pol"; "vmin"; "ccx"; "vact"; "res_v"; "cci"; "c0"];;

let S2N_ESD_SUBST_VARS =
  MAP_EVERY (fun nm -> TRY(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_var(lhs c) && fst(dest_var(lhs c)) = nm &&
       not(free_in (lhs c) (rhs c))
    then SUBST_ALL_TAC th else NO_TAC))) s2n_esd_subst_names;;

let S2N_ESD_ARITH =
  SUBGOAL_THEN `33 < val (word 34:byte)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

let S2N_ESD_SETUP =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_ESD_SUBST_VARS THEN S2N_ESD_ARITH;;

let S2N_ESD_CONTRA =
  FIRST_ASSUM(fun nth -> if is_neg(concl nth) then
    FIRST_ASSUM(fun th -> if concl th = rand(concl nth)
                          then CONTR_TAC(MP (NOT_ELIM nth) th) else NO_TAC)
    else NO_TAC);;

(* the facts of the statement of the callee about the stack, those of the    *)
(* function about its regions, with the ALL lists expanded                   *)
let S2N_ESD_UNFOLD =
  S2N_CHR_EXPAND_COPIES THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_es_apart_gcc13_O2;
                              s2n_es_chr_stack_gcc13_O2]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then STRIP_ASSUME_TAC th else NO_TAC)) THEN
  S2N_CHR_UNGUARD;;

let s2n_esd_esframe =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [SP; X19; X20; X29; X30] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)]`;;

let S2N_ESD_ES_KEEPS = s2n_chr_mk_keep_lemmas s2n_esd_esframe;;

(* kept: the start of the proof that Q r is kept, up to the facts of the     *)
(* postcondition for the case that r is not negative                         *)
let S2N_ESD_KEPT_Q_START =
  X_GEN_TAC `r:int32` THEN
  REWRITE_TAC[s2n_es_kept_gcc13_O2; s2n_es_chr_post_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  ASM_CASES_TAC `bit 31 (r:int32)` THENL
   [STRIP_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THENL [S2N_ESD_CONTRA; DISJ2_TAC];;

(* an atom of the goal at the state s' from the frame of the caller *)
let S2N_ESD_ES_ATOM =
  S2N_CHR_TP_ATOM_TAC2 S2N_ESD_ES_KEEPS s2n_esd_lvars s2n_esd_esframe;;

let S2N_ESD_SPLIT =
  REPEAT(FIRST [CONJ_TAC;
                W(fun (asl,w) -> if is_exists w then s2n_chr_witness_tac
                                 else NO_TAC);
                W(fun (asl,w) -> if is_imp w then
                                   DISCH_TAC THEN TRY S2N_CHR_UNGUARD
                                 else NO_TAC)]);;

let S2N_ESD_ES_ATOMS =
  TRY S2N_CHR_UNGUARD THEN S2N_ESD_SPLIT THEN S2N_ESD_ES_ATOM;;

(* K2: P is kept by the frame of s2n_establish_session *)
let S2N_ESD_KEPT_P_START =
  REWRITE_TAC[s2n_es_kept_gcc13_O2; s2n_es_chr_pre_gcc13_O2] THEN
  S2N_CHR_TP1_PRE THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_ESD_UNFOLD THEN S2N_CHR_KEPT_PREP;;

(* ----------------------------------------------------------------------- *)
(* The changes around the call keep Q r (S2N_ESD_KEPT_Q) and P             *)
(* (S2N_ESD_KEPT_P).                                                       *)
(* ----------------------------------------------------------------------- *)

let S2N_ESD_KEPT_Q = prove(s2n_esd_mk_stmt (el 2 s2n_esd_concls),
  S2N_ESD_SETUP THEN S2N_ESD_KEPT_Q_START THEN S2N_ESD_UNFOLD THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_prch_pieces_gcc13_O2]) THEN
  REWRITE_TAC[s2n_prch_pieces_gcc13_O2] THEN S2N_ESD_SPLIT THEN
  S2N_ESD_ES_ATOM);;


let S2N_ESD_KEPT_P = prove(s2n_esd_mk_stmt (el 1 s2n_esd_concls),
  S2N_ESD_SETUP THEN S2N_ESD_KEPT_P_START THEN
  (TRY S2N_CHR_UNGUARD THEN S2N_ESD_SPLIT THEN S2N_ESD_ES_ATOM));;

(* ----------------------------------------------------------------------- *)
(* The callee keeps the facts J (the cipher suites and the facts           *)
(* of P outside the connection): the frame of the theorem of               *)
(* s2n_client_hello_recv at the stack pointer esp - 96.                    *)
(* ----------------------------------------------------------------------- *)

(* the facts of the precondition about memory outside the connection that   *)
(* the postcondition has: the contents of the cipher suites and the facts   *)
(* of s2n_es_atoms_gcc13_O2 about the PSK, the configuration and the tables *)
let s2n_esd_suites_atom =
  let cands = filter (fun c ->
    is_forall c &&
    can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "s2n_sca_effv_gcc13_O2")) c &&
    not(can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "s2n_sca_kex_gcc13_O2")) c)) s2n_esd_atoms in
  match cands with [c] -> c | _ -> failwith "esd: suites atom";;

let s2n_esd_J_atoms = s2n_esd_suites_atom :: s2n_esd_extra;;

(* the frame of s2n_client_hello_recv at the stack pointer esp *)
let s2n_esd_e = `esp:int64`;;
let s2n_esd_chrframe =
  vsubst [`word_sub (esp:int64) (word 96)`, s2n_esd_spv] s2n_esd_frame;;

(* the statement of the lemma: the facts J are kept by the frame; its        *)
(* hypotheses are those of the lemma with the stack condition at e           *)
let s2n_esd_hyps_e =
  map (fun h -> if h = mk_comb(list_mk_comb(s2n_esd_c_stack, s2n_esd_wvars),
                               s2n_esd_E0)
                then mk_comb(list_mk_comb(s2n_esd_c_stack, s2n_esd_wvars),
                             s2n_esd_e)
                else h) s2n_esd_hyps;;

let s2n_esd_kept_j_stmt =
  list_mk_forall(s2n_esd_lvars @ [s2n_esd_e],
    mk_imp(list_mk_conj s2n_esd_hyps_e,
      list_mk_forall([`s:armstate`; `s':armstate`],
        mk_imp(mk_conj(list_mk_conj s2n_esd_J_atoms,
                       list_mk_comb(s2n_esd_chrframe,
                                    [`s:armstate`; `s':armstate`])),
               vsubst [`s':armstate`,`s:armstate`]
                 (list_mk_conj s2n_esd_J_atoms)))));;

let S2N_ESD_CHR_KEEPS = s2n_chr_mk_keep_lemmas s2n_esd_chrframe;;

let S2N_ESD_CHR_ATOM =
  S2N_CHR_TP_ATOM_TAC2 S2N_ESD_CHR_KEEPS (s2n_esd_lvars @ [s2n_esd_e])
    s2n_esd_chrframe;;

let S2N_ESD_KEPT_J_TAC =
  S2N_ESD_SETUP THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  S2N_ESD_UNFOLD THEN
  S2N_CHR_KEPT_PREP THEN
  TRY S2N_CHR_UNGUARD THEN S2N_ESD_SPLIT THEN S2N_ESD_CHR_ATOM;;

let S2N_ESD_KEPT_J = prove(s2n_esd_kept_j_stmt, S2N_ESD_KEPT_J_TAC);;

(* ----------------------------------------------------------------------- *)
(* Lemma A: the theorem of s2n_client_hello_recv at the stack              *)
(* pointer esp - 96 of the callee, from P, with J carried.                 *)
(* ----------------------------------------------------------------------- *)

(* ---- at the stack pointer esp - 96, with the facts J carried            *)

let s2n_esd_esp = `esp:int64`;;
let s2n_esd_sp96 = `word_sub (esp:int64) (word 96)`;;
let s2n_esd_vsp = vsubst [s2n_esd_sp96, `stackpointer:int64`];;
let s2n_esd_norm_conv = DEPTH_CONV(REWR_CONV s2n_esd_norm);;

(* the theorem of the callee at the stack pointer esp - 96, with the sums    *)
(* word_add (word_sub esp 96) 96 folded                                      *)
let s2n_esd_inst =
  let args = map (fun v -> if v = `stackpointer:int64` then s2n_esd_sp96
                           else v) s2n_esd_vars in
  CONV_RULE s2n_esd_norm_conv
    (SPECL args S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let (s2n_esd_i_ante, s2n_esd_i_ens) = dest_imp(concl s2n_esd_inst);;

let (s2n_esd_i_pre, s2n_esd_i_post, s2n_esd_i_frame) =
  match strip_comb s2n_esd_i_ens with
    (_,[_;p;q;c]) -> (p,q,c)
  | _ -> failwith "s2n_esd_i_ens";;

let s2n_esd_i_regs =
  fst(chop_list 8 (conjuncts(snd(dest_abs s2n_esd_i_pre))));;

(* the facts J: the cipher suites and the facts about the memory outside the *)
(* connection that the callee does not change                                *)
let s2n_esd_J = list_mk_conj s2n_esd_J_atoms;;

let s2n_esd_hyps_esp =
  map (fun h -> if h = mk_comb(list_mk_comb(s2n_esd_c_stack, s2n_esd_wvars),
                               s2n_esd_E0)
                then mk_comb(list_mk_comb(s2n_esd_c_stack, s2n_esd_wvars),
                             s2n_esd_esp)
                else h) s2n_esd_hyps;;

let s2n_esd_a_vars =
  s2n_esd_vars @ s2n_esd_xvars @ s2n_esd_pvars_es @ [s2n_esd_esp];;

let s2n_esd_a_pre =
  mk_abs(`s:armstate`, mk_conj(list_mk_conj s2n_esd_i_regs,
                               mk_comb(s2n_esd_Pt,`s:armstate`)));;

let s2n_esd_a_post =
  let (s,b) = dest_abs s2n_esd_i_post in
  mk_abs(s, mk_conj(b, vsubst [s,`s:armstate`] s2n_esd_J));;

let s2n_esd_a_stmt =
  list_mk_forall(s2n_esd_a_vars,
    mk_imp(list_mk_conj s2n_esd_hyps_esp,
      list_mk_comb(fst(strip_comb s2n_esd_ens),
        [`arm:armstate->armstate->bool`; s2n_esd_a_pre; s2n_esd_a_post;
         s2n_esd_i_frame])));;

let s2n_esd_Jabs = mk_abs(`s:armstate`, s2n_esd_J);;

let s2n_esd_a_pre_body =
  vsubst [`s:armstate`,`s:armstate`] (snd(dest_abs s2n_esd_i_pre));;

let S2N_ESD_A_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
                       MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if fst(strip_comb(concl th)) = s2n_esd_c_stack
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS(REWRITE_RULE[s2n_es_chr_stack_gcc13_O2] th))
    else NO_TAC) THEN
  MP_TAC s2n_esd_inst THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL (s2n_esd_lvars @ [s2n_esd_esp]) S2N_ESD_KEPT_J) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC (mk_abs(`s:armstate`,
                     mk_conj(s2n_esd_a_pre_body, s2n_esd_J))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
    REWRITE_TAC[s2n_es_chr_pre_gcc13_O2] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`arm:armstate->armstate->bool`;
    s2n_esd_i_pre; s2n_esd_i_post; s2n_esd_i_frame; s2n_esd_Jabs]
    ENSURES_FRAME_INVARIANT)) THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_ESD_A = prove(s2n_esd_a_stmt, S2N_ESD_A_TAC);;

(* ----------------------------------------------------------------------- *)
(* Lemma C: the postcondition of the callee and J give the                 *)
(* registers and Q of the result w0.                                       *)
(* ----------------------------------------------------------------------- *)

let s2n_esd_c_regs =
 `read PC s = (returnaddress:int64) /\ read SP s = (esp:int64) /\
  read X19 s = (x19_init:int64) /\ read X20 s = (x20_init:int64) /\
  read X29 s = (x29_init:int64)`;;

let s2n_esd_c_stmt =
  let q = list_mk_comb(s2n_esd_c_post,
            s2n_esd_qvars @ [`read W0 s:int32`; `s:armstate`]) in
  list_mk_forall(s2n_esd_a_vars,
    mk_imp(list_mk_conj s2n_esd_hyps_esp,
      mk_forall(`s:armstate`,
        mk_imp(snd(dest_abs s2n_esd_a_post), mk_conj(s2n_esd_c_regs, q)))));;


(* a negative result in X0 is negative in W0 *)
let S2N_ESD_W0_NEG = prove
 (`!s:armstate. read X0 s = word 4294967295 ==> bit 31 (read W0 s:int32)`,
  GEN_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
  REWRITE_TAC[]);;

let S2N_ESD_AV_LE = prove
 (`(val (word 34:byte) <= 33) <=> F`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the facts about the cipher suite chosen, the 104 bytes of the structure   *)
let S2N_ESD_SUITE_FIELD = prove
 (`!(a:int64) (N:num) (s:armstate).
     read (memory :> bytes(a,104)) s = N
     ==> read (memory :> bytes32(word_add a (word 96))) s =
         word(s2n_sca_field_gcc13_O2 N 96 4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `104`; `N:num`; `96`; `s:armstate`]
         S2N_CHR_F32) THEN
  ASM_REWRITE_TAC[S2N_CHR_SCA_ELP] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ESD_SUITE_TAC =
  FIRST_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("=",_), Comb(Const("SND",_),_)), _) -> REWRITE_TAC[th]
    | _ -> NO_TAC) THEN
  MATCH_MP_TAC S2N_ESD_SUITE_FIELD THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) then MATCH_MP_TAC th
                        else NO_TAC) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_ESD_QS =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         s2n_chr_witness_tac THEN REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ESD_SUITE_TAC]];;

let S2N_ESD_C_LEAF =
  STRIP_TAC THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST [DISJ1_TAC THEN MATCH_MP_TAC S2N_ESD_W0_NEG THEN
         FIRST_ASSUM ACCEPT_TAC;
         DISJ2_TAC THEN S2N_ESD_QS];;

let S2N_ESD_C_START =
  S2N_ESD_SETUP THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[s2n_es_chr_post_gcc13_O2] THEN
  STRIP_TAC THEN
  POP_ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC
    (rev (filter (fun th -> free_in `s:armstate` (concl th) ||
                            concl th = `33 < val (word 34:byte)`) ths))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_ESD_AV_LE]) THEN
  ABBREV_TAC (mk_eq(`c1b:num`, s2n_esd_c1b)) THEN
  ABBREV_TAC (mk_eq(`c2b:num`, s2n_esd_c2b)) THEN
  FIRST_X_ASSUM(fun th -> if is_cond(concl th) then MP_TAC th else NO_TAC) THEN
  REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_ESD_C = prove(s2n_esd_c_stmt,
  S2N_ESD_C_START THEN S2N_ESD_C_LEAF);;

(* ----------------------------------------------------------------------- *)
(* The contract: the callee from P, with the registers that the            *)
(* frame of the contract does not change.                                  *)
(* ----------------------------------------------------------------------- *)

let s2n_esd_ren_regs =
 [`ra:int64`,`returnaddress:int64`; `xc19:int64`,`x19_init:int64`;
  `xc20:int64`,`x20_init:int64`; `xc29:int64`,`x29_init:int64`];;
let s2n_esd_a_args = map (vsubst s2n_esd_ren_regs) s2n_esd_a_vars;;

(* the windows of the callee below the stack pointer, as offsets from the    *)
(* lowest address, which the frame tactic needs                              *)
let S2N_ESD_WS1 = prove
 (`word_sub (word_sub (e:int64) (word 96)) (word 4880) =
   word_sub e (word 4976) /\
   word_sub (e:int64) (word 96) = word_add (word_sub e (word 4976)) (word 4880)
   /\ word_add (word_sub (e:int64) (word 96)) (word 64) =
       word_add (word_sub e (word 4976)) (word 4944)`,
  CONV_TAC WORD_RULE);;

let s2n_esd_is_ensures th =
  (match strip_comb(concl th) with
     (Const("ensures",_),_) -> true | _ -> false);;

let s2n_esd_is_cthm th =
  let c = concl th in
  is_forall c &&
  type_of(fst(dest_forall c)) = `:armstate` &&
  (let b = snd(dest_forall c) in
   is_imp b && can (find_term (fun t -> t = `W0`)) (rand b));;

let S2N_ESD_CONTRACT_START =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_es_chr_contract_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MAP_EVERY X_GEN_TAC [`ra:int64`; `esp:int64`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun hall ->
    if not(is_conj(concl hall)) || length(conjuncts(concl hall)) < 100
    then NO_TAC else
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_PRESERVED_TAC "xc19" `X19` THEN
    ENSURES_PRESERVED_TAC "xc20" `X20` THEN
    ENSURES_PRESERVED_TAC "xc29" `X29` THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS hall));;

let S2N_ESD_CONTRACT_INST =
  MP_TAC(SPECL s2n_esd_a_args S2N_ESD_A) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
                 th)) THEN
  MP_TAC(SPECL s2n_esd_a_args S2N_ESD_C) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC;;

let S2N_ESD_CONTRACT_FIN =
  FIRST_ASSUM(fun hA ->
    if not(s2n_esd_is_ensures hA) then NO_TAC else
    let (_,[_;p;q;c]) = strip_comb(concl hA) in
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC c THEN
    CONJ_TAC THENL
     [REWRITE_TAC[S2N_ESD_WS1] THEN SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
    EXISTS_TAC p THEN EXISTS_TAC q THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> if s2n_esd_is_cthm th
                            then MP_TAC(SPEC `s:armstate` th)
                            else NO_TAC) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]);;

let S2N_ESD_CONTRACT = prove(s2n_esd_mk_stmt (el 0 s2n_esd_concls),
  S2N_ESD_CONTRACT_START THEN S2N_ESD_CONTRACT_INST THEN
  S2N_ESD_CONTRACT_FIN);;

(* ----------------------------------------------------------------------- *)
(* The facts s2n_es_atoms_gcc13_O2 from Q r: the fields of the             *)
(* connection from the pieces of its contents.                             *)
(* ----------------------------------------------------------------------- *)

(* ---- from the pieces that the postcondition of s2n_client_hello_recv   *)
(* ---- gives                                                             *)

let s2n_esd_inum t = Num.int_of_num(dest_numeral t);;

(* conversions on the arguments of the right side of an equation whose right *)
(* side is s2n_elp_bytes x k m                                               *)
let s2n_esd_on_k c = RAND_CONV(RATOR_CONV(RAND_CONV c));;
let s2n_esd_on_x c = RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV c)));;
let s2n_esd_on_splice_k0 c = RATOR_CONV(RATOR_CONV(RAND_CONV c));;

(* the value of s2n_elp_bytes x k m for a numeral k and m, where x is a      *)
(* number s2n_elp_bytes y a n or the splice of writes: a theorem             *)
(* s2n_elp_bytes x k m = ..., in terms of the original number                *)
let rec s2n_esd_elp_conv tm =
  let continue th =
    let r = rand(concl th) in
    (try TRANS th (s2n_esd_elp_conv r) with Failure _ -> th) in
  let discharge th = MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))) in
  match strip_comb tm with
    (Const("s2n_elp_bytes_gcc13_O2",_), [x;kt;mt]) ->
      let k = s2n_esd_inum kt and m = s2n_esd_inum mt in
      (match strip_comb x with
         (Const("s2n_elp_bytes_gcc13_O2",_), [y;at;nt]) ->
           let th = discharge(SPECL [y;at;nt;kt;mt] S2N_ESD_ELP_ELP) in
           continue(CONV_RULE(s2n_esd_on_k NUM_REDUCE_CONV) th)
       | (Const("s2n_prch_splice_gcc13_O2",_), [c;k0t;nt;ws]) ->
           let k0 = s2n_esd_inum k0t and n = s2n_esd_inum nt in
           (match ws with
              Const("NIL",_) ->
                let th = discharge(SPECL [c;k0t;nt;kt;mt] S2N_ESD_SPLICE_NIL)
                in
                continue(CONV_RULE(s2n_esd_on_k NUM_REDUCE_CONV) th)
            | Comb(Comb(Const("CONS",_), w), rest) ->
                let (kwt, lv) = dest_pair w in
                let (lt, vt) = dest_pair lv in
                let kw = s2n_esd_inum kwt and l = s2n_esd_inum lt in
                let args = [c;k0t;nt;kwt;lt;vt;rest;kt;mt] in
                if k + m <= kw - k0 then
                  let th = discharge(SPECL args S2N_ESD_SPLICE_LOW) in
                  continue(CONV_RULE(s2n_esd_on_k NUM_REDUCE_CONV) th)
                else if (kw - k0) + l <= k then
                  let th = discharge(SPECL args S2N_ESD_SPLICE_HIGH) in
                  let th = CONV_RULE(s2n_esd_on_k NUM_REDUCE_CONV) th in
                  let th = CONV_RULE(s2n_esd_on_x
                    (s2n_esd_on_splice_k0 NUM_REDUCE_CONV)) th in
                  continue th
                else if k = kw - k0 && m = l then
                  let th = SPECL [c;k0t;nt;kwt;lt;vt;rest] S2N_ESD_SPLICE_HIT
                  in
                  CONV_RULE(LAND_CONV(RATOR_CONV(RAND_CONV
                    NUM_REDUCE_CONV))) th
                else failwith "s2n_esd_elp_conv: the field overlaps a write"
            | _ -> failwith "s2n_esd_elp_conv: list")
       | _ -> failwith "s2n_esd_elp_conv: no step")
  | _ -> failwith "s2n_esd_elp_conv";;

(* the piece facts among the assumptions                                     *)
let s2n_esd_pieces asl =
  mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_), l), n) ->
        (match l with
           Comb(Comb(Const("read",_), Comb(Comb(Const(":>",_),
                Const("memory",_)), Comb(Const("bytes",_), p))), st) ->
             let (a,len) = dest_pair p in
             (match a with
                Comb(Comb(Const("word_add",_), _), Comb(Const("word",_), r0))
                  -> (th, a, s2n_esd_inum r0, s2n_esd_inum len, n, st)
              | _ -> failwith "piece")
         | _ -> failwith "piece")
    | _ -> failwith "piece") asl;;

(* the value of a field of the goal read (memory :> bytesN (conn + off)) s = *)
(* x from the piece of the connection that contains it                       *)
let S2N_ESD_FIELD_TAC =
  W(fun (asl,w) ->
    let l = lhand w in
    let st = rand l in
    let comp = rand(rator l) in
    let (kind, a, size) = (match rand comp with
        Comb(Const("bytes64",_), a) -> ("bytes64", a, 8)
      | Comb(Const("bytes32",_), a) -> ("bytes32", a, 4)
      | Comb(Const("bytes16",_), a) -> ("bytes16", a, 2)
      | Comb(Const("bytes8",_), a) -> ("bytes8", a, 1)
      | Comb(Const("bytes",_), p) ->
          let (a,n) = dest_pair p in ("bytes", a, s2n_esd_inum n)
      | _ -> failwith "S2N_ESD_FIELD_TAC: kind") in
    let (base, off) = (match a with
        Comb(Comb(Const("word_add",_), base), Comb(Const("word",_), ot)) ->
          (base, s2n_esd_inum ot)
      | _ -> failwith "S2N_ESD_FIELD_TAC: address") in
    let (pth, pa, r0, len, pn, _) =
      find (fun (_,pa,r0,len,_,_) ->
              rand(rator pa) = base &&
              r0 <= off && off + size <= r0 + len)
           (s2n_esd_pieces asl) in
    let k = off - r0 in
    let kt = mk_small_numeral k in
    let inst = (match kind with
        "bytes64" -> ISPECL [pa; mk_small_numeral len; pn; kt; st]
                       S2N_CHR_F64
      | "bytes32" -> ISPECL [pa; mk_small_numeral len; pn; kt; st]
                       S2N_CHR_F32
      | "bytes16" -> ISPECL [pa; mk_small_numeral len; pn; kt; st]
                       S2N_CHR_F16
      | "bytes8" -> ISPECL [pa; mk_small_numeral len; pn; kt; st]
                       S2N_CHR_F8
      | _ -> REWRITE_RULE[S2N_CHR_SCA_ELP](ISPECL [pa; mk_small_numeral len;
               pn; kt; mk_small_numeral size; st] S2N_CHR_SCA_READ_FIELD)) in
    let ant = lhand(concl inst) in
    let arith = EQT_ELIM(NUM_REDUCE_CONV(rand ant)) in
    let th = MP inst (CONJ pth arith) in
    (* the address *)
    let addr_conv c =
      if kind = "bytes" then
        LAND_CONV(RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV(LAND_CONV c)))))
      else LAND_CONV(RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV c)))) in
    let th = CONV_RULE(addr_conv(
      REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
      DEPTH_CONV NUM_ADD_CONV)) th in
    (* the value *)
    let rhs = rand(concl th) in
    let e = (if kind = "bytes" then rhs else rand rhs) in
    let eth = s2n_esd_elp_conv e in
    let th = if kind = "bytes" then CONV_RULE(RAND_CONV(REWR_CONV eth)) th
             else CONV_RULE(RAND_CONV(RAND_CONV(REWR_CONV eth))) th in
    ASSUME_TAC th);;

let S2N_ESD_ATOMS_START =
  S2N_ESD_SETUP THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_es_chr_post_gcc13_O2; s2n_es_atoms_gcc13_O2] THEN
  DISCH_THEN(fun th -> let (qs,nb) = CONJ_PAIR th in
                       MP_TAC(REWRITE_RULE[nb] qs)) THEN
  REWRITE_TAC[s2n_prch_pieces_gcc13_O2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `s2n_elp_bytes_gcc13_O2 ccp 4 900 = c1`
    then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `s2n_elp_bytes_gcc13_O2 ccp 912 3368 = c2`
    then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  POP_ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC
    (rev (filter (fun th ->
       let c = concl th in
       free_in `s:armstate` c || free_in `ccp:num` c ||
       free_in `prf:int32` c ||
       free_in `j:num` c)
       ths)));;

let S2N_ESD_PRF_TAC =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && free_in `prf:int32` c then
      FIRST_ASSUM(fun jth -> match concl jth with
          Comb(Comb(Const("<",_),(Var(_,_) as j)),
               Comb(Const("val",_),Var("ncs",_))) ->
            MP_TAC(SPEC j th) THEN
            ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC
        | _ -> NO_TAC)
    else NO_TAC);;

let S2N_ESD_ATOM_LEAF =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         S2N_ESD_PRF_TAC;
         S2N_ESD_FIELD_TAC THEN
         POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
         CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
         REWRITE_TAC[S2N_ESD_WORD_MOD8; S2N_ESD_WORD_MOD16;
                     S2N_ESD_WORD_MOD32; S2N_ESD_WORD_MOD64] THEN
         FIRST [REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
                FIRST_ASSUM(ACCEPT_TAC o SYM)]];;

let S2N_ESD_ATOMS = prove(s2n_esd_mk_stmt (el 3 s2n_esd_concls),
  S2N_ESD_ATOMS_START THEN REPEAT CONJ_TAC THEN S2N_ESD_ATOM_LEAF);;

(* ----------------------------------------------------------------------- *)
(* The discharge lemma.                                                    *)
(* ----------------------------------------------------------------------- *)

let S2N_ES_CHR_DISCHARGE =
  let parts = [S2N_ESD_CONTRACT; S2N_ESD_KEPT_P; S2N_ESD_KEPT_Q;
               S2N_ESD_ATOMS] in
  prove(S2N_ES_CHR_DISCHARGE_STMT,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    FIRST (map (fun part ->
      FIRST_ASSUM(fun hall -> ACCEPT_TAC(MP (SPECL s2n_esd_lvars part) hall)))
      parts));;
