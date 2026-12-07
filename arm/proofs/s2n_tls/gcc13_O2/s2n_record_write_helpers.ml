(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Helpers for the proofs of the users of the contract                     *)
(* s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_write_spec.ml: *)
(* the facts that a user takes from the contract hypothesis (the largest   *)
(* payload, the length 8 of the sequence number, the fields of the crypto  *)
(* parameters), the derivation that those fields are apart from the regions  *)
(* that the crypto parameters are apart from, and a conversion between the *)
(* low byte and the 32-bit word of the flags of the connection. All of them  *)
(* are lemmas and tactics without a theorem of a function.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* An address that is apart from address 0 is not NULL                     *)
let S2N_RWH_NONZERO = prove
 (`!(x:int64) n. 0 < n /\ nonoverlapping (x,n) (word 0,1) ==> ~(x = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[nonoverlapping_modulo; NOT_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[CONG_REFL] THEN
  ARITH_TAC);;

(* The low byte of the 32-bit word of flags of the connection              *)
let S2N_RWH_BYTES8_32 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* A field x of the crypto parameters at pp (the sequence number at sa, the  *)
(* IV at ivp, the AEAD context pointer at keyp + 8) is apart from y when pp  *)
(* is (the contained facts of the contract and a fact about pp and y are     *)
(* among the assumptions). Adds nonoverlapping x y.                          *)
let s2n_rwh_field_fact_gen pp x y =
  SUBGOAL_THEN
   (vsubst [x,`x:int64#num`; y,`y:int64#num`]
     `nonoverlapping (x:int64#num) (y:int64#num)`)
   ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC (mk_pair(pp,`s2n_crypto_parameters_size:num`)) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
             FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC];;

(* The same when the crypto parameters pointer is the variable p           *)
let s2n_rwh_field_fact = s2n_rwh_field_fact_gen `p:int64`;;

(* The facts that a user takes from the hypothesis th, of the form         *)
(* s2n_record_write_writev_contract2_gcc13_O2 ...: the conjuncts of the    *)
(* context (the first two are 0 < mx and mx < 2 EXP 16, and sl = 8), those *)
(* of the fields (the first three are the contained facts), and the call.  *)
let s2n_rwh_parts th =
  let ctxth,rest2 = CONJ_PAIR
    (REWRITE_RULE[s2n_record_write_writev_contract2_gcc13_O2] th) in
  let fieldsth,call = CONJ_PAIR rest2 in
  CONJUNCTS(REWRITE_RULE[s2n_record_write_writev_ctx2_gcc13_O2] ctxth),
  CONJUNCTS(REWRITE_RULE[s2n_record_write_writev_fields2_gcc13_O2] fieldsth),
  call;;

(* Assume 0 < mx, mx < 2 EXP 16 and the three contained facts, and put 8   *)
(* for the length sl of the sequence number everywhere. Returns the call.  *)
let s2n_rwh_assume th =
  let ctxparts,fparts,call = s2n_rwh_parts th in
  let sl8 = find (fun th -> concl th = `sl = 8`) ctxparts in
  MAP_EVERY ASSUME_TAC
   [el 0 ctxparts; el 1 ctxparts; el 0 fparts; el 1 fparts; el 2 fparts],
  SUBST_ALL_TAC sl8,
  call;;

(* The change of AWS-LC's region by two successive calls that work on the  *)
(* same AEAD context: a context change, composed                           *)
let S2N_RWH_AEAD_TRANS = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) m1 m2 m3 (x:int64).
     aead_frame aeadv blkv cipv ko m1 {x} {} {} m2 /\
     aead_frame aeadv blkv cipv ko m2 {x} {} {} m3
     ==> aead_frame aeadv blkv cipv ko m1 {x} {} {} m3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`aeadv:num->int64->(num#byte list)option`;
                 `blkv:num->int64->num option`; `cipv:num->int64->C option`;
                 `ko:num->K`; `m1:num`; `m2:num`; `m3:num`;
                 `{x:int64}`; `{}:int64->bool`; `{}:int64->bool`;
                 `{x:int64}`; `{}:int64->bool`; `{}:int64->bool`]
         AEAD_FRAME_TRANS) THEN
  ASM_REWRITE_TAC[UNION_IDEMPOT]);;

(* Prove aead_frame ... m0 {x} {} {} n from the assumptions that give it in  *)
(* steps m0, m1, ..., n (each step an assumption of that form, and the last  *)
(* step ending at n): follow the chain backwards from n                    *)
let rec s2n_rwh_aead_chain_tac (asl,w as g) =
  let _,args = strip_comb w in
  let m0 = el 4 args and n = el 8 args in
  if m0 = n then MATCH_ACCEPT_TAC AEAD_FRAME_REFL g else
  let (_,th) = find (fun (_,th) ->
    try let _,a = strip_comb(concl th) in
        length a = 9 && el 8 a = n && el 4 a <> n && el 5 a = el 5 args &&
        el 0 a = el 0 args
    with Failure _ -> false) asl in
  let _,a = strip_comb(concl th) in
  let y = el 4 a in
  if y = m0 then ACCEPT_TAC th g else
  (MATCH_MP_TAC(ISPECL [el 0 args; el 1 args; el 2 args; el 3 args; m0; y; n;
                        rand(rator(el 5 args))] S2N_RWH_AEAD_TRANS) THEN
   CONJ_TAC THENL [s2n_rwh_aead_chain_tac; ACCEPT_TAC th]) g;;

(* As s2n_rwh_assume, with all the facts of the fields (the contained ones   *)
(* and those that the fields are apart from each other and from p)           *)
let s2n_rwh_assume_all th =
  let ctxparts,fparts,call = s2n_rwh_parts th in
  let sl8 = find (fun th -> concl th = `sl = 8`) ctxparts in
  MAP_EVERY ASSUME_TAC ([el 0 ctxparts; el 1 ctxparts] @ fparts),
  SUBST_ALL_TAC sl8,
  call;;

(* ------------------------------------------------------------------------- *)
(* The pointers client and server of the connection (the 16 bytes at 576 of  *)
(* the record view, bytes 4 to 1752) are put back by a callee that restores  *)
(* the view. At the start the view cv1 fixes them (s2n_rwh_view_pointers     *)
(* cv1 cp spp, a fact about the ghosts only that no step loses); after a     *)
(* call that restores the view to cv1, the facts about the two pointers are  *)
(* recovered from it.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RWH_BYTES64_VAL = prove
 (`!(a:int64) (s:armstate).
     val(read (memory :> bytes64 a) s) = read (memory :> bytes(a,8)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes64; asword; through; read;
    READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `8`; `read memory (s:armstate)`]
              READ_BYTES_BOUND) THEN
  REWRITE_TAC[read; READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RWH_VIEW_FIELD = prove
 (`!(conn:int64) k (s:armstate).
     k + 8 <= 1748
     ==> val(read (memory :> bytes64(word_add conn (word(4 + k)))) s) =
         (read (memory :> bytes(word_add conn (word 4),1748)) s DIV
          2 EXP (8 * k)) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_RWH_BYTES64_VAL; READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (1748 - k) 8 = 8` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_add conn (word(4 + k)):int64 =
    word_add (word_add conn (word 4)) (word k)`
   SUBST1_TAC THENL [CONV_TAC WORD_RULE; REFL_TAC]);;

let s2n_rwh_view_pointers = new_definition
 `s2n_rwh_view_pointers (cv1:num) (cp:int64) (spp:int64) <=>
    val cp = (cv1 DIV 2 EXP (8 * 572)) MOD 2 EXP 64 /\
    val spp = (cv1 DIV 2 EXP (8 * 580)) MOD 2 EXP 64`;;

let S2N_RWH_VIEW_INST k =
  REWRITE_RULE[ARITH_RULE `4 + 572 = 576`; ARITH_RULE `4 + 580 = 584`;
               ARITH_RULE `572 + 8 <= 1748`; ARITH_RULE `580 + 8 <= 1748`]
   (SPECL [`conn:int64`; mk_small_numeral k; `s:armstate`]
          S2N_RWH_VIEW_FIELD);;

let S2N_RWH_VIEW_GHOST = prove
 (`!(conn:int64) cv1 cp spp (s:armstate).
     read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
     read (memory :> bytes64(word_add conn (word 576))) s = cp /\
     read (memory :> bytes64(word_add conn (word 584))) s = spp
     ==> s2n_rwh_view_pointers cv1 cp spp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_rwh_view_pointers] THEN
  CONJ_TAC THENL
   [MP_TAC(S2N_RWH_VIEW_INST 572) THEN ASM_REWRITE_TAC[];
    MP_TAC(S2N_RWH_VIEW_INST 580) THEN ASM_REWRITE_TAC[]]);;

let S2N_RWH_VIEW_BACK = prove
 (`!(conn:int64) cv1 cp spp (s:armstate).
     s2n_rwh_view_pointers cv1 cp spp /\
     read (memory :> bytes(word_add conn (word 4),1748)) s = cv1
     ==> read (memory :> bytes64(word_add conn (word 576))) s = cp /\
         read (memory :> bytes64(word_add conn (word 584))) s = spp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rwh_view_pointers] THEN
  STRIP_TAC THEN
  CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THENL
   [MP_TAC(S2N_RWH_VIEW_INST 572) THEN ASM_REWRITE_TAC[];
    MP_TAC(S2N_RWH_VIEW_INST 580) THEN ASM_REWRITE_TAC[]]);;

(* At the state s0: the view and the two pointers give the fact              *)
let s2n_rwh_view_ghost_tac =
  let view = `read (memory :> bytes(word_add conn (word 4),1748)) s0 = cv1`
  and b576 = `read (memory :> bytes64(word_add conn (word 576))) s0 = cp`
  and b584 = `read (memory :> bytes64(word_add conn (word 584))) s0 = spp` in
  W(fun (asl,w) ->
    let th t = snd(find (fun (_,th) -> concl th = t) asl) in
    ASSUME_TAC(MATCH_MP S2N_RWH_VIEW_GHOST
                (end_itlist CONJ [th view; th b576; th b584])));;

(* At the current state s (after a call that restores the view): the facts   *)
(* about the two pointers                                                    *)
let s2n_rwh_view_back_tac =
  W(fun (asl,w) ->
    let s = rand w in
    let view = vsubst [s,`s:armstate`]
      `read (memory :> bytes(word_add conn (word 4),1748)) s = cv1` in
    let th t = snd(find (fun (_,th) -> concl th = t) asl) in
    let vp = snd(find (fun (_,th) ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_rwh_view_pointers"
      with Failure _ -> false) asl) in
    STRIP_ASSUME_TAC(MATCH_MP S2N_RWH_VIEW_BACK (CONJ vp (th view))));;
