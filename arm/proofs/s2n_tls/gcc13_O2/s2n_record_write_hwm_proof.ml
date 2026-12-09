(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_record_write_writev_contract3_gcc13_O2 of                *)
(* s2n_record_write_hwm_spec.ml (the contract of s2n_record_writev with the  *)
(* high water mark of out on success) and its relation to the committed      *)
(* contract2 and to the theorem of s2n_record_writev:                        *)
(*                                                                           *)
(*  - S2N_RECORD_WRITE_CONTRACT3_CONTRACT2: contract3 implies contract2 for  *)
(*    the same parameters (a caller of contract2 can be given a contract3:   *)
(*    take the ghost ohwm to be the mark at the call and drop its clause);   *)
(*                                                                           *)
(*  - S2N_RECORD_WRITEV_CONTRACT3_DISCHARGED: the discharge of contract3     *)
(*    from the theorem of s2n_record_writev (s2n_record_writev_spec.ml), as  *)
(*    S2N_RECORD_WRITEV_CONTRACT2_DISCHARGED of                              *)
(*    s2n_contracts_discharged_writev.ml does for contract2, with the same   *)
(*    hypothesis (the context ctx2) and no other. The theorem has the mark   *)
(*    as a ghost ohwm (its precondition says that the mark is ohwm and its   *)
(*    postcondition that it is MAX ohwm (owc + the length of the record) on  *)
(*    success): the contract has the same ghost, and S2N_RWD3_RESULT is the  *)
(*    result lemma S2N_RWD_RESULT of the committed discharge with that       *)
(*    clause and with m' = m for the null cipher (the theorem says that the  *)
(*    region of AWS-LC is as it was), from which the clause (c = word(pc +   *)
(*    data_s2n_null_cipher) ==> aeadv m' actx = aeadv m actx) of contract3   *)
(*    follows. The tactics of s2n_contracts_discharged_writev.ml are reused  *)
(*    where they do not mention the mark (the hypotheses, the view, the      *)
(*    fields); the instance of the theorem, the post and the main tactic are *)
(*    the committed ones with the mark.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_hwm_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_writev.ml";;

(* ------------------------------------------------------------------------- *)
(* The result of the function as the theorem gives it (S2N_RWD_RESULT of    *)
(* the committed discharge) with the high water mark on success.             *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD3_RESULT = prove
 (`!conn tlsb ct null cfl cfg mfl ovr htype kk ip cp spp spv odata osize orc
    owc ohwm x offs seqp seq ivb actx a k m
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    ka kl r M.
     s2n_record_writev_result_gcc13_O2 conn tlsb ct null cfl cfg mfl ovr
       htype kk ip cp spp spv odata osize orc owc ohwm x offs seqp seq ivb
       actx a k m aeadv blkv cipv ko SEAL ka kl r M
     ==> r = word 0xffffffff \/
         r = word kk /\
         val owc +
         LENGTH(s2n_record_writev_record_gcc13_O2 null SEAL a k ivb seq spv
                 ct (SUB_LIST(offs,kk) x)) <= val osize /\
         read (bytes32(word_add conn
                (word s2n_connection__out__write_cursor))) M =
         word(val owc +
              LENGTH(s2n_record_writev_record_gcc13_O2 null SEAL a k ivb seq
                      spv ct (SUB_LIST(offs,kk) x))) /\
         read (bytes32(word_add conn
                (word s2n_connection__out__high_water_mark))) M =
         word(MAX (val ohwm)
                  (val owc +
                   LENGTH(s2n_record_writev_record_gcc13_O2 null SEAL a k ivb
                           seq spv ct (SUB_LIST(offs,kk) x)))) /\
         read (bytelist(word_add odata (word(val owc)),
                LENGTH(s2n_record_writev_record_gcc13_O2 null SEAL a k ivb
                        seq spv ct (SUB_LIST(offs,kk) x)))) M =
         s2n_record_writev_record_gcc13_O2 null SEAL a k ivb seq spv ct
          (SUB_LIST(offs,kk) x) /\
         read (bytes64(word_add conn (word s2n_connection__client))) M =
         cp /\
         read (bytes64(word_add conn (word s2n_connection__server))) M =
         spp /\
         read (bytelist(seqp,8)) M = tls_uint 8 (tls_num seq + 1) /\
         (?m'. read (bytes(ka,kl)) M = m' /\
               aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
               (~null ==> aeadv m' actx = SOME(a,k)) /\
               (null ==> m' = m))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_record_writev_result_gcc13_O2] THEN
  REPEAT(COND_CASES_TAC THENL
   [REWRITE_TAC[s2n_record_writev_failed_gcc13_O2] THEN
    DISCH_THEN(fun th -> DISJ1_TAC THEN ACCEPT_TAC(CONJUNCT1(CONJUNCT1 th)));
    ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[s2n_record_writev_written_gcc13_O2] THEN
    STRIP_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[AEAD_FRAME_REFL];
    DISCH_THEN(X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC) THENL
     [DISJ1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term
        (fun t -> t = `s2n_record_writev_failed_gcc13_O2`)) (concl th))) THEN
      REWRITE_TAC[s2n_record_writev_failed_gcc13_O2] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term
        (fun t -> t = `s2n_record_writev_written_gcc13_O2`)) (concl th))) THEN
      REWRITE_TAC[s2n_record_writev_written_gcc13_O2] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* contract3 implies contract2: for a state, the mark at the call is the     *)
(* ghost, and the postcondition of contract3 implies that of contract2.      *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD3_GHOST = prove
 (`!(f:armstate->int32) P Q (C:armstate->armstate->bool).
     (!a. ensures arm (\s. P s /\ f s = a) Q C) ==> ensures arm P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_RECORD_WRITE_CONTRACT3_CONTRACT2_STMT =
 `!f pc tga mmf slf tlsb ea el ev ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv tag
   ivp ivb keyp actx encf a k cv1 mx
   (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
   sa sl.
     s2n_record_write_writev_contract3_gcc13_O2 f pc tga mmf slf tlsb ea el
      ev ka kl aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip
      cp spp p cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx
      rcd nxt sa sl
     ==> s2n_record_write_writev_contract2_gcc13_O2 f pc tga mmf slf tlsb ea
      el ev ka kl aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv
      ip cp spp p cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1
      mx rcd nxt sa sl`;;

let S2N_RECORD_WRITE_CONTRACT3_CONTRACT2 = prove
 (S2N_RECORD_WRITE_CONTRACT3_CONTRACT2_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_record_write_writev_contract3_gcc13_O2;
              s2n_record_write_writev_contract2_gcc13_O2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                                         ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`iov:int64`; `idata:int64`; `x:byte list`; `offs:num`; `len:num`;
    `cfl:int32`; `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
    `sv:num`; `m:num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC
   `\s:armstate. read (memory :> bytes32(word_add conn
                   (word s2n_connection__out__high_water_mark))) s`
   S2N_RWD3_GHOST) THEN
  X_GEN_TAC `a:int32` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`iov:int64`; `idata:int64`; `x:byte list`; `offs:num`; `len:num`;
    `cfl:int32`; `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
    `a:int32`; `sv:num`; `m:num`; `returnaddress:int64`;
    `stackpointer:int64`] o
   check (fun th -> is_forall(concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
    MAP_EVERY EXISTS_TAC
     [rand(rator(rator(concl th))); rand(rator(concl th))] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN BETA_TAC THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `m':num` THEN
        ASM_REWRITE_TAC[]];
      ACCEPT_TAC th]));;

(* ------------------------------------------------------------------------- *)
(* The discharge of contract3 from the theorem of s2n_record_writev.         *)
(* ------------------------------------------------------------------------- *)

let S2N_RWD3_DISCHARGE_STMT =
 `!pc tga mmf slf tlsb ea el ev ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv
   tag ivp ivb keyp actx encf a k cv1 mx
   (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
   sa sl.
     s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
      flg cty fiv riv tag ivp ivb keyp encf a k mx rcd nxt sa sl
     ==> s2n_record_write_writev_contract3_gcc13_O2
          (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
          aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip cp
          spp p cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx
          rcd nxt sa sl`;;

(* The instance of the theorem for the variables of the goal, with the mark *)
(* ohwm of the contract                                                     *)
let s2n_rwd3_ct =
  SPECL
   [`conn:int64`; `ct:byte`; `iov:int64`; `idata:int64`; `x:byte list`;
    `offs:num`; `len:num`; `cfl:int32`; `cfg:int64`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `p:int64`; `odata:int64`; `osize:int32`;
    `orc:int32`; `owc:int32`; `ohwm:int32`;
    `read (memory :> bytes8(word_add conn
                (word s2n_connection__out__alloced))) s`;
    `cs:int64`; `ra:int64`; `c:int64`; `flg:int32`; `sa:int64`;
    `bytelist_of_num 8 sv`; `ivp:int64`; `ivb:byte list`; `keyp:int64`;
    `actx:int64`; `encf:int64`; `a:num`; `k:byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `slf:int64`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* The disjunction that the result of the theorem gives, with the mark *)
let s2n_rwd3_result_tac =
  FIRST_ASSUM(fun th0 ->
    if s2n_rwd_has_const "s2n_record_writev_result_gcc13_O2" th0 then
      MP_TAC(REWRITE_RULE[GSYM READ_COMPONENT_COMPOSE]
               (MATCH_MP S2N_RWD3_RESULT th0))
    else failwith "no");;

(* The conjuncts of the postcondition of the contract on success: the pc,   *)
(* the view, the room, the write cursor, the mark, the record, the sequence *)
(* number, and AWS-LC's region                                              *)
let s2n_rwd3_post_tac =
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    s2n_rwd_view_tac;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun th ->
      if (try rand(rator(concl th)) =
              `read (memory :> bytelist(sa:int64,8)) s'`
          with _ -> false)
      then MP_TAC(MATCH_MP S2N_RWD_SEQ_NXT th) else failwith "no") THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `m':num` THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("==>",_),a),b) when is_eq b && lhs b = `m':num` ->
          (fun (asl,w as g) ->
             let ath = snd(find (fun (_,t) -> concl t = a) asl) in
             REWRITE_TAC[MP th ath] g)
      | _ -> NO_TAC)];;

let s2n_rwd3_main_tac =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `sl = 8`)) THEN
  MP_TAC s2n_rwd3_ct THEN ANTS_TAC THENL [s2n_rwd_hyps_tac; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP ENSURES_FRAME_SUBSUMED
    (CONJ (ISPECL [`stackpointer:int64`; `tlsb:int64`; `conn:int64`;
                   `odata:int64`; `owc:int32`; `osize:int32`; `sa:int64`;
                   `ka:int64`; `kl:num`] S2N_RWD_FRAME_SUBSUMED) th))) THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL [s2n_rwd_pre_tac; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  s2n_rwd3_result_tac THEN s2n_rwd_cases_tac THEN s2n_rwd3_post_tac;;

let S2N_RECORD_WRITEV_CONTRACT3_DISCHARGED = prove
 (S2N_RWD3_DISCHARGE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_record_write_writev_contract3_gcc13_O2] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [s2n_rwd_fields_tac; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`iov:int64`; `idata:int64`; `x:byte list`; `offs:num`; `len:num`;
    `cfl:int32`; `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
    `ohwm:int32`; `sv:num`; `m:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  s2n_rwd_unfold_tac THEN s2n_rwd3_main_tac);;
