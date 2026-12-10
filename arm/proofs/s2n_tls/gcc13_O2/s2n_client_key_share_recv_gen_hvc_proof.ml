(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv meets the generalized contract of the recv      *)
(* callbacks of s2n_extension_recv_gen_spec.ml with the verdict of the       *)
(* library on each share, in the instance of                                 *)
(* s2n_client_key_share_recv_gen_hvc_spec.ml: the proof of                   *)
(* s2n_client_key_share_recv_gen_kv_proof.ml (read it, its tactics are used  *)
(* here) for the theorem of the function with the verdict                    *)
(* (s2n_client_key_share_recv_hvc_spec.ml, an assumed spec here, and the     *)
(* only hypothesis of the result). Four changes:                             *)
(*  - the theorem of the function is instantiated with the three new         *)
(*    parameters (ptv, ssz, V); its contracts of AWS-LC with the verdict are *)
(*    hypotheses of the instance, like the generic ones;                     *)
(*  - the facts about the curves of the preferences (the NID is one of the   *)
(*    four of the image, ssz of it is the size byte, and V is the verdict of *)
(*    the library for the curve of the entry) are conjuncts of the           *)
(*    environment hypothesis, which give the new conjuncts of the            *)
(*    precondition of the theorem;                                           *)
(*  - in the outcome of success the verdicts of the library on the entries   *)
(*    are those of the model, vc = MAP (\(g,k). V g k) ks: a conjunct of the *)
(*    postcondition of the theorem;                                          *)
(*  - when there are no KEM entries (nk = 0), the three KEM blobs and the    *)
(*    KEM key slot are unchanged: a conjunct of the postcondition of the     *)
(*    theorem, which is the clause of the contract (the blobs are zero at    *)
(*    the entry, and the clause of the theorem gives zero at the exit).      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_hvc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_kv_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The structures reached through the configuration: the facts of the ECC    *)
(* curves are those of the environment hypothesis (the conjuncts that the    *)
(* theorem of the function has in addition are accepted as they are).        *)
(* ------------------------------------------------------------------------- *)

(* ASM_ARITH_TAC only for the goals that are inequalities of numbers: with  *)
(* the 110 assumptions it takes minutes on the other goals.                  *)

let S2N_HVCG_ARITH_TAC : tactic = fun (asl,w) ->
  if (try ignore(dest_binary "<=" w); true with Failure _ -> false) ||
     (try ignore(dest_binary "<" w); true with Failure _ -> false)
  then ASM_ARITH_TAC (asl,w) else failwith "S2N_HVCG_ARITH_TAC";;

let S2N_HVCG_ENV_TAC =
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word pc:int64,libs2n_size))
     [(conn:int64),s2n_connection_size;
      word_sub (stackpointer:int64) (word 3600),3600;
      (tlsb:int64),libs2n_tls_size; (stuffer:int64),40; (ka:int64),kl]`
   ASSUME_TAC THENL [S2N_CKSGK_NONOV_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size))
     [(conn:int64),s2n_connection_size;
      word_sub (stackpointer:int64) (word 3600),3600;
      (tlsb:int64),libs2n_tls_size; (stuffer:int64),40; (ka:int64),kl]`
   ASSUME_TAC THENL [S2N_CKSGK_NONOV_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (xa:int64,xl))
     [(conn:int64),s2n_connection_size;
      word_sub (stackpointer:int64) (word 3600),3600;
      (tlsb:int64),libs2n_tls_size; (stuffer:int64),40; (ka:int64),kl]`
   ASSUME_TAC THENL [S2N_CKSGK_NONOV_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ERGA_ALLREG_TAC;
             S2N_CKSGK_NONOV_TAC;
             (S2N_HVCG_ARITH_TAC THEN NO_TAC); (DISJ1_TAC THEN REFL_TAC);
             (REWRITE_TAC[] THEN NO_TAC);
             (MATCH_MP_TAC S2N_CKSGK_HEAP_ZERO THEN
              ASM_REWRITE_TAC[] THEN NO_TAC)]) THEN
  (* the structures reached through the configuration *)
  DISCH_TAC THEN
  S2N_CKSGK_ENV_FACT_TAC `~((config:int64) = word 0)` THEN
  S2N_CKSGK_APART_FACT_TAC `(config:int64,s2n_config_size)` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  (* the policy, the KEM groups and the ECC curves *)
  DISCH_TAC THEN
  S2N_CKSGK_ENV_FACT_TAC
   `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0)` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_CKSGK_APART_TAC;
    S2N_CKSGK_APART_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    S2N_CKSGK_INST_TAC `j:num` "kg" THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; S2N_CKSGK_APART_TAC; S2N_CKSGK_APART_TAC;
      DISCH_TAC THEN
      S2N_CKSGK_ENV_FACT_TAC
       `~((kcv:num->int64) j = word 0) /\ ~((kkm:num->int64) j = word 0)` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; S2N_CKSGK_APART_TAC; S2N_CKSGK_APART_TAC]];
    DISCH_TAC THEN
    S2N_CKSGK_ENV_FACT_TAC `~((ep:int64) = word 0)` THEN
    REPEAT CONJ_TAC THENL
     [S2N_CKSGK_APART_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      S2N_CKSGK_INST_TAC `j:num` "cp" THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; S2N_CKSGK_APART_TAC; S2N_CKSGK_APART_TAC];
      (* the sizes of the curves of the preferences and the verdicts *)
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]];;

(* The theorem of the function, at the state of the contract.                *)

let S2N_HVCG_INSTANCE0_TAC =
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `ep:int64`; `kp:int64`; `nc:num`;
    `carr:int64`; `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
    `cnid:num->int32`; `cslot:num->int64`; `nk:num`; `garr:int64`;
    `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`; `kkm:num->int64`;
    `knid:num->int32`; `kfirst:num->byte`; `kcs:num->byte`; `kcnid:num->int32`;
    `kpk:num->int16`; `kslot:num->int64`; `cc0:int64`; `word 0:int64`;
    `ck0:int64`; `ckm0:int64`; `ckc0:int64`; `0`; `0`; `0`; `word 0:int64`;
    `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`; `htype:int32`;
    `sm:int32`; `eds:int32`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `l:byte list`; `m:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`; `fm:int64`;
    `ff:int64`; `pnf:int64`; `stf:int64`; `s1f:int64`; `cnf:int64`;
    `pif:int64`; `scf:int64`; `pgf:int64`; `cff:int64`; `pff:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`; `pt:num->byte list->byte
    list`; `ptv:num->byte list->bool`; `ssz:num->num`;
    `V:int16->byte list->bool`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`]
   S2N_CLIENT_KEY_SHARE_RECV_HVC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The facts that are assumptions are accepted; the room of the stack of     *)
(* the theorem (3600 bytes) follows from that of the contract (65536) with   *)
(* that fact only (ASM_ARITH_TAC with the 110 assumptions takes very long).  *)

let S2N_HVCG_INSTANCE_TAC =
  S2N_HVCG_INSTANCE0_TAC THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(W(fun (asl,w) ->
      if w = `3600 <= val(stackpointer:int64)`
      then FIRST_ASSUM(fun th ->
             if concl th = `65536 <= val(stackpointer:int64)`
             then MP_TAC th THEN ARITH_TAC else NO_TAC)
      else NO_TAC));
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The postcondition: the outcomes of the theorem give those of the          *)
(* contract; the success has the verdicts of the model as a conjunct.        *)
(* ------------------------------------------------------------------------- *)

(* The KEM blobs (72 bytes from 784) and the KEM key slot (8 bytes from 864) *)
(* of the connection at the exit, from their reads, when the theorem says    *)
(* that they are zero (as they are at the entry).                            *)

let S2N_HVCG_BLOB24 = prove
 (`!(conn:int64) k (s:armstate).
     k + 24 <= 4280
     ==> read (memory :> bytes(word_add conn (word k),24)) s =
         s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(conn,4280)) s) k 24`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`;
                 `read (memory :> bytes(conn:int64,4280)) (s:armstate)`;
                 `k:num`; `24`; `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

let S2N_HVCG_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_elp_bytes_gcc13_O2 y p (k + m) =
     s2n_elp_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_elp_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_HVCG_BLOBS72 = prove
 (`!x:num.
     s2n_elp_bytes_gcc13_O2 x 784 24 = 0 /\
     s2n_elp_bytes_gcc13_O2 x 808 24 = 0 /\
     s2n_elp_bytes_gcc13_O2 x 832 24 = 0
     ==> s2n_elp_bytes_gcc13_O2 x 784 72 = 0`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `784`; `24`; `48`] S2N_HVCG_BYTES_SPLIT) THEN
  MP_TAC(SPECL [`x:num`; `808`; `24`; `24`] S2N_HVCG_BYTES_SPLIT) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[MULT_CLAUSES]);;

let S2N_HVCG_B24_TAC k =
  MP_TAC(SPECL [`conn:int64`; k; `s:armstate`] S2N_HVCG_BLOB24) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[];;

let S2N_HVCG_BLOBS_LEMMA = prove
 (`!(conn:int64) (cc:num) (s:armstate) (cb1:num) (cb2:num) (cb3:num)
    (kce:int64).
     cb1 = 0 /\ cb2 = 0 /\ cb3 = 0 /\ kce = word 0 /\
     read (memory :> bytes(word_add conn (word 784),24)) s = cb1 /\
     read (memory :> bytes(word_add conn (word 808),24)) s = cb2 /\
     read (memory :> bytes(word_add conn (word 832),24)) s = cb3 /\
     read (memory :> bytes64(word_add conn (word 864))) s = kce /\
     s2n_elp_bytes_gcc13_O2 cc 784 24 = 0 /\
     s2n_elp_bytes_gcc13_O2 cc 808 24 = 0 /\
     s2n_elp_bytes_gcc13_O2 cc 832 24 = 0 /\
     s2n_elp_bytes_gcc13_O2 cc 864 8 = 0
     ==> s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(conn,4280)) s) 784 72 =
         s2n_elp_bytes_gcc13_O2 cc 784 72 /\
         s2n_elp_bytes_gcc13_O2 (read (memory :> bytes(conn,4280)) s) 864 8 =
         s2n_elp_bytes_gcc13_O2 cc 864 8`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 cc 784 72 = 0` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_HVCG_BLOBS72 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HVCG_BLOBS72 THEN REPEAT CONJ_TAC THENL
     [S2N_HVCG_B24_TAC `784`; S2N_HVCG_B24_TAC `808`;
      S2N_HVCG_B24_TAC `832`];
    MP_TAC(ISPECL [`conn:int64`; `864`; `kce:int64`; `s:armstate`]
                  S2N_CKSGK_FIELD8) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[VAL_WORD_0]]);;

(* The clause nk = 0 ==> the blobs and the slot are kept: from the clause of *)
(* the theorem (the blobs and the slot read as zero) and the zero blobs at   *)
(* the entry.                                                                *)

let S2N_HVCG_BLOBS_TAC =
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `(nk:num) = 0` &&
       can (find_term (fun t -> t = `kce:int64`)) (concl th)
    then MP_TAC th else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_HVCG_BLOBS_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`cb1:num`; `cb2:num`; `cb3:num`; `kce:int64`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HVCG_FIELDS_TAC hrr k3 =
  EXISTS_TAC `ks:(int16#byte list)list` THEN EXISTS_TAC `vc:bool list` THEN
  EXISTS_TAC `vk:bool list` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_cksg_fields_gcc13_O2] THEN REPEAT CONJ_TAC THEN
    S2N_CKSGK_F8_TAC;
    CONJ_TAC THENL
     [hrr; CONJ_TAC THENL
            [k3;
             FIRST_X_ASSUM(MP_TAC o check (fun th ->
               is_neg(concl th) &&
               can (find_term (fun t ->
                 t = `LENGTH(ks:(int16#byte list)list) = 1`)) (concl th))) THEN
             CONV_TAC TAUT]]];;

let S2N_HVCG_OK_TAC hrr k3 =
  STRIP_TAC THEN
  DISJ1_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_ERGA_W0] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV;
    EXISTS_TAC `read (memory :> bytes(conn:int64,4280)) s` THEN CONJ_TAC THENL
     [REFL_TAC;
      CONJ_TAC THENL
       [REWRITE_TAC[s2n_cksg_det_gcc13_O2] THEN ASM_REWRITE_TAC[];
        CONJ_TAC THENL
         [MATCH_MP_TAC S2N_CKSGK_KEEPS THEN ASM_REWRITE_TAC[];
          CONJ_TAC THENL
           [S2N_CKSGK_KEYS_TAC;
            CONJ_TAC THENL
             [S2N_HVCG_BLOBS_TAC; S2N_HVCG_FIELDS_TAC hrr k3]]]]]];;

let S2N_HVCG_POST_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  (* the resource facts of the theorem: the keeping form and the blocks *)
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("MEM",_),_),_)),_) -> NO_TAC
    | _ ->
      if can (term_match [] `s2n_ks_recv_kex_gcc13_O2
            (kv:num->int64->kex_obj option) (ko:num->K) (m:num) (ce0:int64)
            (kce0:int64) (m':num) (ce:int64) (kce:int64)`) (concl th)
      then ASSUME_TAC(last(CONJUNCTS(REWRITE_RULE
                         [s2n_ks_recv_kex_gcc13_O2] th)))
      else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `s2n_ks_recv_heap_gcc13_O2
          (live:H->(int64#num)list) (h:H) (bl:(int64#num)list)
          (b1:num) (b2:num) (b3:num)`) (concl th)
    then ASSUME_TAC(CONJUNCT1(REWRITE_RULE[s2n_ks_recv_heap_gcc13_O2] th))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m':num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]]] THEN
  (* the errors that the data and the configuration determine *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL_TAC; ALL_TAC] THEN
  (* the data parse: the shares exist *)
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?(ks:(int16#byte list)list) (r:byte list).
      s2n_get_key_shares_gcc13_O2 l = SOME(ks,r)` MP_TAC THENL
   [MP_TAC(ISPEC `s2n_get_key_shares_gcc13_O2 l` (cases "option")) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> t = `s2n_get_key_shares_gcc13_O2`)) (concl th)
    then MP_TAC(SPECL [`ks:(int16#byte list)list`; `r:byte list`] th)
    else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> t = `s2n_key_share_curve_gcc13_O2`)) (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th)
    else NO_TAC) THEN
  (* the failures after the parse, and the successes *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL2_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_HVCG_OK_TAC S2N_CKSGK_NOHRR_TAC
                              S2N_CKSGK_K3_KEPT_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [S2N_CKSGK_FAIL2_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th)))
    THEN
  COND_CASES_TAC THENL
   [S2N_CKSGK_FAIL2_TAC; S2N_HVCG_OK_TAC S2N_CKSGK_HRR_TAC
                    S2N_CKSGK_K3_HRR_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_GEN_HVC_GCC13_O2 = prove
 (S2N_CLIENT_KEY_SHARE_RECV_GEN_HVC_GCC13_O2_STMT,
  S2N_CKSGK_START_TAC THEN
  S2N_HVCG_INSTANCE_TAC THENL
   [S2N_CKSGK_NONOV_TAC; S2N_CKSGK_NONOV_TAC; S2N_CKSGK_NONOV_TAC;
    S2N_CKSGK_REGIONS_TAC; S2N_HVCG_ENV_TAC;
    S2N_CKSGK_FRAME_TAC THENL
     [S2N_CKSGK_PRE_TAC; S2N_HVCG_POST_TAC; FIRST_ASSUM ACCEPT_TAC]]);;
