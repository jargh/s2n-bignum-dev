(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lemmas of the lift of s2n_finish_read to the invariant of the drivers *)
(* (s2n_hsl_finish_read2_spec.ml) that need no execution of the code.        *)
(*                                                                           *)
(* The transcript and the trace after a message: the transcript of the       *)
(* messages with one more appended, the hash states that the transcript      *)
(* update has absorbed it into, the count of the Finished messages and the   *)
(* ServerHello of the trace, which a message that is not a hello leaves as   *)
(* it was. The representation of the handshake hashes by the contexts the    *)
(* connection points to, and what the key schedule leaves of it (the hash    *)
(* states of the final region are those of the transcript with the message). *)
(*                                                                           *)
(* The predicate PA of the region of AWS-LC at the entry of the key schedule *)
(* contract: the observation of the objects is that of the entry region and  *)
(* the digest relations of the contexts other than those of the hash states  *)
(* hold as they did; it is closed under the digest frames of the transcript  *)
(* update and of the secrets update, and the relations compose from the      *)
(* entry region through the middle region to the final region.               *)
(*                                                                           *)
(* The invariant of the hashes (s2n_int_hashes) and of handshake.io          *)
(* (s2n_int_hio) after the message, the keyed MAC state of the initial       *)
(* crypto parameters across the call, the position of the message in the     *)
(* tables of the state machine of TLS 1.3 (the entry of the row is the       *)
(* ClientHello or the client's Finished and the message number advances by   *)
(* one), the fields of the connection at the final state, and the group of   *)
(* the negotiated curve as a static object of the image.                     *)
(*                                                                           *)
(* The definitions and lemmas have the prefixes s2n_hfr_ and S2N_HFR_.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_glue_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_abs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_recv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_fin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_agree.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_agr.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_advance_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_handlers.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__blob__allocated";
   "s2n_connection__handshake__io__blob__growable";
   "s2n_connection__handshake__io__alloced";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__hashes";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__mode"; "s2n_connection__negotiate_in_use";
   "s2n_connection__actual_protocol_version"; "s2n_connection__initial";
   "s2n_crypto_parameters__client_record_mac"; "data_s2n_evp_mds";
   "libs2n_size"; "libs2n_data"; "libs2n_data_size";
   "TLS_HANDSHAKE"; "CLIENT_HELLO"; "CLIENT_FINISHED"];;

(* ------------------------------------------------------------------------- *)
(* The view of the trace with the message appended, and the transcript       *)
(* of the messages with one more message.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_VIEW = prove
 (`!P cfg ss tr ri ro R rest S m st.
     tls_view_mid P cfg ss tr ri ro R rest S m st F /\
     (?st'. tls_srv_view P cfg ss (APPEND tr [EvMsg T m]) ri ro R rest S []
              st' T)
     ==> ?st''. tls_view_mid P cfg ss (APPEND tr [EvMsg T m]) ri ro R rest S
                  [] st'' F`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_view_mid; tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `R0a:byte list` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `st':tls_server_state`
      (X_CHOOSE_THEN `R0b:byte list`
        (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `st':tls_server_state` THEN EXISTS_TAC `R0b:byte list` THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[TLS_EV_RECV_MSGS_APPEND_RECV; TLS_ITLIST_APPEND_SNOC;
                     APPEND_NIL] THEN FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[TLS_ITEMS_APPEND_RECV] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HFR_HAS_HRR_APPEND = prove
 (`!(ms:(byte list)list) (m:byte list).
     ~(tls_hello_retry_request m)
     ==> (tls_has_hrr (APPEND ms [m]) <=> tls_has_hrr ms)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_has_hrr; LENGTH_APPEND; LENGTH; EL_APPEND] THEN
  ASM_CASES_TAC `1 < LENGTH(ms:(byte list)list)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(2 <= LENGTH(ms:(byte list)list) + SUC 0 <=> T) /\
                  (2 <= LENGTH ms <=> T)` ASSUME_TAC THENL
     [CONJ_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ASM_CASES_TAC `LENGTH(ms:(byte list)list) = 0` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `LENGTH(ms:(byte list)list) = 1` ASSUME_TAC THENL
       [ASM_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[EL; HD]]]]);;

let S2N_HFR_TRANSCRIPT_APPEND = prove
 (`!H ms (m:byte list).
     ~(tls_hello_retry_request m)
     ==> tls_transcript H (APPEND ms [m]) =
         APPEND (tls_transcript H ms) m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_transcript; GSYM tls_has_hrr] THEN
  ASM_SIMP_TAC[S2N_HFR_HAS_HRR_APPEND] THEN
  ASM_CASES_TAC `tls_has_hrr ms` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `tls_has_hrr ms` THEN
    LIST_CASES_NAMED_TAC `ms:(byte list)list` `x:byte list`
                         `ms':(byte list)list` THENL
     [REWRITE_TAC[tls_has_hrr; LENGTH; ARITH];
      DISCH_TAC THEN
      REWRITE_TAC[APPEND; HD; TL; ITLIST_APPEND; ITLIST; APPEND_NIL] THEN
      MP_TAC(ISPECL [`ms':(byte list)list`; `m:byte list`]
                    ITLIST_APPEND_ACC) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[APPEND_ASSOC]];
    REWRITE_TAC[ITLIST_APPEND; ITLIST; APPEND_NIL] THEN
    MP_TAC(ISPECL [`ms:(byte list)list`; `m:byte list`]
                  ITLIST_APPEND_ACC) THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let S2N_HFR_HASH_UPDATED = prove
 (`!(rq:num->byte) prf a.
     (prf = 4 \/ prf = 5) /\
     ALL (\a. ~(rq a = word 0) <=> a = prf) [1; 2; 3; 4; 5; 6; 7]
     ==> (s2n_conn_hash_updated_gcc13_O2 rq a <=> a = prf)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `4 <= prf /\ prf <= 5` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `prf = 4 \/ prf = 5`)) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(0 = prf) /\ ~(1 = prf) /\ ~(2 = prf) /\ ~(3 = prf) /\
                ~(6 = prf) /\ ~(7 = prf)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `4 <= prf` THEN UNDISCH_TAC `prf <= 5` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_conn_hash_updated_gcc13_O2] THEN
  SUBGOAL_THEN
   `a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7 \/
    7 < a` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   (map (fun _ ->
      FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[]) (1--8) @
    [SUBGOAL_THEN `~(a <= 6) /\ ~(a = 7) /\ ~(a = prf)` STRIP_ASSUME_TAC THENL
      [UNDISCH_TAC `7 < a` THEN UNDISCH_TAC `prf <= 5` THEN ARITH_TAC;
       ASM_REWRITE_TAC[]]]));;

let S2N_HFR_TRANSCRIPT_NIL = prove
 (`!H. tls_transcript H [] = []`,
  REWRITE_TAC[tls_transcript; LENGTH; ITLIST] THEN CONV_TAC NUM_REDUCE_CONV
    THEN
  REWRITE_TAC[]);;

let S2N_HFR_BSS = prove
 (`!P (rq:num->byte) (ms:(byte list)list) (m:byte list) prf.
     (prf = 4 \/ prf = 5) /\
     ALL (\a. ~(rq a = word 0) <=> a = prf) [1; 2; 3; 4; 5; 6; 7] /\
     ~(tls_hello_retry_request m)
     ==> s2n_hfr_bss1 rq
           (\a. if a = prf /\ ~(ms = []) then
                  s2n_absorbed (tls_p_H P a) ms [EvMsg T m] else [])
           m =
         (\a. if a = prf /\ ~(APPEND ms [m] = []) then
                s2n_absorbed (tls_p_H P a) (APPEND ms [m]) [] else [])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
    THEN
  REWRITE_TAC[FUN_EQ_THM; s2n_hfr_bss1] THEN X_GEN_TAC `a:num` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MP_TAC(SPECL [`rq:num->byte`; `prf:num`; `a:num`] S2N_HFR_HASH_UPDATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `(a:num) = (prf:num)` THENL
   [ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
    REWRITE_TAC[S2N_ABSORBED_NIL] THEN
    MP_TAC(SPECL [`(tls_p_H (P:tls_prims)) (prf:num)`; `ms:(byte list)list`;
      `m:byte list`]
      S2N_HFR_TRANSCRIPT_APPEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `ms:(byte list)list = []` THEN
    ASM_REWRITE_TAC[S2N_ABSORBED_RECV; S2N_HFR_TRANSCRIPT_NIL; APPEND];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The representation of the handshake hashes: the contexts of the hash      *)
(* states are those that the connection points to, and the final region      *)
(* of the key schedule still represents the hashes.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_HH_CTX = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx:num->int64) (bss:num->byte list) (wa:num) (wr:bool)
    (s:armstate) (a:num).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\ a <= 7
     ==> read (memory :> bytes64 (word_add hs
           (word (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s =
         ctx a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `a = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                  `mdr:num->int64->num->byte list->bool`; `m:num`;
                  `hs:int64`; `ctx:num->int64`; `bss:num->byte list`;
                  `wa:num`; `wr:bool`; `s:armstate`] S2N_HSL_HH_WS) THEN
    ASM_REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`; `m:num`;
                `hs:int64`; `ctx:num->int64`; `bss:num->byte list`;
                `wa:num`; `wr:bool`; `s:armstate`; `a:num`]
         S2N_HSL_HH_STATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN ASM_REWRITE_TAC[]);;

let S2N_HFR_HH_WS_READ = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx:num->int64) (bss:num->byte list) (wa:num) (wr:bool)
    (s:armstate).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> val(read (memory :> bytes32 (word_add hs (word (440 + 8)))) s) = wa /\
         (~(read (memory :> bytes8 (word_add hs (word (440 + 12)))) s =
            word 0) <=> wr)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`; `m:num`;
                `hs:int64`; `ctx:num->int64`; `bss:num->byte list`;
                `wa:num`; `wr:bool`; `s:armstate`] S2N_HSL_HH_WS) THEN
  ASM_REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN STRIP_TAC THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `wa MOD 2 EXP 32 = wa` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `wa <= 8` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `wr:bool` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_HFR_HH_CTX_CONG = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx:num->int64) (ctx':num->int64) (bss:num->byte list)
    (wa:num) (wr:bool) (s:armstate).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
     (!a. a <= 7 ==> ctx' a = ctx a)
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx' bss wa wr s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      ASSUME_TAC(REWRITE_RULE[ARITH_RULE
        (mk_eq(mk_comb(mk_comb(`(<=):num->num->bool`,mk_small_numeral
          k),`7`),`T`))]
        (SPEC (mk_small_numeral k) th))))
    (0--7) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th))) THEN
  UNDISCH_TAC `s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s`
    THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
    s2n_handshake_hashes_ctxs_gcc13_O2] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HFR_HH_INV = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx:num->int64) (bss:num->byte list) (wa:num) (wr:bool)
    (s:armstate).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs
           (\a. read (memory :> bytes64 (word_add hs
                  (word (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s)
           bss
           (val(read (memory :> bytes32 (word_add hs (word (440 + 8)))) s))
           (~(read (memory :> bytes8 (word_add hs (word (440 + 12)))) s =
              word 0)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_HFR_HH_WS_READ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`; `m:num`;
                `hs:int64`; `ctx:num->int64`;
                `(\a. read (memory :> bytes64 (word_add hs
                  (word (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s)
                 :num->int64`;
                `bss:num->byte list`; `wa:num`; `wr:bool`; `s:armstate`]
         S2N_HFR_HH_CTX_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`; `m:num`;
                `hs:int64`; `ctx:num->int64`; `bss:num->byte list`;
                `wa:num`; `wr:bool`; `s:armstate`; `a:num`] S2N_HFR_HH_CTX)
                  THEN
  ASM_REWRITE_TAC[]);;

let S2N_HFR_BSS_CF = prove
 (`!(bss:num->byte list) (alg:num).
     (alg = 4 \/ alg = 5) /\ bss 0 = []
     ==> (\a. if a = 0 then [] else bss a) = bss`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:num` THEN
  ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[]);;

let S2N_HFR_FIN_REPR = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (hs:int64) (ctx:num->int64) (cf:bool) (alg:num) (rq:num->byte)
    (bss0:num->byte list) (m:byte list) (wa:num) (wr:bool)
    (ka:int64) (kl:num) (s:armstate) (bss':num->byte list).
     (alg = 4 \/ alg = 5) /\ bss' 0 = [] /\
     s2n_hfr_bss1 rq bss0 m = bss' /\
     s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq bss0 m wa wr ka kl s
     ==> ?wa' wr'. s2n_handshake_hashes_gcc13_O2 pc mds mdr
           (read (memory :> bytes(ka,kl)) s) hs ctx bss' wa' wr' s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
    THEN
  MP_TAC(SPECL [`bss':num->byte list`; `alg:num`] S2N_HFR_BSS_CF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq bss0 m wa wr ka
    kl s` THEN
  REWRITE_TAC[s2n_hfr_fin_hashes] THEN
  ASM_REWRITE_TAC[COND_ID] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`if cf then EL alg s2n_hmac_hash_algs_gcc13_O2 else wa`;
    `if cf then F else wr`] THEN
  ASM_REWRITE_TAC[]);;

(* The predicate PA of the region of AWS-LC for the key schedule contract:  *)
(* the observation mo is that of the entry region mreg and the digest        *)
(* relations of the contexts other than those of the hash states and NULL    *)
(* hold as they did at mreg. *)

(* ------------------------------------------------------------------------- *)
(* The predicate PA of the region of AWS-LC for the key schedule contract.   *)
(* ------------------------------------------------------------------------- *)

let s2n_hfr_dm = new_definition
 `s2n_hfr_dm (mdr:num->int64->num->byte list->bool) (ctx:num->int64)
    (mreg:num) (m:num) <=>
    !q a bs. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) /\
             ~(q = word 0) /\ mdr mreg q a bs
             ==> mdr m q a bs`;;

let s2n_hfr_pa = new_definition
 `s2n_hfr_pa (mdr:num->int64->num->byte list->bool) (mo:num->K)
    (ctx:num->int64) (mreg:num) (m:num) <=>
    mo m = mo mreg /\ s2n_hfr_dm mdr ctx mreg m`;;

let S2N_HFR_PA_REFL = prove
 (`!mdr (mo:num->K) ctx mreg. s2n_hfr_pa mdr mo ctx mreg mreg`,
  REWRITE_TAC[s2n_hfr_pa; s2n_hfr_dm] THEN MESON_TAC[]);;

let S2N_HFR_MEM_CTX0 = prove
 (`!ctx:num->int64. MEM (ctx 0) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`,
  REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; MEM]);;

(* closure under the digest frame of the transcript update *)
let S2N_HFR_PA_TU = prove
 (`!mdr (ko:num->K) ctx mreg m1 m2.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1
       (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m2 /\
     s2n_hfr_pa mdr ko ctx mreg m1
     ==> s2n_hfr_pa mdr ko ctx mreg m2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; s2n_hfr_pa; s2n_hfr_dm] THEN
  MESON_TAC[]);;

(* closure under the frame of the secrets update (the workspace context) *)
let S2N_HFR_PA_SU = prove
 (`!mdr (ko:num->K) ctx mreg m1 m2.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 [ctx 0; word 0] m2 /\
     s2n_hfr_pa mdr ko ctx mreg m1
     ==> s2n_hfr_pa mdr ko ctx mreg m2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; s2n_hfr_pa; s2n_hfr_dm] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MEM; S2N_HFR_MEM_CTX0]);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the handshake hashes after the call.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_CTXS_CONG = prove
 (`!(ctx:num->int64) (ctx':num->int64).
     (!a. a <= 7 ==> ctx' a = ctx a)
     ==> s2n_handshake_hashes_ctxs_gcc13_O2 ctx' =
         s2n_handshake_hashes_ctxs_gcc13_O2 ctx`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      ASSUME_TAC(REWRITE_RULE[ARITH_RULE
        (mk_eq(mk_comb(mk_comb(`(<=):num->num->bool`,mk_small_numeral
          k),`7`),`T`))]
        (SPEC (mk_small_numeral k) th))))
    (0--7) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th))) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HFR_CTXS_LAMBDA = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool) (m:num)
    (hs:int64) (ctx:num->int64) (bss:num->byte list) (wa:num) (wr:bool)
    (s:armstate).
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> s2n_handshake_hashes_ctxs_gcc13_O2
           (\a. read (memory :> bytes64 (word_add hs
                  (word (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) s) =
         s2n_handshake_hashes_ctxs_gcc13_O2 ctx`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HFR_CTXS_CONG THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`; `m:num`;
                `hs:int64`; `ctx:num->int64`; `bss:num->byte list`;
                `wa:num`; `wr:bool`; `s:armstate`; `a:num`] S2N_HFR_HH_CTX)
                  THEN
  ASM_REWRITE_TAC[]);;

let hfr_bss0t = `(\a. if a = alg /\ ~(ms = [])
                  then s2n_absorbed (tls_p_H (P:tls_prims) a) ms [EvMsg T m]
                  else []):num->byte list`;;

let hfr_bss1t = `(\a. if a = alg /\ ~(APPEND ms [m:byte list] = [])
                  then s2n_absorbed (tls_p_H (P:tls_prims) a) (APPEND ms [m])
                    []
                  else []):num->byte list`;;

let S2N_HFR_INT_HASHES = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (ka:int64) (kl:num) (P:tls_prims) (conn:int64) (ms:(byte list)list)
    (m:byte list) (hs:int64) (ctx:num->int64) (cf:bool) (alg:num)
    (rq:num->byte) (wa:num) (wr:bool) (s:armstate).
     (alg = 4 \/ alg = 5) /\
     ~(tls_hello_retry_request m) /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__hashes))) s = hs /\
     ~(hs = word 0) /\
     read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
     s2n_evp_mds_gcc13_O2 mds /\
     tls_suite_prf (s2n_conn_suite conn s) = alg /\
     ALL (\a. read (memory :> bytes8 (word_add conn
            (word (s2n_connection__handshake__required_hash_algs + a)))) s =
              rq a) [1; 2; 3; 4; 5; 6; 7] /\
     ALL (\a. ~(rq a = word 0) <=> a = alg) [1; 2; 3; 4; 5; 6; 7] /\
     s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq
       (\a. if a = alg /\ ~(ms = []) then
              s2n_absorbed (tls_p_H P a) ms [EvMsg T m] else [])
       m wa wr ka kl s /\
     (let ini = read (memory :> bytes64 (word_add conn
                (word s2n_connection__initial))) s in
      ?ictx ikctx octx okctx mkey.
        s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P)
          (read (memory :> bytes(ka,kl)) s)
          (word_add ini (word s2n_crypto_parameters__client_record_mac))
          ictx ikctx octx okctx 0 mkey s /\
        ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
            [ictx; ikctx; octx; okctx])
     ==> s2n_int_hashes pc mds mdr ka kl P conn (APPEND ms [m]) [] s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`P:tls_prims`; `rq:num->byte`; `ms:(byte list)list`;
                `m:byte list`; `alg:num`] S2N_HFR_BSS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\a. if a = alg /\ ~(APPEND ms [m:byte list] = [])
         then s2n_absorbed (tls_p_H (P:tls_prims) a) (APPEND ms [m]) []
         else []) 0 = []` ASSUME_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `~(0 = alg)` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `alg = 4 \/ alg = 5` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
            `mdr:num->int64->num->byte list->bool`; `hs:int64`;
            `ctx:num->int64`; `cf:bool`; `alg:num`; `rq:num->byte`;
            hfr_bss0t; `m:byte list`; `wa:num`; `wr:bool`; `ka:int64`;
              `kl:num`;
            `s:armstate`; hfr_bss1t] S2N_HFR_FIN_REPR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wa':num` (X_CHOOSE_THEN `wr':bool` ASSUME_TAC))
    THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> t = `wa':num`)) (concl th)
    then ASSUME_TAC(MATCH_MP S2N_HFR_CTXS_LAMBDA th) else NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HFR_HH_INV o check (fun th ->
    can (find_term (fun t -> t = `wa':num`)) (concl th))) THEN
  REWRITE_TAC[s2n_int_hashes; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_rel_hash_fl] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> try fst(dest_const t) =
        "s2n_hmac_keyed_gcc13_O2" with _ -> false)) (concl th) then MP_TAC th
        else NO_TAC) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* handshake.io after the message is consumed.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_INT_HIO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (m:byte list) (s:armstate) (s':armstate).
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s /\
     (bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s) /\
      bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s)
      ==> bit 0 (read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__io__alloced))) s') /\
          bit 1 (read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__io__alloced))) s')) /\
     s2n_int_hio conn live h ms s /\ ~(tls_nfin ms = 2) /\
     LENGTH m <= val(read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s)
     ==> s2n_int_hio conn live h (APPEND ms [m]) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) &&
       can (find_term (fun t -> t = `s':armstate`)) (concl th) &&
       is_conj(lhand(concl th))
    then MP_TAC(MP th (CONJ (ASSUME `bit 0 (read (memory :> bytes8
            (word_add conn (word s2n_connection__handshake__io__alloced))) s)`)
                            (ASSUME `bit 1 (read (memory :> bytes8
            (word_add conn (word s2n_connection__handshake__io__alloced)))
              s)`)))
    else NO_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THENL
   [ASM_REWRITE_TAC[APPEND; HD; NOT_CONS_NIL];
    DISCH_TAC THEN ASM_SIMP_TAC[HD_APPEND]]);;

(* ------------------------------------------------------------------------- *)
(* The position of the message in the tables of the state machine of         *)
(* TLS 1.3: for the handshake types 35 and 51 the entry of the row at the    *)
(* message number that the client writes in a handshake record is the        *)
(* ClientHello or the client's Finished, and the number advances by one.     *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_ROW_CONV =
  let cs = Compute.bool_compset() in
  Compute.add_thms
   ([ITLIST; APPEND; MAP; LENGTH; FST; SND; ALL; MEM; HD; TL; EL; LET_END_DEF;
     NOT_CONS_NIL;
     tls13_handshake_gcc13_O2; tls13_handshake_row_gcc13_O2;
     tls13_handshake_types_gcc13_O2; tls13_sm_entry_gcc13_O2;
     tls13_sm_types_gcc13_O2; tls13_sm_record_type_gcc13_O2;
     tls13_sm_message_type_gcc13_O2; tls13_sm_writer_gcc13_O2;
     s2n_advance_message_next_gcc13_O2;
     s2n_advance_message_own_writer_gcc13_O2]) cs;
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  List.iter (fun t -> Compute.add_conv (t,1,NUM_RED_CONV) cs)
   [`SUC`; `ODD`; `EVEN`];
  Compute.add_conv (`(=):int32->int32->bool`,2,WORD_RED_CONV) cs;
  Compute.add_conv (`EL:num->A list->A`,2,EL_CONV) cs;
  Compute.add_conv (`REPLICATE:num->A->A list`,2,TLS13_TABLES_REPLICATE_CONV)
    cs;
  Compute.CBV_CONV cs;;

let S2N_HFR_ROW_CASE t =
  let tt = mk_small_numeral t in
  let len = S2N_HFR_ROW_CONV (mk_comb(`LENGTH:num list->num`,
              mk_comb(`tls13_handshake_gcc13_O2`,tt))) in
  let n = rhs(concl len) in
  let row = mk_comb(`tls13_handshake_row_gcc13_O2`,tt) in
  let el = mk_comb(mk_comb(`EL:num->num list->num`,`mn:num`),row) in
  let body = subst [tt,`t:num`; n,`n:num`; el,`e:num`]
   `mn < n
    ==> tls13_sm_writer_gcc13_O2 e = 67 /\
        tls13_sm_record_type_gcc13_O2 e = TLS_HANDSHAKE
        ==> (e = CLIENT_HELLO /\ tls13_sm_message_type_gcc13_O2 e = 1 \/
             e = CLIENT_FINISHED /\ tls13_sm_message_type_gcc13_O2 e = 20) /\
            mn + 1 < n /\
            s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn =
            mn + 1` in
  prove(mk_forall(`mn:num`,body),
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_HFR_ROW_CONV));;

let S2N_HFR_ROW_35 = S2N_HFR_ROW_CASE 35;;

let S2N_HFR_ROW_51 = S2N_HFR_ROW_CASE 51;;

let S2N_HFR_LEN_35 = S2N_HFR_ROW_CONV `LENGTH (tls13_handshake_gcc13_O2 35)`;;

let S2N_HFR_LEN_51 = S2N_HFR_ROW_CONV `LENGTH (tls13_handshake_gcc13_O2 51)`;;

let S2N_HFR_ROW = prove
 (`!t mn. (t = 35 \/ t = 51) /\
          mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
          tls13_sm_writer_gcc13_O2
            (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
          tls13_sm_record_type_gcc13_O2
            (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE
          ==> (EL mn (tls13_handshake_row_gcc13_O2 t) = CLIENT_HELLO /\
               tls13_sm_message_type_gcc13_O2
                 (EL mn (tls13_handshake_row_gcc13_O2 t)) = 1 \/
               EL mn (tls13_handshake_row_gcc13_O2 t) = CLIENT_FINISHED /\
               tls13_sm_message_type_gcc13_O2
                 (EL mn (tls13_handshake_row_gcc13_O2 t)) = 20) /\
              mn + 1 < LENGTH (tls13_handshake_gcc13_O2 t) /\
              s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn =
              mn + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `t = 35` then SUBST_ALL_TAC th
                            else NO_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_HFR_LEN_35]) THEN
    MP_TAC(SPEC `mn:num` S2N_HFR_ROW_35) THEN
    REWRITE_TAC[S2N_HFR_LEN_35] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> if concl th = `t = 51` then SUBST_ALL_TAC th
                            else NO_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_HFR_LEN_51]) THEN
    MP_TAC(SPEC `mn:num` S2N_HFR_ROW_51) THEN
    REWRITE_TAC[S2N_HFR_LEN_51] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A message that is not a hello leaves the ServerHello of the trace and     *)
(* its HelloRetryRequest state as they were, and the fields of the           *)
(* connection at the final state.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_NOT_HRR = prove
 (`!m:byte list. ~(m = []) /\ ~(HD m = tls_msg_server_hello)
                 ==> ~(tls_hello_retry_request m)`,
  GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TLS_HRR_HD) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HFR_SENT_SH_APPEND = prove
 (`!ms (m:byte list).
     ~(m = []) /\ ~(HD m = tls_msg_server_hello)
     ==> (tls_sent_sh (APPEND ms [m]) <=> tls_sent_sh ms)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_sent_sh; tls_ms_sh] THEN
  MP_TAC(ISPECL [`tls_dec_typed tls_msg_server_hello tls_get_server_hello`;
                 `ms:(byte list)list`; `m:byte list`]
         TLS_LAST_DEC_APPEND_NONE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let S2N_HFR_HRR_NOCOOKIE = prove
 (`!ms (m:byte list).
     ~(tls_hello_retry_request m) /\ tls_hrr_nocookie ms
     ==> tls_hrr_nocookie (APPEND ms [m])`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `tls_hrr_nocookie ms` THEN
  REWRITE_TAC[tls_hrr_nocookie] THEN
  MP_TAC(SPECL [`ms:(byte list)list`; `m:byte list`] S2N_HFR_HAS_HRR_APPEND)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `EL 1 (APPEND ms [m:byte list]) = EL 1 ms`
    (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[EL_APPEND] THEN
  SUBGOAL_THEN `1 < LENGTH(ms:(byte list)list)`
    (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `tls_has_hrr ms` THEN REWRITE_TAC[tls_has_hrr] THEN ARITH_TAC);;

let s2n_hfr_fields_stmt =
 `!(conn:int64) (tr:tls_ev list) (m:byte list) (s:armstate) (s':armstate).
     s2n_srv_fields_in conn tr s /\
     s2n_srv_fl_pos conn tr [EvMsg T m] s /\
     (let t = val(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s)
      and mn = val(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s) in
      ~(m = []) /\
      tls13_sm_writer_gcc13_O2 (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
      tls13_sm_record_type_gcc13_O2
        (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
      HD m = word(tls13_sm_message_type_gcc13_O2
                    (EL mn (tls13_handshake_row_gcc13_O2 t)))) /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__mode))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__mode))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__negotiate_in_use))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__negotiate_in_use))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__actual_protocol_version))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__actual_protocol_version))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s' =
     word(s2n_advance_message_next_gcc13_O2
            (read (memory :> bytes32 (word_add conn
              (word s2n_connection__handshake__state_machine))) s)
            (read (memory :> bytes32 (word_add conn
              (word s2n_connection__mode))) s)
            (val(read (memory :> bytes32 (word_add conn
              (word s2n_connection__handshake__handshake_type))) s))
            (val(read (memory :> bytes32 (word_add conn
              (word s2n_connection__handshake__message_number))) s)))
     ==> s2n_srv_fields_in conn (APPEND tr [EvMsg T m]) s' /\
         s2n_srv_pos_ok conn s'`;;

let S2N_HFR_FIELDS = prove(s2n_hfr_fields_stmt,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; s2n_srv_fl_pos; s2n_srv_fl_nc;
              s2n_srv_pos_ok; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ABBREV_TAC `sm0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s)` THEN
  ABBREV_TAC `t0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__handshake_type))) s)` THEN
  ABBREV_TAC `mn0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__message_number))) s)` THEN
  SUBGOAL_THEN `sm0 = 2` ASSUME_TAC THENL
   [ASM_CASES_TAC `sm0 = 2` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) &&
      can (find_term (fun t -> t = `s2n_rel_progress`)) (concl th))) THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL; s2n_rel_progress] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `sm0 = 2 ==> (t0 = 35 \/ t0 = 51) /\
        ~(tls13_handshake_gcc13_O2 t0 = []) /\ ODD (t0 DIV 2) /\
        ODD (t0 DIV 32) /\ mn0 < LENGTH (tls13_handshake_gcc13_O2 t0)`
    then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`t0:num`; `mn0:num`] S2N_HFR_ROW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th ->
      concl th = `t0 = 35 \/ t0 = 51`)) THEN
    REWRITE_TAC[S2N_HFR_LEN_35; S2N_HFR_LEN_51] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s):int32 =
                word 2` ASSUME_TAC THENL
   [MP_TAC(ISPEC `(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s):int32`
            WORD_VAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word (mn0 + 1):int32) = mn0 + 1` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `mn0 + 1 < LENGTH (tls13_handshake_gcc13_O2 t0)` THEN
    UNDISCH_TAC `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__message_number))) s' =
                word (mn0 + 1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(HD (m:byte list) = tls_msg_server_hello)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `HD (m:byte list)`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term (fun t -> t = `tls13_sm_message_type_gcc13_O2`))
          (concl th))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[tls_msg_server_hello] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV);
    ALL_TAC] THEN
  MP_TAC(SPEC `m:byte list` S2N_HFR_NOT_HRR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
  REWRITE_TAC[MP (SPECL [`tls_ev_msgs tr`; `m:byte list`]
                        S2N_HFR_SENT_SH_APPEND)
                 (CONJ (ASSUME `~(m:byte list = [])`)
                       (ASSUME `~(HD (m:byte list) = tls_msg_server_hello)`))]
                         THEN
  MP_TAC(SPECL [`tls_ev_msgs tr`; `m:byte list`] S2N_HFR_HRR_NOCOOKIE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(UNDISCH_TAC `mn0 + 1 < LENGTH (tls13_handshake_gcc13_O2 t0)` THEN
      UNDISCH_TAC `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` THEN
      ARITH_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term (fun t -> t = `s2n_rel_progress`)) (concl th))) THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL]);;

(* ------------------------------------------------------------------------- *)
(* The keyed MAC state of the initial crypto parameters across the call:     *)
(* its four contexts are none of the eight of the handshake hashes.          *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_B2_DM = prove
 (`!pc mds mdr H (m:num) (m':num) (ctx:num->int64) (st:int64) i1 i2 i3 i4
    (key:byte list) (s:armstate).
     s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st i1 i2 i3 i4 0 key s /\
     ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) /\
              ~(q = word 0)) [i1; i2; i3; i4] /\
     s2n_hfr_dm mdr ctx m m'
     ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m' st i1 i2 i3 i4 0 key s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_hash_state_gcc13_O2; s2n_hfr_dm; ALL] THEN
  REWRITE_TAC[NOT_CLAUSES; COND_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(mdr:num->int64->num->byte list->bool) m' i1 0 [] /\
    mdr m' i2 0 [] /\ mdr m' i3 0 [] /\ mdr m' i4 0 []`
   ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `r:bool` THEN ASM_REWRITE_TAC[]);;

let s2n_hfr_fpl_mac = new_definition
 `s2n_hfr_fpl_mac (ini:int64) : (int64#num)list = [word_add ini (word
   0),472]`;;

let S2N_HFR_B2_AGREE = prove
 (`!pc mds mdr H (m:num) (ini:int64) ictx ikctx octx okctx (key:byte list)
    (s:armstate) (s':armstate).
     s2n_agree (s2n_hfr_fpl_mac ini) s s'
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m (word_add ini (word 40))
            ictx ikctx octx okctx 0 key s' <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m (word_add ini (word 40))
            ictx ikctx octx okctx 0 key s)`,
  S2N_AGR_LEAF_TAC [s2n_hfr_fpl_mac]
    [s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
     s2n_hash_state_gcc13_O2; ALL] []);;

let S2N_HFR_B2_FULL = prove
 (`!pc mds mdr H (m:num) (m':num) (ctx:num->int64) (ini:int64) ictx ikctx
    octx okctx (key:byte list) (s:armstate) (s':armstate).
     s2n_hmac_keyed_gcc13_O2 pc mds mdr H m (word_add ini (word 40))
       ictx ikctx octx okctx 0 key s /\
     ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
         [ictx; ikctx; octx; okctx] /\
     s2n_agree (s2n_hfr_fpl_mac ini) s s' /\
     s2n_hfr_dm mdr ctx m m'
     ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m' (word_add ini (word 40))
           ictx ikctx octx okctx 0 key s' /\
         ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
             [ictx; ikctx; octx; okctx]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`;
                `H:num->byte list->byte list`; `m:num`; `ini:int64`;
                `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
                `key:byte list`; `s:armstate`; `s':armstate`]
         S2N_HFR_B2_AGREE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~(ictx:int64 = word 0) /\ ~(ikctx:int64 = word 0) /\
    ~(octx:int64 = word 0) /\ ~(okctx:int64 = word 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_hmac_keyed_gcc13_O2 pc mds mdr H m (word_add ini (word
     40))
       ictx ikctx octx okctx 0 key s` THEN
    REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                  `mdr:num->int64->num->byte list->bool`;
                  `H:num->byte list->byte list`; `m:num`; `m':num`;
                  `ctx:num->int64`; `word_add (ini:int64) (word 40)`;
                  `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
                  `key:byte list`; `s':armstate`] S2N_HFR_B2_DM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        UNDISCH_TAC `ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
         [ictx:int64; ikctx; octx; okctx]` THEN
        REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The count of the Finished messages after one more message.                *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_NFIN_APPEND = prove
 (`!(ms:(byte list)list) (m:byte list).
     tls_nfin (APPEND ms [m]) =
     tls_nfin ms + (if ~(m = []) /\ HD m = tls_msg_finished then 1 else 0)`,
  REWRITE_TAC[tls_nfin; FILTER_APPEND; LENGTH_APPEND; FILTER] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES]
    THEN TRY ARITH_TAC);;

let S2N_HFR_MSG_TYPES = prove
 (`~(word 1:byte = tls_msg_server_hello) /\ ~(word 1:byte = tls_msg_finished)
   /\
   ~(word 20:byte = tls_msg_server_hello) /\ word 20:byte = tls_msg_finished`,
  REWRITE_TAC[tls_msg_server_hello; tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The group of the negotiated curve is a static object of the image.        *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_CURVE_STATIC = prove
 (`!(pc:num) (conn:int64) (s:armstate) (p:int64).
     ~(p = word 0) /\ MEM p (s2n_pol_curve_list conn s) /\
     s2n_pol_static pc conn s
     ==> EX (contained (p,8)) [word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size]`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[s2n_pol_static] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(p:int64,8)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[MEM_APPEND; MEM_MAP] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    DISJ1_TAC THEN EXISTS_TAC `p:int64` THEN
    ASM_REWRITE_TAC[s2n_fp_blk; PAIR_EQ];
    REWRITE_TAC[SND; FST; ARITH_EQ] THEN ASM_REWRITE_TAC[]]);;

let S2N_HFR_STATIC_NOV = prove
 (`!(pc:num) (r:int64#num) (y:int64#num).
     EX (contained r) [word 0,4096; word pc,libs2n_size;
                       word(pc + libs2n_data),libs2n_data_size] /\
     nonoverlapping y (word 0,4096) /\ nonoverlapping y (word pc,libs2n_size)
       /\
     nonoverlapping y (word(pc + libs2n_data),libs2n_data_size)
     ==> nonoverlapping r y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `[word 0:int64,4096; word pc,libs2n_size;
               word(pc + libs2n_data),libs2n_data_size]` THEN
  ASM_REWRITE_TAC[ALL]);;

(* the keyed MAC state of the initial parameters across the call: the four
   contexts are none of the eight of the handshake hashes, so the digest
   relations of the other contexts carry them over to the final region *)

(* ------------------------------------------------------------------------- *)
(* Two lists of components changed one after the other, and the digest       *)
(* relations from the entry region through the middle region to the final    *)
(* region.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* two lists of components changed one after the other: the union *)
let S2N_HFR_MAYCHANGE_APPEND = prove
 (`!(l1:((armstate,A)component)list) l2.
     (MAYCHANGE l1 ,, MAYCHANGE l2) = MAYCHANGE (APPEND l1 l2)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  ASM_REWRITE_TAC[MAYCHANGE; APPEND; SEQ_ID; GSYM SEQ_ASSOC]);;

(* the digest relations of the contexts that are none of the eight of the
   hashes, from the region at the entry to the region in the middle and from
   there to the final region *)

let S2N_HFR_DM_COMPOSE = prove
 (`!mdr (ctx:num->int64) (m0:num) (mc:num) (m1:num).
     s2n_hfr_dm mdr ctx m0 mc /\
     (!q a bs. ~(q = word 0) /\ mdr mc q a bs ==> mdr m1 q a bs)
     ==> s2n_hfr_dm mdr ctx m0 m1`,
  REWRITE_TAC[s2n_hfr_dm] THEN MESON_TAC[]);;

let () =
  let ths = [S2N_HFR_VIEW; S2N_HFR_HAS_HRR_APPEND; S2N_HFR_TRANSCRIPT_APPEND;
    S2N_HFR_HASH_UPDATED; S2N_HFR_TRANSCRIPT_NIL; S2N_HFR_BSS; S2N_HFR_HH_CTX;
    S2N_HFR_HH_WS_READ; S2N_HFR_HH_CTX_CONG; S2N_HFR_HH_INV; S2N_HFR_BSS_CF;
    S2N_HFR_FIN_REPR; S2N_HFR_PA_REFL; S2N_HFR_MEM_CTX0; S2N_HFR_PA_TU;
    S2N_HFR_PA_SU; S2N_HFR_CTXS_CONG; S2N_HFR_CTXS_LAMBDA; S2N_HFR_INT_HASHES;
    S2N_HFR_INT_HIO; S2N_HFR_ROW_35; S2N_HFR_ROW_51; S2N_HFR_LEN_35;
    S2N_HFR_LEN_51; S2N_HFR_ROW; S2N_HFR_NOT_HRR; S2N_HFR_SENT_SH_APPEND;
    S2N_HFR_HRR_NOCOOKIE; S2N_HFR_FIELDS; S2N_HFR_B2_DM; S2N_HFR_B2_AGREE;
    S2N_HFR_NFIN_APPEND; S2N_HFR_MSG_TYPES; S2N_HFR_CURVE_STATIC;
    S2N_HFR_STATIC_NOV; S2N_HFR_B2_FULL; S2N_HFR_MAYCHANGE_APPEND;
    S2N_HFR_DM_COMPOSE] in
  if exists (fun th -> frees (concl th) <> []) ths
  then failwith "s2n_hsl_finish_read_parts: free variables";;
