(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the outcome in which the     *)
(* record is complete and the call succeeds (S2N_RRT_RDOK of                 *)
(* s2n_rrt_outcomes_spec.ml).                                                *)
(*                                                                           *)
(* The callee has read the m bytes that complete the record (5 bytes of      *)
(* header and a fragment of len bytes) into the block of buffer_in (that it  *)
(* may have allocated: the heap is h1 if bdata is NULL, h otherwise),        *)
(* opened it (the null cipher keeps the data, the AEAD cipher decrypts and   *)
(* unpads: its plaintext is the content cn of an inner type ty0) and made    *)
(* `in` a view of the data at the offset 5 of the block. The outcome is      *)
(* s2n_rio_rdok with the record (ty, d, p) of the plain record (the type of  *)
(* the header, the fragment, p false) or of the protected one (the inner     *)
(* type and content, p true), the count k = m of the bytes read, and the     *)
(* heap of the callee. Its conjuncts are the parts of the invariant at the   *)
(* state after the call: the blindness lemmas give Kn, Kx, Ka and Kr from    *)
(* the frame of the callee (s2n_rrt_kb_inst.ml), the stuffers and the        *)
(* positions are explicit (s2n_rrt_rdok_explicit.ml), and the record is      *)
(* tied to the bytes read (s2n_rio_tie: tls_record for the plain record,     *)
(* tls_unprotect for the protected one), the model steps to the failed state *)
(* (the bytes are exactly one record) and the wire of the record holds when  *)
(* the record is accepted.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_final.ml";;

(* the open relation: the callee opened the record (the first disjunct of    *)
(* the outcome, a failure, has X0 = -1 and is excluded by X0 = 0)            *)

let rrt_ok_open_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       rrt_pq_has_const "s2n_read_full_record_open_gcc13_O2" (concl th)
    then DISJ_CASES_THEN2
      (fun d -> SUBGOAL_THEN `~(word 4294967295:int64 = word 0)` MP_TAC THENL
         [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
       MP_TAC(CONJUNCT1(CONJUNCT1 d)) THEN
       ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV)
      (X_CHOOSE_THEN `pt:byte list` (X_CHOOSE_THEN `am':num`
         STRIP_ASSUME_TAC)) th
    else NO_TAC);;

(* the witnesses of the outcome, and its definitions unfolded *)

let rrt_ok_witnessed (ty:term) (d:term) (p:term) (hp:term) : tactic =
  MAP_EVERY EXISTS_TAC [ty; d; p; `m:num`; `tls_g_hb g`; hp] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_rio_rdok; s2n_rio_recm; s2n_drv_mem_mid];;

(* the goal in its normal form (the definitions of the internal part and of *)
(* the fields of the ghost state unfolded) from the theorem built by mk     *)

let rrt_ok_close (ty:term) (d:term) (p:term) (mk:term -> thm) : tactic =
  W(fun (asl,w) ->
    rrt_rn_prepare rrs_conn_pieces asl;
    let gfs = rrt_pq_flatc (SPECL [`g:tls_ghost`; ty; d; p; `m:num`]
                              S2N_RRT_G1_FIELDS) in
    let th = REWRITE_CONV ([s2n_rio_recc; s2n_drv_int_core;
               S2N_RIO_MISC_SPLIT; LET_DEF; LET_END_DEF] @ gfs @ [APPEND_NIL])
               w in
    ACCEPT_TAC (EQ_MP (SYM th) (mk (rhs(concl th)))));;

(* the protected record: the inner type, the content and the padding of the *)
(* plaintext that the callee unpadded are chosen                             *)

let rrt_ok_aead_choose : tactic =
  W(fun (asl,w) ->
    rrt_rn_prepare rrs_conn_pieces asl;
    rrt_ok_stage_m (); rrt_ok_stage_m2 (); rrt_ok_stage_r ();
    rrt_ok_stage_r2 (); rrt_ok_stage_c (); rrt_ok_extra ();
    let case = rrt_rf_gets "~(c = word (pc + 1017784))" in
    rrt_ok_stage_p case; rrt_ok_stage_p2 case; rrt_ok_stage_p3 case;
    rrt_ok_stage_p4 case; rrt_ok_stage_p5 case; rrt_ok_stage_p6 case;
    X_CHOOSE_THEN `cn:byte list` (X_CHOOSE_THEN `ty0:byte`
      (X_CHOOSE_THEN `np:num` STRIP_ASSUME_TAC)) (rrt_ok_unpad ()));;

let rrt_ok_plain_d =
  rrt_parse "SUB_LIST (5,val len) (APPEND hb (APPEND ub (inp st)))";;

(* the cases of the cipher (the null cipher, or an AEAD cipher) for the case *)
(* bz of the allocation of the block of buffer_in                            *)

let rrt_ok_path (bz:bool) : tactic =
  let hp = if bz then `h1:H` else `h:H` in
  ASM_CASES_TAC `c = word (pc + 1017784):int64` THENL
   [rrt_ok_witnessed `t:byte` rrt_ok_plain_d `F` hp THEN
    rrt_ok_close `t:byte` rrt_ok_plain_d `F` (rrt_ok_plain_thm bz);
    rrt_ok_aead_choose THEN
    rrt_ok_witnessed `ty0:byte` `cn:byte list` `T` hp THEN
    rrt_ok_close `ty0:byte` `cn:byte list` `T` (rrt_ok_aead_thm bz)];;

let S2N_RRT_RDOK = prove(S2N_RRT_RDOK_STMT,
  rrt_rf_setup_tac THEN
  rrt_ok_open_tac THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrt_ok_path true; rrt_ok_path false]);;
