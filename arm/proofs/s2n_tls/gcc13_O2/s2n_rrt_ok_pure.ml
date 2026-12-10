(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the facts about bytes and    *)
(* records of the outcome in which the record is complete and the call       *)
(* succeeds (S2N_RRT_RDOK of s2n_rrt_outcomes_spec.ml).                      *)
(*                                                                           *)
(*  - S2N_RRT_REC_OF_BYTES: the bytes of a record whose header says n bytes  *)
(*    of fragment and that has exactly 5 + n bytes are the record (type,     *)
(*    version, fragment) of its fields: the tie of a plaintext record;       *)
(*  - S2N_RRT_UNPROT_OF: a record of type 23 and version 0x0303 that the     *)
(*    AEAD opens (the relation of the callee: the nonce of the implicit IV   *)
(*    and the sequence number, the header as additional data) and whose      *)
(*    inner plaintext has a type (tls_unpad) is opened in the sense of       *)
(*    tls_unprotect: the tie of a protected record;                          *)
(*  - S2N_RRT_ATMOST_COMPLETE: a record of exactly its length is at most     *)
(*    one record;                                                            *)
(*  - the number of the protected records (S2N_RRT_NPROT_FILTER), the        *)
(*    epochs of the records with one more (S2N_RRT_EPOCHS_APPEND), the       *)
(*    handshake bytes of the ghost state (S2N_RRT_HB_INCOMPLETE), the        *)
(*    number of a sequence number (S2N_RRT_NUM_UINT8), the bytes of the      *)
(*    record as a prefix of the stream, and the bits of the first word of    *)
(*    the connection as bits of its byte at the offset 2 (S2N_RRT_CFL_BIT).  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_step_lemmas.ml";;
needs "common/tls13_record.ml";;

(* ------------------------------------------------------------------------- *)
(* The bytes of a record.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_SUBLIST5 = prove
 (`!(h:byte list) (l:byte list).
     LENGTH h = 5 ==> SUB_LIST (5,LENGTH l) (APPEND h l) = l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (h:byte list) l`; `h:byte list`; `l:byte list`; `5`]
               APPEND_EQ_SUB_LIST) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN
  REWRITE_TAC[ARITH_RULE `(5 + n) - 5 = n`] THEN
  MESON_TAC[]);;

(* the bytes of a record from its five header bytes and its fragment *)

let S2N_RRT_REC_OF_PARTS = prove
 (`!(b0:byte) (b1:byte) (b2:byte) (b3:byte) (b4:byte) (f:byte list).
     tls_num [b3;b4] = LENGTH f
     ==> CONS b0 (CONS b1 (CONS b2 (CONS b3 (CONS b4 f)))) =
         tls_record (b0,word(tls_num [b1;b2]):int16,f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_record; tls_vector; tls_u16; S2N_RRT_VAL_U16; CONS_11;
              APPEND] THEN
  SUBGOAL_THEN `tls_uint 2 (tls_num [b1:byte; b2]) = [b1; b2]`
    SUBST1_TAC THENL
   [MP_TAC(ISPEC `[b1:byte; b2]` TLS_UINT_TLS_NUM) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_uint 2 (LENGTH (f:byte list)) = [b3; b4]` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPEC `[b3:byte; b4]` TLS_UINT_TLS_NUM) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[APPEND]);;

let S2N_RRT_REC_OF_BYTES = prove
 (`!(l:byte list) n.
     LENGTH l = 5 + n /\ tls_num [EL 3 l; EL 4 l] = n
     ==> l = tls_record (EL 0 l,word(tls_num [EL 1 l; EL 2 l]):int16,
                         SUB_LIST (5,n) l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `5 <= LENGTH (l:byte list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (l:byte list) - 5 = n` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (SUB_LIST (5,n) (l:byte list)) = n` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `l = APPEND (SUB_LIST (0,5) (l:byte list)) (SUB_LIST (5,n) l)`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:byte list`; `SUB_LIST (0,5) (l:byte list)`;
                   `SUB_LIST (5,n) (l:byte list)`; `5`]
                  APPEND_EQ_SUB_LIST) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `l:byte list` S2N_RRT_FIRST5) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun h5 ->
    let l5 = REWRITE_RULE[h5; APPEND]
      (ASSUME `l = APPEND (SUB_LIST (0,5) (l:byte list))
                          (SUB_LIST (5,n) l)`) in
    let parts = SPECL [`EL 0 (l:byte list)`; `EL 1 (l:byte list)`;
                       `EL 2 (l:byte list)`; `EL 3 (l:byte list)`;
                       `EL 4 (l:byte list)`; `SUB_LIST (5,n) (l:byte list)`]
                      S2N_RRT_REC_OF_PARTS in
    ASSUME_TAC l5 THEN
    MP_TAC parts THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(TRANS l5 th))));;

(* a record that is exactly its length is at most one record *)

let S2N_RRT_ATMOST_COMPLETE = prove
 (`!l:byte list. LENGTH l = 5 + tls_num [EL 3 l; EL 4 l]
                 ==> tls_rec_atmost_one l`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tls_rec_atmost_one] THEN
  DISJ2_TAC THEN ASM_ARITH_TAC);;

(* the open of the callee is the unprotection of the model *)

let S2N_RRT_UNPROT_OF = prove
 (`!(OPEN:num->byte list->byte list->byte list->byte list->(byte list)option)
    a k (ivb:byte list) (seq:byte list) (t:byte) (v:int16) (len:int16)
    (ct:byte list) (pt:byte list) (cn:byte list) (ty:byte) (np:num).
     t = word 23 /\ v = word 0x303 /\ val len = LENGTH ct /\
     LENGTH ct <= 0x4100 /\
     OPEN a k (tls_record_nonce ivb (tls_num seq))
          (CONS t (APPEND (tls_u16 v) (tls_u16 len))) ct = SOME pt /\
     tls_unpad 0 (REVERSE pt) = SOME (cn,ty,np)
     ==> tls_unprotect OPEN a k ivb (tls_num seq) (tls_record (t,v,ct)) ty cn`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if concl th = `t = word 23:byte`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `v = word 0x303:int16`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  REWRITE_TAC[tls_unprotect] THEN
  MAP_EVERY EXISTS_TAC [`ct:byte list`; `pt:byte list`; `np:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word (LENGTH (ct:byte list)):int16 = len` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `LENGTH (ct:byte list)`)) THEN
    REWRITE_TAC[WORD_VAL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tls_decode] THEN
    SUBGOAL_THEN
     `tls_get_ciphertext (tls_record (word 23:byte,word 0x303:int16,
                                      ct:byte list)) =
      SOME ((word 23:byte,word 0x303:int16,ct:byte list),[]:byte list)`
     SUBST1_TAC THENL
     [MP_TAC(SPECL
        [`tls_record (word 23:byte,word 0x303:int16,ct:byte list)`;
         `(word 23:byte,word 0x303:int16,ct:byte list)`; `[]:byte list`]
        (REWRITE_RULE[tls_decodes] TLS_DECODES_GET_CIPHERTEXT)) THEN
      REWRITE_TAC[APPEND_NIL; tls_ciphertext_wf; tls_bounded] THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC(snd(EQ_IMP_RULE th))) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      REWRITE_TAC[tls_complete]];
    REWRITE_TAC[tls_record_aad] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The records of the ghost state.                                           *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_lemmas.ml";;

let S2N_RRT_NPROT_FILTER = prove
 (`!ri:tls_rec list. LENGTH (FILTER tls_rec_prot ri) = s2n_rio_nprot ri`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; LENGTH; s2n_rio_nprot] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[s2n_rio_nprot; tls_rec_prot] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

(* the number of protected records read is below 2^64 outside the class X14 *)
(* (tls_n_prot is the count of s2n_rio_nprot)                                *)

let S2N_RRT_NPROT_TLS = prove
 (`!ri:tls_rec list. tls_n_prot ri = s2n_rio_nprot ri`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_n_prot; s2n_rio_nprot] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_n_prot; s2n_rio_nprot] THEN ASM_REWRITE_TAC[]);;

let S2N_RRT_NPROT_OF_NOT_X14 = prove
 (`!P cfg (g:tls_ghost).
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     ~(tls_x14 P cfg (tls_g_R g) (tls_g_S g))
     ==> s2n_rio_nprot (tls_g_ri g) < 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`] S2N_RRS_HD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "tls_x14"))
        (concl th))) THEN
  REWRITE_TAC[tls_x14] THEN
  MAP_EVERY EXISTS_TAC [`tls_g_ss g`; `tls_g_tr g`; `tls_g_ri g`;
    `tls_g_ro g`; `tls_g_rest g`; `st:tls_server_state`; `tls_g_S g`] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
              S2N_RRS_FL_NIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[S2N_RRS_IS_PREFIX_REFL; S2N_RRT_NPROT_TLS; tls_g_wire;
                  APPEND_NIL]);;

let S2N_RRT_EPOCHS_APPEND = prove
 (`!(sh:bool) (ri:tls_rec list) ty d p.
     tls_ri_epochs sh ri /\ (p ==> sh) /\ (ty = word 21 ==> sh)
     ==> tls_ri_epochs sh (APPEND ri [TlsRec ty d p])`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND] THENL
   [REWRITE_TAC[tls_ri_epochs] THEN MESON_TAC[];
    STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
    REWRITE_TAC[tls_ri_epochs; APPEND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RRT_NUM_UINT8 = prove
 (`!n. n < 2 EXP 64 ==> tls_num (tls_uint 8 n) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TLS_NUM_TLS_UINT] THEN
  MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[ARITH_RULE `256 EXP 8 = 2 EXP 64`] THEN ASM_REWRITE_TAC[]);;

let S2N_RRT_APPEND_SUBLIST = prove
 (`!(a:A list) (b:A list). SUB_LIST (LENGTH a, LENGTH (APPEND a b) - LENGTH a)
                                    (APPEND a b) = b`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`APPEND (a:A list) b`; `a:A list`; `b:A list`;
                 `LENGTH (a:A list)`] APPEND_EQ_SUB_LIST) THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

(* the handshake bytes of the ghost state are incomplete: from the view *)

let S2N_RRT_HB_INCOMPLETE = prove
 (`!P cfg (g:tls_ghost) st.
     tls_srv_view P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g) (tls_g_ro g)
       (tls_g_R g) (tls_g_rest g) (tls_g_S g) [] st F
     ==> tls_hs_incomplete (tls_g_hb g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[tls_g_hb] THEN
  ASM_REWRITE_TAC[APPEND] THEN
  REWRITE_TAC[S2N_RRT_APPEND_SUBLIST] THEN ASM_REWRITE_TAC[]);;

(* the bytes of the record are a prefix of the stream *)

let S2N_RRT_PREFIX_STREAM = prove
 (`!(rest:byte list) (inp:byte list) m.
     SUB_LIST (0,LENGTH rest + m) (APPEND rest inp) =
     APPEND rest (SUB_LIST (0,m) inp)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES] THEN
  ASM_REWRITE_TAC[]);;

(* a window of the prefix is a window of the stream *)

let S2N_RRT_SUBLIST_PREFIX = prove
 (`!(l:byte list) a b c. a + b <= c
     ==> SUB_LIST (a,b) (SUB_LIST (0,c) l) = SUB_LIST (a,b) l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TLS_SUB_LIST_SUB_LIST; ADD_CLAUSES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `MIN b (c - a) = b` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

(* the bits 16 to 23 of the first word of the connection are the bits of the *)
(* byte at the offset 2 (the flags of the kernel TLS and the buffering)      *)

let S2N_RRT_CFL_BIT = prove
 (`!(c:int64) (s:armstate) j. j < 8 ==>
     (bit (16 + j) (read (memory :> bytes32 c) s) <=>
      bit j (read (memory :> bytes8 (word_add c (word 2))) s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT; BIT_WORD_JOIN; DIMINDEX_32;
              DIMINDEX_16; DIMINDEX_8] THEN
  SUBGOAL_THEN `~(16 + j < 16)` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(16 + j) - 16 = j`] THEN
  SUBGOAL_THEN `16 + j < 32 /\ j < 16` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;
