(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_supported_groups_recv(conn, extension) in the image: the       *)
(* receipt by a server of the supported_groups extension of a ClientHello    *)
(* (RFC 8446, 4.2.7: the named groups that the client supports, a vector of  *)
(* 16-bit codes with a length of 2 bytes), whose data are in the struct      *)
(* s2n_stuffer at extension (as in s2n_stuffer_read_bytes_spec.ml), for the  *)
(* struct s2n_connection at conn: the groups of the client that the server   *)
(* also supports are recorded in two arrays of the connection, and one of    *)
(* them is chosen for the key exchange.                                      *)
(*                                                                           *)
(* For a NULL conn or extension, S2N_ERR_NULL is reported. Otherwise the     *)
(* function counts the groups with s2n_supported_groups_parse_count; if the  *)
(* vector is malformed (fewer than 2 bytes, a length larger than the bytes   *)
(* left, or odd), the extension is ignored: the result is 0 (with s2n_errno  *)
(* and the debug information set by s2n_supported_groups_parse_count). With  *)
(* l the bytes between the read and write cursors, the vector is the list gs *)
(* of the decoder s2n_get_supported_groups_gcc13_O2 below (SOME(gs,r), with  *)
(* the bytes r after it left unread), which is the RFC's                     *)
(* tls_get_named_group_list without its floor on the length: the lemmas      *)
(* after it show that the two accept the same lists except the empty one,    *)
(* which only the function accepts.                                          *)
(*                                                                           *)
(* The server's groups are those of the security policy of the connection,   *)
(* found as by s2n_connection_get_ecc_preferences and                        *)
(* s2n_connection_get_kem_preferences (the policy is override if that is not *)
(* NULL, and otherwise cpolicy, that of the configuration config): the nc    *)
(* curves of the ECC preferences at ep (pointers cp j in the array at carr,  *)
(* with the codes cid j of the structs s2n_ecc_named_curve), and the nk      *)
(* hybrid groups of the KEM preferences at kp (pointers kg k in the array at *)
(* garr, with the codes kid k, curves kcv k and KEMs kkm k of the structs    *)
(* s2n_kem_group, and the identifiers knid k of the KEMs), a group being     *)
(* available as for s2n_kem_group_is_available. Each group g of gs, in       *)
(* order, is read with s2n_stuffer_read_uint16; if it is the code of a       *)
(* curve, the first such curve j is recorded (cp j stored at index j of the  *)
(* array s2n_connection__kex_params__mutually_supported_curves); otherwise,  *)
(* if the protocol version of s2n_connection_get_protocol_version is TLS 1.3 *)
(* (34, above 33; s2n_pq_is_enabled is true in this build), the first        *)
(* available hybrid group k with the code g is recorded (kg k stored at      *)
(* index k of s2n_connection__kex_params__mutually_supported_kem_groups).    *)
(* The arrays are not cleared first; the statement assumes that their        *)
(* entries are NULL or those that the same policy would record, which holds  *)
(* for a new connection and is kept by the function. Then the choice: the    *)
(* fields kem_group, kem_params.kem and ecc_params.negotiated_curve of       *)
(* s2n_connection__kex_params__server_kem_group_params, and                  *)
(* server_ecc_evp_params.negotiated_curve, are set to NULL, and the first    *)
(* recorded hybrid group (in the server's order) that is available is chosen *)
(* (its pointer, KEM and curve in the first three fields) or, if there is    *)
(* none, the first recorded curve (in the fourth); the result is 0. The      *)
(* definitions s2n_sg_kem_available_gcc13_O2 to s2n_sg_curve_choice_gcc13_O2 *)
(* below describe the arrays and the choice, and the lemma                   *)
(* S2N_SG_CHOICE_GCC13_O2_RFC their relation with the client's list and the  *)
(* server's preferences (RFC 8446, 4.2.7: a group that both support): for a  *)
(* new connection, the hybrid group chosen is the first available one of the *)
(* server (in TLS 1.3 only) whose code is in the client's list and is not    *)
(* that of a curve of the server, and otherwise the curve chosen is the      *)
(* first of the server whose code is in the client's list (NULL if there is  *)
(* none). The server's order decides, not the client's.                      *)
(*                                                                           *)
(* Errors (result -1): S2N_ERR_NULL for a NULL configuration or ECC          *)
(* preferences, and S2N_ERR_INVALID_ECC_PREFERENCES if neither policy is     *)
(* set. When the vector is ignored and on these errors, the function changes *)
(* no field of the connection (only the read cursor and the thread-local     *)
(* variables). The statement assumes that the policy's KEM preferences are   *)
(* set (without them, the function fails with S2N_ERR_NULL), that the counts *)
(* nc and nk are at most 4 (the size of the arrays), the invariants of a     *)
(* valid stuffer that s2n_stuffer_read_uint16 needs, that the data of its    *)
(* blob are not NULL, and that the connection, the stuffer and the tables do *)
(* not overlap the stack, the TLS block or what the function writes, and     *)
(* that the stack does not contain the address 0 (the range word 0,1 among   *)
(* those disjoint from it, so that the buffers for the preferences, 16 and 8 *)
(* bytes below the stack pointer, are not NULL). It uses 144 bytes of stack  *)
(* for its frame and 160 more for its callees.                               *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_supported_groups_parse_count_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_ecc_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_kem_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pq_is_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_group_is_available_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Shorter names for the fields of s2n_connection__kex_params that the       *)
(* function writes: the two arrays of 4 pointers, and the chosen curve,      *)
(* hybrid group, KEM and curve of the group. The code of a curve (its first  *)
(* field, at offset 0 in the struct s2n_ecc_named_curve) is read at cp j.    *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_sg_curves",
  layout "s2n_connection__kex_params__mutually_supported_curves";
  "s2n_sg_kem_groups",
  layout "s2n_connection__kex_params__mutually_supported_kem_groups";
  "s2n_sg_curve",
  layout("s2n_connection__kex_params__server_ecc_evp_params__" ^
         "negotiated_curve");
  "s2n_sg_kem_group",
  layout("s2n_connection__kex_params__server_kem_group_params__" ^
         "kem_group");
  "s2n_sg_kem",
  layout("s2n_connection__kex_params__server_kem_group_params__" ^
         "kem_params__kem");
  "s2n_sg_kem_curve",
  layout("s2n_connection__kex_params__server_kem_group_params__" ^
         "ecc_params__negotiated_curve")];;

(* ------------------------------------------------------------------------- *)
(* What the function accepts, as a decoder in the style of common/tls13.ml:  *)
(* a vector with a length of 2 bytes of 16-bit codes, as                     *)
(* tls_get_named_group_list but with no floor on its length.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_get_supported_groups_gcc13_O2 = new_definition
 `s2n_get_supported_groups_gcc13_O2 =
    tls_get_vector_of 2 0 (2 EXP 16 - 1) tls_get_u16`;;

(* ------------------------------------------------------------------------- *)
(* The relation with the decoder of RFC 8446. DECODES: the decoder is the    *)
(* inverse of the RFC's encoding tls_named_group_list, for all lists that    *)
(* fit. RFC: the lists that the RFC's decoder accepts are the same.          *)
(* NONEMPTY: the RFC's decoder accepts the function's lists that are not     *)
(* empty. IGNORED: what the function ignores, the RFC's decoder rejects.     *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_SUPPORTED_GROUPS_GCC13_O2_DECODES = prove
 (`tls_decodes s2n_get_supported_groups_gcc13_O2 tls_named_group_list
               (\gs. tls_bounded 0 (2 EXP 16 - 1) (tls_list tls_u16 gs))`,
  SUBGOAL_THEN
   `tls_named_group_list = (\gs. tls_vector 2 (tls_list tls_u16 gs))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; tls_named_group_list]; ALL_TAC] THEN
  REWRITE_TAC[s2n_get_supported_groups_gcc13_O2] THEN
  MATCH_MP_TAC TLS_DECODES_GET_U16_LIST THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_GET_SUPPORTED_GROUPS_GCC13_O2_RFC = prove
 (`!l gs r. tls_get_named_group_list l = SOME(gs,r)
            ==> s2n_get_supported_groups_gcc13_O2 l = SOME(gs,r)`,
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_NAMED_GROUP_LIST;
              REWRITE_RULE[tls_decodes]
                S2N_GET_SUPPORTED_GROUPS_GCC13_O2_DECODES] THEN
  REWRITE_TAC[tls_named_group_list_wf; tls_bounded; LE_0] THEN
  MESON_TAC[]);;

let S2N_GET_SUPPORTED_GROUPS_GCC13_O2_NONEMPTY = prove
 (`!l gs r. s2n_get_supported_groups_gcc13_O2 l = SOME(gs,r) /\ ~(gs = [])
            ==> tls_get_named_group_list l = SOME(gs,r)`,
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_NAMED_GROUP_LIST;
              REWRITE_RULE[tls_decodes]
                S2N_GET_SUPPORTED_GROUPS_GCC13_O2_DECODES] THEN
  REWRITE_TAC[tls_named_group_list_wf; tls_bounded; LE_0;
              S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_LENGTH_U16S;
              GSYM LENGTH_EQ_NIL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_GET_SUPPORTED_GROUPS_GCC13_O2_IGNORED = prove
 (`!l. s2n_get_supported_groups_gcc13_O2 l = NONE
       ==> tls_get_named_group_list l = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `tls_get_named_group_list l` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_GET_SUPPORTED_GROUPS_GCC13_O2_RFC) THEN
  ASM_REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The groups recorded and the choice. For the server's curves cp j with the *)
(* codes cid j (j < nc), and its hybrid groups (k < nk), with ka k whether   *)
(* the group k is available and kid k its code: a curve j is recorded for    *)
(* the client's list gs if its code is in gs and no curve before it has the  *)
(* same code; a hybrid group k is recorded (for TLS 1.3 only, tls13) if it   *)
(* is available, its code is in gs and is not the code of a curve, and no    *)
(* available group before it has the same code. The arrays: the slot of a   *)
(* curve or group recorded is its pointer, and the others keep their old     *)
(* values oldc j and oldk k. The choice: the first slot of a hybrid group,   *)
(* if any, that is not NULL and is available, and otherwise the first slot   *)
(* of a curve that is not NULL (NULL if there is none).                      *)
(* ------------------------------------------------------------------------- *)

let s2n_sg_kem_available_gcc13_O2 = new_definition
 `s2n_sg_kem_available_gcc13_O2 (kg:num->int64) (kcv:num->int64)
                                (kkm:num->int64) (knid:num->int32) k <=>
    ~(kg k = word 0) /\ ~(kcv k = word 0) /\ ~(kkm k = word 0) /\
    ~(knid k = word 0)`;;

let s2n_sg_curve_recorded_gcc13_O2 = new_definition
 `s2n_sg_curve_recorded_gcc13_O2 (cid:num->int16) (gs:int16 list) j <=>
    MEM (cid j) gs /\ !i. i < j ==> ~(cid i = cid j)`;;

let s2n_sg_kem_recorded_gcc13_O2 = new_definition
 `s2n_sg_kem_recorded_gcc13_O2 tls13 nc (cid:num->int16) (ka:num->bool)
                               (kid:num->int16) (gs:int16 list) k <=>
    tls13 /\ ka k /\ MEM (kid k) gs /\ (!j. j < nc ==> ~(cid j = kid k)) /\
    !i. i < k ==> ~(ka i /\ kid i = kid k)`;;

let s2n_sg_curve_slot_gcc13_O2 = new_definition
 `s2n_sg_curve_slot_gcc13_O2 nc (cp:num->int64) cid gs (oldc:num->int64) j =
    if j < nc /\ s2n_sg_curve_recorded_gcc13_O2 cid gs j then cp j
    else oldc j`;;

let s2n_sg_kem_slot_gcc13_O2 = new_definition
 `s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk (kg:num->int64) ka kid gs
                           (oldk:num->int64) k =
    if k < nk /\ s2n_sg_kem_recorded_gcc13_O2 tls13 nc cid ka kid gs k
    then kg k else oldk k`;;

let s2n_sg_kem_choice_gcc13_O2 = new_definition
 `s2n_sg_kem_choice_gcc13_O2 nk (kslot:num->int64) (ka:num->bool) =
    if ?k. k < nk /\ ~(kslot k = word 0) /\ ka k
    then SOME(minimal k. k < nk /\ ~(kslot k = word 0) /\ ka k)
    else NONE`;;

let s2n_sg_curve_choice_gcc13_O2 = new_definition
 `s2n_sg_curve_choice_gcc13_O2 nc (cslot:num->int64) =
    if ?j. j < nc /\ ~(cslot j = word 0)
    then cslot(minimal j. j < nc /\ ~(cslot j = word 0))
    else word 0`;;

(* ------------------------------------------------------------------------- *)
(* The relation with RFC 8446, 4.2.7, for a new connection (arrays of NULL   *)
(* pointers) and curves that are not NULL: the hybrid group chosen is the    *)
(* first available one of the server (in its order, for TLS 1.3 only) whose  *)
(* code is in the client's list and is not the code of a curve of the        *)
(* server, and otherwise the curve chosen is the first of the server whose   *)
(* code is in the client's list (NULL if there is none). The lemmas before   *)
(* it are about first indices (minimal).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_CHOICE_GCC13_O2_MINIMAL = prove
 (`!P Q:num->bool.
     (!k. Q k ==> P k) /\ (!k. P k /\ (!i. i < k ==> ~P i) ==> Q k)
     ==> ((?k. Q k) <=> (?k. P k)) /\
         !k. (Q k /\ !i. i < k ==> ~Q i) <=> (P k /\ !i. i < k ==> ~P i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qp") (LABEL_TAC "pq")) THEN
  SUBGOAL_THEN `!k. P k ==> ?m. m <= k /\ P m /\ !i. i < m ==> ~P i`
  (LABEL_TAC "wop") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?n. (P:num->bool) n` MP_TAC THENL
     [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let wop_tac t =
    USE_THEN "wop" (fun th ->
      X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC
       (MATCH_MP th (ASSUME (mk_comb(`P:num->bool`,t))))) in
  CONJ_TAC THENL
   [EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THENL
     [EXISTS_TAC `k:num` THEN USE_THEN "qp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      wop_tac `k:num` THEN
      EXISTS_TAC `m:num` THEN USE_THEN "pq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qmin")) THEN
    CONJ_TAC THENL
     [USE_THEN "qp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    wop_tac `i:num` THEN
    SUBGOAL_THEN `(Q:num->bool) m` ASSUME_TAC THENL
     [USE_THEN "pq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "qmin" (MP_TAC o SPEC `m:num`) THEN
    MATCH_MP_TAC(TAUT `a /\ b ==> (a ==> ~b) ==> F`) THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    UNDISCH_TAC `m:num <= i` THEN UNDISCH_TAC `i:num < k` THEN ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pmin")) THEN
    CONJ_TAC THENL
     [USE_THEN "pq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "pmin" (MP_TAC o SPEC `i:num`) THEN
    MATCH_MP_TAC(TAUT `a /\ b ==> (a ==> ~b) ==> F`) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "qp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let S2N_SG_CHOICE_GCC13_O2_SOME = prove
 (`!(Q:num->bool) k.
     (if ?k. Q k then SOME(minimal k. Q k) else NONE) = SOME k <=>
     Q k /\ !i. i < k ==> ~Q i`,
  let contra = TAUT `a /\ b ==> (a ==> ~b) ==> c` in
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ] THEN
    MP_TAC(SPEC `Q:num->bool` MINIMAL) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ETA_AX] THEN
    ABBREV_TAC `m = (minimal) (Q:num->bool)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mmin")) THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kmin")) THEN
      DISJ_CASES_TAC(SPECL [`m:num`; `k:num`] LT_CASES) THENL
       [USE_THEN "kmin" (MP_TAC o SPEC `m:num`) THEN
        MATCH_MP_TAC contra THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [USE_THEN "mmin" (MP_TAC o SPEC `k:num`) THEN
        MATCH_MP_TAC contra THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    REWRITE_TAC[option_DISTINCT] THEN ASM_MESON_TAC[]]);;

let S2N_SG_CHOICE_GCC13_O2_ALL = prove
 (`!t n (A:num->bool) k.
     (t /\ k < n /\ A k /\ !i. i < k ==> ~(t /\ i < n /\ A i)) <=>
     (t /\ k < n /\ A k /\ !i. i < k ==> ~A i)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i < n` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `k < n` THEN UNDISCH_TAC `i < k` THEN ARITH_TAC);;

let S2N_SG_CHOICE_GCC13_O2_UNIQUE = prove
 (`!(Q:num->bool) k. Q k /\ (!i. i < k ==> ~Q i) ==> (minimal k. Q k) = k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Q:num->bool`; `k:num`] S2N_SG_CHOICE_GCC13_O2_SOME) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?k. (Q:num->bool) k` (fun th -> REWRITE_TAC[th; option_INJ])
  THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

let S2N_SG_CHOICE_GCC13_O2_RFC = prove
 (`!tls13 nc (cp:num->int64) (cid:num->int16) nk (kg:num->int64) kcv kkm knid
    (kid:num->int16) (gs:int16 list).
     (!j. j < nc ==> ~(cp j = word 0))
     ==> let ka = s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid in
         let cslot = s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (\j. word 0)
         and kslot = s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid gs
                       (\k. word 0) in
         (!k. s2n_sg_kem_choice_gcc13_O2 nk kslot ka = SOME k <=>
              tls13 /\ k < nk /\ ka k /\ MEM (kid k) gs /\
              (!j. j < nc ==> ~(cid j = kid k)) /\
              !i. i < k
                  ==> ~(ka i /\ MEM (kid i) gs /\
                        !j. j < nc ==> ~(cid j = kid i))) /\
         s2n_sg_curve_choice_gcc13_O2 nc cslot =
         (if ?j. j < nc /\ MEM (cid j) gs
          then cp(minimal j. j < nc /\ MEM (cid j) gs) else word 0)`,
  let lt_ne i = check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_neg(rand(snd(dest_forall(concl th))))) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `ka = s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid` THEN
  CONJ_TAC THENL
   [(* The hybrid group *)
    X_GEN_TAC `k:num` THEN
    REWRITE_TAC[s2n_sg_kem_choice_gcc13_O2; S2N_SG_CHOICE_GCC13_O2_SOME] THEN
    MP_TAC(ISPECL
     [`\k. tls13 /\ k < nk /\ (ka:num->bool) k /\
           MEM ((kid:num->int16) k) gs /\
           (!j. j < nc ==> ~((cid:num->int16) j = kid k))`;
      `\k. k < nk /\
           ~(s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid gs
               (\k. word 0) k = word 0) /\
           (ka:num->bool) k`] S2N_SG_CHOICE_GCC13_O2_MINIMAL) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REWRITE_TAC[s2n_sg_kem_slot_gcc13_O2; s2n_sg_kem_recorded_gcc13_O2]
      THEN CONJ_TAC THEN X_GEN_TAC `m:num` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THENL
       [DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
        EXPAND_TAC "ka" THEN REWRITE_TAC[s2n_sg_kem_available_gcc13_O2] THEN
        MESON_TAC[];
        STRIP_TAC THEN UNDISCH_TAC
         `~(m < nk /\ tls13 /\ (ka:num->bool) m /\
            MEM ((kid:num->int16) m) gs /\
            (!j. j < nc ==> ~((cid:num->int16) j = kid m)) /\
            (!i. i < m ==> ~(ka i /\ kid i = kid m)))` THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o lt_ne ()) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `m < nk` THEN UNDISCH_TAC `i < m` THEN ARITH_TAC];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
      MP_TAC(ISPECL [`tls13:bool`; `nk:num`;
       `\i. (ka:num->bool) i /\ MEM ((kid:num->int16) i) gs /\
            (!j. j < nc ==> ~((cid:num->int16) j = kid i))`; `k:num`]
       S2N_SG_CHOICE_GCC13_O2_ALL) THEN
      BETA_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC]];
    (* The curve *)
    REWRITE_TAC[s2n_sg_curve_choice_gcc13_O2] THEN
    MP_TAC(ISPECL
     [`\j. j < nc /\ MEM ((cid:num->int16) j) gs`;
      `\j. j < nc /\
           ~(s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (\j. word 0) j =
             word 0)`]
     S2N_SG_CHOICE_GCC13_O2_MINIMAL) THEN BETA_TAC THEN ANTS_TAC THENL
     [REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2;
                  s2n_sg_curve_recorded_gcc13_O2] THEN
      CONJ_TAC THEN X_GEN_TAC `m:num` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THENL
       [DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && free_in `cp:num->int64` (concl th))) THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC THEN UNDISCH_TAC
         `~(m < nc /\ MEM ((cid:num->int16) m) gs /\
            (!i. i < m ==> ~(cid i = cid m)))` THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o lt_ne ()) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `m < nc` THEN UNDISCH_TAC `i < m` THEN ARITH_TAC];
      DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
        (LABEL_TAC "iff")) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPEC `\j. j < nc /\ MEM ((cid:num->int16) j) gs` MINIMAL) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `m = minimal j. j < nc /\ MEM ((cid:num->int16) j) gs` THEN
      DISCH_THEN(fun th -> USE_THEN "iff" (fun iff ->
        ASSUME_TAC(EQ_MP (SYM(SPEC `m:num` iff)) th))) THEN
      MP_TAC(ISPECL
       [`\j. j < nc /\
             ~(s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (\j. word 0) j =
               word 0)`; `m:num`] S2N_SG_CHOICE_GCC13_O2_UNIQUE) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT1 o check (fun th ->
        is_conj(concl th) && is_conj(lhand(concl th)))) THEN
      REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2] THEN
      COND_CASES_TAC THEN REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The statement. The regions that the function writes, which the tables    *)
(* must not overlap, are those of the connection, the stack, the TLS block   *)
(* and the stuffer.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension config override cpolicy ep kp nc carr cp cid nk garr kg
   kid kcv kkm knid oldc oldk actual mode cv sv bdata bsize rc wc l
   pc returnaddress stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 304),304))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_s2n_ecc_curve_x25519),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_s2n_ecc_curve_x25519),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0) /\ ~(extension = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_s2n_ecc_curve_x25519),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 304),304; tlsb,libs2n_tls_size;
            ea,el; extension,40; bdata,val bsize] /\
          ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (extension,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_s2n_ecc_curve_x25519),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 304),304; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 304),304; tlsb,libs2n_tls_size] /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [conn,s2n_connection_size;
                 word_sub stackpointer (word 304),304;
                 tlsb,libs2n_tls_size; extension,40] /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ~(kp = word 0) /\
                    ALL (nonoverlapping
                          ((if override = word 0 then cpolicy else override),
                           s2n_security_policy_size))
                     [conn,s2n_connection_size;
                      word_sub stackpointer (word 304),304;
                      tlsb,libs2n_tls_size; extension,40] /\
                    ALL (nonoverlapping (kp,s2n_kem_preferences_size))
                     [conn,s2n_connection_size;
                      word_sub stackpointer (word 304),304;
                      tlsb,libs2n_tls_size; extension,40] /\
                    nk <= 4 /\
                    (!k. k < nk
                         ==> (oldk k = word 0 \/ oldk k = kg k) /\
                             ALL (nonoverlapping
                                   (word_add garr (word(8 * k)),8))
                              [conn,s2n_connection_size;
                               word_sub stackpointer (word 304),304;
                               tlsb,libs2n_tls_size; extension,40] /\
                             (~(kg k = word 0)
                              ==> ALL (nonoverlapping
                                        (word_add (kg k)
                                          (word s2n_kem_group__iana_id),24))
                                   [conn,s2n_connection_size;
                                    word_sub stackpointer (word 304),304;
                                    tlsb,libs2n_tls_size; extension,40] /\
                                  (~(kcv k = word 0) /\ ~(kkm k = word 0)
                                   ==> ALL (nonoverlapping
                                             (word_add (kkm k)
                                               (word s2n_kem__kem_nid),4))
                                        [conn,s2n_connection_size;
                                         word_sub stackpointer (word 304),
                                         304;
                                         tlsb,libs2n_tls_size;
                                         extension,40]))) /\
                    (~(ep = word 0)
                     ==> ALL (nonoverlapping (ep,s2n_ecc_preferences_size))
                          [conn,s2n_connection_size;
                           word_sub stackpointer (word 304),304;
                           tlsb,libs2n_tls_size; extension,40] /\
                         nc <= 4 /\
                         (!j. j < nc
                              ==> (oldc j = word 0 \/ oldc j = cp j) /\
                                  ALL (nonoverlapping
                                        (word_add carr (word(8 * j)),8))
                                   [conn,s2n_connection_size;
                                    word_sub stackpointer (word 304),304;
                                    tlsb,libs2n_tls_size;
                                    extension,40] /\
                                  ALL (nonoverlapping (cp j,2))
                                   [conn,s2n_connection_size;
                                    word_sub stackpointer (word 304),304;
                                    tlsb,libs2n_tls_size;
                                    extension,40])))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_supported_groups_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    (!j. j < 4
                         ==> read (memory :> bytes64(word_add conn
                                    (word(s2n_sg_curves + 8 * j)))) s =
                             oldc j) /\
                    (!k. k < 4
                         ==> read (memory :> bytes64(word_add conn
                                    (word(s2n_sg_kem_groups + 8 * k)))) s =
                             oldk k)) /\
               (~(config = word 0)
                ==> read (memory :> bytes64(word_add config
                           (word s2n_config__security_policy))) s = cpolicy /\
                    (~(override = word 0 /\ cpolicy = word 0)
                     ==> read (memory :> bytes64(word_add
                                (if override = word 0 then cpolicy
                                 else override)
                                (word s2n_security_policy__ecc_preferences)))
                              s = ep /\
                         read (memory :> bytes64(word_add
                                (if override = word 0 then cpolicy
                                 else override)
                                (word s2n_security_policy__kem_preferences)))
                              s = kp)) /\
               (~(ep = word 0)
                ==> read (memory :> bytes8
                           (word_add ep (word s2n_ecc_preferences__count))) s =
                    word nc /\
                    read (memory :> bytes64(word_add ep
                           (word s2n_ecc_preferences__ecc_curves))) s = carr /\
                    (!j. j < nc
                         ==> read (memory :> bytes64
                                    (word_add carr (word(8 * j)))) s = cp j /\
                             read (memory :> bytes16(cp j)) s = cid j)) /\
               (~(kp = word 0)
                ==> read (memory :> bytes8(word_add kp
                           (word s2n_kem_preferences__tls13_kem_group_count)))
                         s = word nk /\
                    read (memory :> bytes64(word_add kp
                           (word s2n_kem_preferences__tls13_kem_groups))) s =
                    garr /\
                    (!k. k < nk
                         ==> read (memory :> bytes64
                                    (word_add garr (word(8 * k)))) s = kg k /\
                             (~(kg k = word 0)
                              ==> read (memory :> bytes16(word_add (kg k)
                                         (word s2n_kem_group__iana_id))) s =
                                  kid k /\
                                  read (memory :> bytes64(word_add (kg k)
                                         (word s2n_kem_group__curve))) s =
                                  kcv k /\
                                  read (memory :> bytes64(word_add (kg k)
                                         (word s2n_kem_group__kem))) s =
                                  kkm k /\
                                  (~(kcv k = word 0) /\ ~(kkm k = word 0)
                                   ==> read (memory :> bytes32(word_add (kkm k)
                                              (word s2n_kem__kem_nid))) s =
                                       knid k)))) /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_s2n_ecc_curve_x25519)))
                    s = word(pc + data_s2n_ecc_curve_x25519) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ extension = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_get_supported_groups_gcc13_O2 l = NONE then
                  read X0 s = word 0
                else if config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ECC_PREFERENCES
                else if ep = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  !gs r.
                    s2n_get_supported_groups_gcc13_O2 l = SOME(gs,r)
                    ==> let tls13 =
                          33 < val(s2n_connection_protocol_version_gcc13_O2
                                    actual mode cv sv)
                        and ka =
                          s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid in
                        let cslot =
                          s2n_sg_curve_slot_gcc13_O2 nc cp cid gs oldc
                        and kslot = s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg
                                      ka kid gs oldk in
                        read X0 s = word 0 /\
                        read (memory :> bytes32(word_add extension (word 24)))
                             s = word(val wc - LENGTH r) /\
                        (!j. j < 4
                             ==> read (memory :> bytes64(word_add conn
                                        (word(s2n_sg_curves + 8 * j)))) s =
                                 cslot j) /\
                        (!k. k < 4
                             ==> read (memory :> bytes64(word_add conn
                                        (word(s2n_sg_kem_groups + 8 * k)))) s =
                                 kslot k) /\
                        (!k. s2n_sg_kem_choice_gcc13_O2 nk kslot ka = SOME k
                             ==> read (memory :> bytes64(word_add conn
                                        (word s2n_sg_kem_group))) s = kg k /\
                                 read (memory :> bytes64(word_add conn
                                        (word s2n_sg_kem))) s = kkm k /\
                                 read (memory :> bytes64(word_add conn
                                        (word s2n_sg_kem_curve))) s = kcv k /\
                                 read (memory :> bytes64(word_add conn
                                        (word s2n_sg_curve))) s = word 0) /\
                        (s2n_sg_kem_choice_gcc13_O2 nk kslot ka = NONE
                         ==> read (memory :> bytes64(word_add conn
                                    (word s2n_sg_kem_group))) s = word 0 /\
                             read (memory :> bytes64(word_add conn
                                    (word s2n_sg_kem))) s = word 0 /\
                             read (memory :> bytes64(word_add conn
                                    (word s2n_sg_kem_curve))) s = word 0 /\
                             read (memory :> bytes64(word_add conn
                                    (word s2n_sg_curve))) s =
                             s2n_sg_curve_choice_gcc13_O2 nc cslot)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 304),304)] ,,
           (if conn = word 0 \/ extension = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if s2n_get_supported_groups_gcc13_O2 l = NONE \/
                    config = word 0 \/
                    override = word 0 /\ cpolicy = word 0 \/ ep = word 0
            then MAYCHANGE [memory :> bytes(word_add extension (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add extension (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add conn
                                             (word s2n_sg_curve),8);
                            memory :> bytes(word_add conn
                                             (word s2n_sg_curves),32);
                            memory :> bytes(word_add conn
                                             (word s2n_sg_kem_group),16);
                            memory :> bytes(word_add conn
                                             (word s2n_sg_kem_curve),8);
                            memory :> bytes(word_add conn
                                             (word s2n_sg_kem_groups),32)]))`;;

let S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
