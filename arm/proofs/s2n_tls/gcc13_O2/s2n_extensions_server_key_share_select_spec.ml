(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extensions_server_key_share_select(conn) in the image: the choice by  *)
(* a server of the group of the key exchange of a TLS 1.3 handshake (RFC     *)
(* 8446, 4.2.7 and 4.2.8), for the struct s2n_connection at conn, once it    *)
(* has received the supported_groups and key_share extensions of the         *)
(* ClientHello (s2n_client_supported_groups_recv and                         *)
(* s2n_client_key_share_recv). The function either keeps a key share that    *)
(* the client sent (the result is 0) or asks for a HelloRetryRequest for the *)
(* group that the server prefers, with s2n_set_hello_retry_required.         *)
(*                                                                           *)
(* In the fields of s2n_connection__kex_params the connection has: the group *)
(* that the server prefers, which is exactly one of a curve sc (the          *)
(* negotiated curve of its ECC parameters, at 600) and a hybrid group skg    *)
(* (the kem group of its KEM group parameters, at 664, followed by its KEM   *)
(* skm at 672 and, at 752, the curve scv of its ECC parameters); the key     *)
(* shares of the client that the server kept, a curve cc (at 648) and a      *)
(* hybrid group ckg (at 768, with its KEM ckm at 776 and its curve ckc at    *)
(* 856); and 4 slots p0 to p3 of mutually supported curves (at 616), each    *)
(* NULL or a pointer to a struct s2n_ecc_named_curve, whose code, the 16-bit *)
(* field at offset 0, is c0 to c3.                                           *)
(*                                                                           *)
(* For a NULL conn, S2N_ERR_NULL is reported. If sc and skg are both NULL or *)
(* both not NULL, S2N_ERR_INVALID_SUPPORTED_GROUP_STATE is reported. The     *)
(* security policy is then found with s2n_connection_get_security_policy     *)
(* (see its statement: pol is override if that is not NULL, and cpolicy of   *)
(* the configuration otherwise), whose errors are those of the function:     *)
(* S2N_ERR_NULL for a NULL configuration, S2N_ERR_INVALID_SECURITY_POLICY if *)
(* neither policy is set (the function's own test of the policy for NULL     *)
(* cannot fail after that). Then the outcome is one of six kinds, numbered   *)
(* as by s2n_sks_kind_gcc13_O2 below (kind 0 is an error before the choice,  *)
(* including the case of a NULL KEM below):                                  *)
(*                                                                           *)
(* Kind 1. If the client kept a hybrid group (ckg is not NULL) and its KEM   *)
(* ckm is not NULL, the server's curve becomes NULL and its hybrid group,    *)
(* KEM and curve become those of the client's share; the result is 0. With   *)
(* ckm NULL (kind 0), S2N_ERR_NULL is reported and nothing is changed.       *)
(*                                                                           *)
(* Kind 2. Otherwise, if the server prefers a hybrid group (skg is not       *)
(* NULL), for which the client sent no share, the server's curve becomes     *)
(* NULL and a HelloRetryRequest is requested for the group.                  *)
(*                                                                           *)
(* The server then prefers the curve sc. The strongly preferred groups of    *)
(* the policy are the struct at gp (the field strongly_preferred_groups of   *)
(* the policy, NULL for most policies), with an 8-bit count cnt at offset 0  *)
(* and a pointer ids at offset 8 to cnt 16-bit group codes, in the order of  *)
(* preference, whose bytes are idv. They are looked up in order for the      *)
(* first whose code is that of a mutually supported curve, the slots being   *)
(* searched in order up to the first NULL one (s2n_sks_slot_gcc13_O2); this  *)
(* group g has the curve x2. Kind 3: if there is such a group and the        *)
(* client's curve cc is not NULL and has the code g, or if there is none and *)
(* cc is not NULL, the server keeps the client's share: its curve becomes    *)
(* cc, its hybrid group, KEM and curve become NULL, and the result is 0.     *)
(* Kind 4: if there is such a group and cc is NULL or has another code, the  *)
(* server's curve becomes x2, its hybrid group NULL, and a HelloRetryRequest *)
(* is requested. Kind 5: if there is none and cc is NULL, a                  *)
(* HelloRetryRequest is requested for the curve sc.                          *)
(*                                                                           *)
(* Requesting a HelloRetryRequest is calling                                 *)
(* s2n_set_hello_retry_required(conn), after the changes above, and          *)
(* returning its result (see its statement): if the actual protocol version  *)
(* actual is at most TLS 1.2 (33), S2N_ERR_INVALID_HELLO_RETRY is reported;  *)
(* otherwise the flag 16 is added to the handshake type htype, and if the    *)
(* state machine sm is the TLS 1.2 one (1) S2N_ERR_SAFETY is reported, and   *)
(* otherwise sm becomes 2, the result is 0, and the early data state eds     *)
(* changes from 1 to 4. The fields set by the function keep their values     *)
(* when it reports an error. The function uses 64 bytes of stack for its     *)
(* frame and 80 more for its callees; it writes the thread-local variables   *)
(* of s2n-tls (the error and its debug information) only when it reports an  *)
(* error or calls its callees.                                               *)
(*                                                                           *)
(* What a caller can use. s2n_sks_selected_gcc13_O2 kept sc' skg' cc ckg is  *)
(* a predicate on the server's curve sc' and hybrid group skg' that a call   *)
(* leaves (the connection's fields at 600 and 664): exactly one of them is   *)
(* not NULL and, if a share was kept (kept: the kinds 1 and 3, in which no   *)
(* HelloRetryRequest is requested), it is the group of the client's share,   *)
(* which the client offered a share for. S2N_SKSEL_SELECTED_GCC13_O2 says    *)
(* that the groups left by a call that is not of kind 0 satisfy it, and      *)
(* S2N_SKSEL_SUPPORTED_GCC13_O2 that they have any property sgrp that the    *)
(* preferred groups, the client's shares and the slots have (for instance    *)
(* being supported by the configuration, as the groups that                  *)
(* s2n_client_supported_groups_recv and s2n_client_key_share_recv record     *)
(* are). When a HelloRetryRequest is requested, the group asked for is the   *)
(* one that the server prefers (kinds 2 and 5) or a strongly preferred one   *)
(* that is mutually supported (kind 4).                                      *)
(*                                                                           *)
(* The statement gives the codes c0 to c3 of the 4 slots and cid of cc (read *)
(* at the pointers, which may be NULL: the code is then that at address 0,   *)
(* which is not used), the codes of the strongly preferred groups as the     *)
(* bytes idv (the code of group i is the 16-bit word at 2 * i), and assumes  *)
(* that the connection (not wrapping around the end of memory), the          *)
(* configuration, the policy, the strongly preferred groups, the codes, the  *)
(* curves of the slots and of cc do not overlap the stack or s2n-tls's       *)
(* thread-local variables.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_security_policy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_hello_retry_required_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the struct s2n_connection that the function reads or        *)
(* writes (shorter names for those of s2n_connection__kex_params), and the   *)
(* fields of the structs s2n_supported_group_preferences (the strongly       *)
(* preferred groups of a security policy) and s2n_ecc_named_curve, which     *)
(* offsets.ml does not have (from gen_offsets.py with the structures added). *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_supported_group_preferences_size",16;
  "s2n_supported_group_preferences__count",0;
  "s2n_supported_group_preferences__count_size",1;
  "s2n_supported_group_preferences__iana_ids",8;
  "s2n_supported_group_preferences__iana_ids_size",8;
  "s2n_ecc_named_curve__iana_id",0;
  "s2n_ecc_named_curve__iana_id_size",2];;

install_layout
 ["s2n_sks_server_curve",
   layout("s2n_connection__kex_params__server_ecc_evp_params__" ^
          "negotiated_curve");
   "s2n_sks_group_ids",
   layout "s2n_supported_group_preferences__iana_ids";
   "s2n_sks_policy_groups",
   layout "s2n_security_policy__strongly_preferred_groups";
   "s2n_sks_curves",
   layout "s2n_connection__kex_params__mutually_supported_curves";
   "s2n_sks_client_curve",
   layout("s2n_connection__kex_params__client_ecc_evp_params__" ^
          "negotiated_curve");
   "s2n_sks_server_group",
   layout("s2n_connection__kex_params__server_kem_group_params__" ^
          "kem_group");
   "s2n_sks_server_kem",
   layout("s2n_connection__kex_params__server_kem_group_params__" ^
          "kem_params__kem");
   "s2n_sks_server_kem_curve",
   layout("s2n_connection__kex_params__server_kem_group_params__" ^
          "ecc_params__negotiated_curve");
   "s2n_sks_client_group",
   layout("s2n_connection__kex_params__client_kem_group_params__" ^
          "kem_group");
   "s2n_sks_client_kem",
   layout("s2n_connection__kex_params__client_kem_group_params__" ^
          "kem_params__kem");
   "s2n_sks_client_kem_curve",
   layout("s2n_connection__kex_params__client_kem_group_params__" ^
          "ecc_params__negotiated_curve")];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extensions_server_key_share_select";
   "s2n_connection__config"; "s2n_connection__security_policy_override";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__early_data_state"; "s2n_config__security_policy";
   "s2n_security_policy__strongly_preferred_groups";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"; "S2N_ERR_INVALID_HELLO_RETRY";
   "S2N_ERR_INVALID_SECURITY_POLICY";
   "S2N_ERR_INVALID_SUPPORTED_GROUP_STATE"];;

let () = assert
  (layout "s2n_sks_server_curve" = 600 && layout "s2n_sks_curves" = 616 &&
   layout "s2n_sks_client_curve" = 648 &&
   layout "s2n_sks_server_group" = 664 &&
   layout "s2n_sks_server_kem" = 672 &&
   layout "s2n_sks_server_kem_curve" = 752 &&
   layout "s2n_sks_client_group" = 768 && layout "s2n_sks_client_kem" = 776 &&
   layout "s2n_sks_client_kem_curve" = 856 &&
   layout "s2n_sks_group_ids" = 8 &&
   layout "s2n_supported_group_preferences__count" = 0 &&
   layout "s2n_ecc_named_curve__iana_id" = 0);;


(* ------------------------------------------------------------------------- *)
(* The decision, as functions of the data that the function reads.           *)
(* s2n_sks_first n P is the first index below n with P, or n if there is     *)
(* none. s2n_sks_code v i is the code of the group i of an array of 16-bit   *)
(* codes whose bytes are v. s2n_sks_slot is the pointer of the first slot    *)
(* (up to the first NULL one) whose code is g, or NULL. s2n_sks_index is the *)
(* index of the first of the n codes whose group has a slot (n if none),     *)
(* and s2n_sks_group its code. s2n_sks_kind is the kind of the outcome: bad  *)
(* is the condition of an error before the choice (S2N_ERR_INVALID_SUPPORTED *)
(* _GROUP_STATE, or the errors of s2n_connection_get_security_policy), fnd   *)
(* that a strongly preferred group has a slot, cideq that the code of cc is  *)
(* that group (kinds 0 to 5 as in the header).                               *)
(* ------------------------------------------------------------------------- *)

let s2n_sks_first_gcc13_O2 = new_definition
 `s2n_sks_first_gcc13_O2 n (P:num->bool) =
    if ?i. i < n /\ P i then minimal i. i < n /\ P i else n`;;

let s2n_sks_code_gcc13_O2 = new_definition
 `s2n_sks_code_gcc13_O2 v i = (word(v DIV 2 EXP (16 * i)):int16)`;;

let s2n_sks_slot_gcc13_O2 = new_definition
 `s2n_sks_slot_gcc13_O2 (p0:int64) (p1:int64) (p2:int64) (p3:int64)
    (c0:int16) (c1:int16) (c2:int16) (c3:int16) (g:int16) =
    if p0 = word 0 then word 0
    else if c0 = g then p0
    else if p1 = word 0 then word 0
    else if c1 = g then p1
    else if p2 = word 0 then word 0
    else if c2 = g then p2
    else if p3 = word 0 then word 0
    else if c3 = g then p3
    else word 0`;;

let s2n_sks_index_gcc13_O2 = new_definition
 `s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 v n =
    s2n_sks_first_gcc13_O2 n
     (\i. ~(s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
             (s2n_sks_code_gcc13_O2 v i) = word 0))`;;

let s2n_sks_group_gcc13_O2 = new_definition
 `s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 v n =
    s2n_sks_code_gcc13_O2 v
     (s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 v n)`;;

let s2n_sks_kind_gcc13_O2 = new_definition
 `s2n_sks_kind_gcc13_O2 (bad:bool) (ckg:int64) (ckm:int64) (skg:int64)
    (fnd:bool) (cc:int64) (cideq:bool) =
    if bad then 0
    else if ~(ckg = word 0) then (if ckm = word 0 then 0 else 1)
    else if ~(skg = word 0) then 2
    else if fnd then (if ~(cc = word 0) /\ cideq then 3 else 4)
    else if cc = word 0 then 5 else 3`;;

(* ------------------------------------------------------------------------- *)
(* The predicate on the groups that the function leaves as the server's:     *)
(* the curve sc' and the hybrid group skg', with the client's shares cc and  *)
(* ckg. Exactly one is not NULL, and if a share was kept (kept, which are    *)
(* the kinds 1 and 3), it is that of the client.                             *)
(* ------------------------------------------------------------------------- *)

let s2n_sks_selected_gcc13_O2 = new_definition
 `s2n_sks_selected_gcc13_O2 (kept:bool) (sc':int64) (skg':int64)
    (cc:int64) (ckg:int64) <=>
    (sc' = word 0 <=> ~(skg' = word 0)) /\
    (kept
     ==> ~(cc = word 0) /\ sc' = cc /\ skg' = word 0 \/
         ~(ckg = word 0) /\ sc' = word 0 /\ skg' = ckg)`;;

let S2N_SKSEL_FIRST_PROPS = prove
 (`!n P. s2n_sks_first_gcc13_O2 n P <= n /\
         (!j. j < s2n_sks_first_gcc13_O2 n P ==> ~P j) /\
         (s2n_sks_first_gcc13_O2 n P < n ==> P(s2n_sks_first_gcc13_O2 n P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sks_first_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[MINIMAL]) THEN
    MESON_TAC[LT_IMP_LE; LT_TRANS];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    MESON_TAC[LE_REFL; LT_REFL]]);;

(* The slot of a group is a slot, and a group that is found has one *)

let S2N_SKSEL_SLOT_MEM = prove
 (`!p0 p1 p2 p3 c0 c1 c2 c3 g.
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g = word 0 \/
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g = p0 \/
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g = p1 \/
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g = p2 \/
     s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 g = p3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sks_slot_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SKSEL_FOUND_NZ = prove
 (`!p0 p1 p2 p3 c0 c1 c2 c3 idv n.
     s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv n < n
     ==> ~(s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
            (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv n) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_sks_group_gcc13_O2; s2n_sks_index_gcc13_O2] THEN
  MP_TAC(SPECL
   [`n:num`;
    `\i. ~(s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
            (s2n_sks_code_gcc13_O2 idv i) = word 0)`]
   S2N_SKSEL_FIRST_PROPS) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lemmas for a caller. S2N_SKSEL_SELECTED_GCC13_O2: with the            *)
(* hypotheses of the statement on a call that does not fail with a NULL KEM  *)
(* (kd is not 0), the server's curve and hybrid group that the function      *)
(* leaves satisfy the predicate above. S2N_SKSEL_SUPPORTED_GCC13_O2: if the  *)
(* preferred groups, the client's shares and the slots are all NULL or have  *)
(* a property sgrp (e.g. of being supported, as the ones that were recorded  *)
(* as mutually supported are), so have the groups that the function leaves.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SKSEL_SELECTED_GCC13_O2 = prove
 (`!(sc:int64) (skg:int64) (cc:int64) (ckg:int64) (ckm:int64) (gp:int64)
    (cnt:byte) idv (p0:int64) (p1:int64) (p2:int64) (p3:int64) (c0:int16)
    (c1:int16) (c2:int16) (c3:int16) (cid:int16) kd (x2:int64)
    (config:int64) (override:int64) (cpolicy:int64).
     ~(sc = word 0 <=> skg = word 0) /\ ~(config = word 0) /\
     ~(override = word 0 /\ cpolicy = word 0) /\
     kd = s2n_sks_kind_gcc13_O2
           ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/
            override = word 0 /\ cpolicy = word 0)
           ckg ckm skg
           (~(gp = word 0) /\
            s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val cnt) <
            val cnt)
           cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv
                      (val cnt)) /\
     x2 = s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
           (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val cnt)) /\
     ~(kd = 0)
     ==> s2n_sks_selected_gcc13_O2 (kd = 1 \/ kd = 3)
          (if kd = 1 \/ kd = 2 then word 0
           else if kd = 3 then cc else if kd = 4 then x2 else sc)
          (if kd = 1 then ckg
           else if kd = 3 \/ kd = 4 then word 0 else skg)
          cc ckg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val(cnt:byte)) <
    val cnt ==> ~(x2:int64 = word 0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(fun th ->
      if lhand(concl th) = `x2:int64` then SUBST1_TAC th else failwith "") THEN
    MATCH_MP_TAC S2N_SKSEL_FOUND_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(kd = 0)` THEN
  FIRST_X_ASSUM(fun th -> if lhand(concl th) = `kd:num` then
    SUBST1_TAC th else failwith "") THEN
  REWRITE_TAC[s2n_sks_kind_gcc13_O2; s2n_sks_selected_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ckg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `skg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ckm:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `~(gp:int64 = word 0) /\
     s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val(cnt:byte)) <
     val cnt` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `cc:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `cid:int16 = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
                   idv (val(cnt:byte))` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  ASM_MESON_TAC[]);;

let S2N_SKSEL_SUPPORTED_GCC13_O2 = prove
 (`!(sgrp:int64->bool) (sc:int64) (skg:int64) (cc:int64) (ckg:int64)
    (cnt:byte) idv (p0:int64) (p1:int64) (p2:int64) (p3:int64) (c0:int16)
    (c1:int16) (c2:int16) (c3:int16) kd (x2:int64).
     (sc = word 0 \/ sgrp sc) /\ (skg = word 0 \/ sgrp skg) /\
     (cc = word 0 \/ sgrp cc) /\ (ckg = word 0 \/ sgrp ckg) /\
     (p0 = word 0 \/ sgrp p0) /\ (p1 = word 0 \/ sgrp p1) /\
     (p2 = word 0 \/ sgrp p2) /\ (p3 = word 0 \/ sgrp p3) /\
     x2 = s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
           (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val cnt))
     ==> ((if kd = 1 \/ kd = 2 then word 0
           else if kd = 3 then cc else if kd = 4 then x2 else sc) = word 0 \/
          sgrp (if kd = 1 \/ kd = 2 then word 0
                else if kd = 3 then cc else if kd = 4 then x2 else sc)) /\
         ((if kd = 1 then ckg
           else if kd = 3 \/ kd = 4 then word 0 else skg) = word 0 \/
          sgrp (if kd = 1 then ckg
                else if kd = 3 \/ kd = 4 then word 0 else skg))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `x2:int64 = word 0 \/ sgrp x2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if lhand(concl th) = `x2:int64` then
      SUBST1_TAC th else failwith "") THEN
    MP_TAC(SPECL [`p0:int64`; `p1:int64`; `p2:int64`; `p3:int64`;
                  `c0:int16`; `c1:int16`; `c2:int16`; `c3:int16`;
                  `s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv
                    (val(cnt:byte))`] S2N_SKSEL_SLOT_MEM) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement. The frame has the thread-local variables, the stack and,   *)
(* for a connection, the fields that the outcomes set and those of the       *)
(* callee s2n_set_hello_retry_required.                                      *)
(* ------------------------------------------------------------------------- *)


let S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn config override cpolicy pol actual mode cv sv htype sm eds sc skg skm
   scv cc ckg ckm ckc gp cnt ids idv p0 p1 p2 p3 c0 c1 c2 c3 cid kd x2 pc
   returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word 144),144;
                 tlsb,libs2n_tls_size] /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ALL (nonoverlapping (pol,s2n_security_policy_size))
                     [word_sub stackpointer (word 144),144;
                      tlsb,libs2n_tls_size] /\
                    (~(gp = word 0)
                     ==> ALL (nonoverlapping
                               (gp,s2n_supported_group_preferences_size))
                          [word_sub stackpointer (word 144),144;
                           tlsb,libs2n_tls_size] /\
                         ALL (nonoverlapping (ids,2 * val cnt))
                          [word_sub stackpointer (word 144),144;
                           tlsb,libs2n_tls_size] /\
                         ALL (nonoverlapping (p0,2))
                          [word_sub stackpointer (word 144),144;
                           tlsb,libs2n_tls_size] /\
                         ALL (nonoverlapping (p1,2))
                          [word_sub stackpointer (word 144),144;
                           tlsb,libs2n_tls_size] /\
                         ALL (nonoverlapping (p2,2))
                          [word_sub stackpointer (word 144),144;
                           tlsb,libs2n_tls_size] /\
                         ALL (nonoverlapping (p3,2))
                          [word_sub stackpointer (word 144),144;
                           tlsb,libs2n_tls_size] /\
                         ALL (nonoverlapping (cc,2))
                          [word_sub stackpointer (word 144),144;
                           tlsb,libs2n_tls_size])))) /\
     (if override = word 0 then cpolicy else override) = pol /\
     kd = s2n_sks_kind_gcc13_O2
           ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/
            override = word 0 /\ cpolicy = word 0)
           ckg ckm skg
           (~(gp = word 0) /\
            s2n_sks_index_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val cnt) <
            val cnt)
           cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv
                      (val cnt)) /\
     x2 = s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3
           (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 c0 c1 c2 c3 idv (val cnt))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extensions_server_key_share_select) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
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
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s = eds /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_sks_server_curve))) s = sc /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_sks_server_group))) s = skg /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_sks_server_kem))) s = skm /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_sks_server_kem_curve))) s = scv /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_sks_client_curve))) s = cc /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_sks_client_group))) s = ckg /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_sks_client_kem))) s = ckm /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_sks_client_kem_curve))) s = ckc /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes64(word_add pol
                                     (word s2n_sks_policy_groups))) s =
                              gp /\
                              (~(gp = word 0)
                               ==> read (memory :> bytes8 gp) s = cnt /\
                                   read (memory :> bytes64(word_add gp
                                          (word s2n_sks_group_ids))) s =
                                   ids /\
                                   read (memory :> bytes(ids,2 * val cnt)) s =
                                   idv /\
                                   read (memory :> bytes64(word_add conn
                                          (word s2n_sks_curves))) s = p0 /\
                                   read (memory :> bytes64(word_add conn
                                          (word(s2n_sks_curves + 8)))) s =
                                   p1 /\
                                   read (memory :> bytes64(word_add conn
                                          (word(s2n_sks_curves + 16)))) s =
                                   p2 /\
                                   read (memory :> bytes64(word_add conn
                                          (word(s2n_sks_curves + 24)))) s =
                                   p3 /\
                                   read (memory :> bytes16(p0)) s =
                                   c0 /\
                                   read (memory :> bytes16(p1)) s =
                                   c1 /\
                                   read (memory :> bytes16(p2)) s =
                                   c2 /\
                                   read (memory :> bytes16(p3)) s =
                                   c3 /\
                                   read (memory :> bytes16 cc) s =
                                   cid)))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes64(word_add conn
                         (word s2n_sks_server_curve))) s =
                  (if kd = 1 \/ kd = 2 then word 0
                   else if kd = 3 then cc
                   else if kd = 4 then x2 else sc) /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_sks_server_group))) s =
                  (if kd = 1 then ckg
                   else if kd = 3 \/ kd = 4 then word 0 else skg) /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_sks_server_kem))) s =
                  (if kd = 1 then ckm
                   else if kd = 3 then word 0 else skm) /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_sks_server_kem_curve))) s =
                  (if kd = 1 then ckc
                   else if kd = 3 then word 0 else scv) /\
                  ((kd = 0 \/ kd = 1 \/ kd = 3 \/ val actual <= 33)
                   ==> read (memory :> bytes32(word_add conn
                          (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                       read (memory :> bytes32(word_add conn
                          (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                       read (memory :> bytes32(word_add conn
                          (word s2n_connection__early_data_state))) s =
                       eds) /\
                  (if sc = word 0 <=> skg = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word S2N_ERR_INVALID_SUPPORTED_GROUP_STATE
                   else if config = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_NULL
                   else if override = word 0 /\ cpolicy = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word S2N_ERR_INVALID_SECURITY_POLICY
                   else if kd = 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_NULL
                   else if kd = 1 \/ kd = 3 then
                     read X0 s = word 0
                   else if val actual <= 33 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word S2N_ERR_INVALID_HELLO_RETRY
                   else
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__handshake__handshake_type)))
                          s = word_or htype (word 16) /\
                     (if sm = word 1 then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32(word_add tlsb
                               (word tls_s2n_errno))) s = word S2N_ERR_SAFETY
                      else
                        read X0 s = word 0 /\
                        read (memory :> bytes32(word_add conn
                          (word s2n_connection__handshake__state_machine)))
                         s = word 2 /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__early_data_state))) s =
                        (if eds = word 1 then word 4 else eds)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_sks_server_curve),8);
                            memory :> bytes(word_add conn
                              (word s2n_sks_server_group),16);
                            memory :> bytes(word_add conn
                              (word s2n_sks_server_kem_curve),8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__handshake__handshake_type),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__handshake__state_machine),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__early_data_state),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;


let S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
