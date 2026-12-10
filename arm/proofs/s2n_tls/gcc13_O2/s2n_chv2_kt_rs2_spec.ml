(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The K/T lemma of the receive callbacks of the extensions of a             *)
(* ClientHello, with the verdicts of the key share callback fixed by the     *)
(* model: the variant RS2 of s2n_chv2_kt_spec.ml.                            *)
(*                                                                           *)
(* WHY. In s2n_chv2_kt_spec.ml the summary S2N_KT_RS of the key share        *)
(* callback (the type 2 of the table of the library) says that the curve of  *)
(* the client (the slot at 648) is the fold s2n_key_share_curve of the       *)
(* shares of the hello with SOME list of verdicts vc, one per share (?ks vc. *)
(* LENGTH vc = LENGTH ks /\ ..): which shares the library finds valid is     *)
(* left open. The proof of the handshake needs the verdicts of the model: a  *)
(* share (g,k) is valid iff tls_p_ptv P (tls_group_nid g) k, for the         *)
(* primitives P of the model.                                                *)
(*                                                                           *)
(* WHAT THIS FILE STATES. S2N_KT_RS2 is S2N_KT_RS with one more parameter    *)
(* P:tls_prims (after ptf) and four clauses changed. Type 2: the shares ks   *)
(* of the hello are those of its extension, and the curve of the client is   *)
(* the fold with the verdicts MAP (\(g,k). tls_p_ptv P (tls_group_nid g) k)  *)
(* ks; the KEM blobs of the client (784..855) and the slot of its KEM key    *)
(* (864) are not changed (in scope the policy has no KEM group). Type 3      *)
(* (signature_algorithms): the callback succeeds only if the list decodes or *)
(* is ignored, ~(s2n_get_sig_scheme_list (d 3) = NONE) (a list of more than  *)
(* 128 schemes does not decode and the callback fails). Type 4               *)
(* (server_name): the callback sets the name only if it is empty: if the     *)
(* first byte of the name at the entry is 0 it is afterwards the first byte  *)
(* of the name of the hello (when that decodes to a name that is not empty), *)
(* and if it is not 0 the name is unchanged (that the two agree at the       *)
(* second hello is for the lift: the comparison of the two hellos and        *)
(* s2n_int_fresh). The clauses of the other types are those of S2N_KT_RS     *)
(* (S2N_KT_RS2_EQ_RS of s2n_chv2_kt_rs2_proof.ml: equal for j <> 2, 3, 4).   *)
(* The invariant S2N_KT_INV02 has the same three changes (the curve of the   *)
(* client from the step 2 on, the decoding of the list from the step 4 on,   *)
(* as its last conjunct, the two facts of the name from the step 5 on) and   *)
(* so have the closure facts S2N_KT_CLOSURE2 (the decoding is their last     *)
(* conjunct). The lemmas INIT, STEP, REACH, PURE and CLOSURE are those of    *)
(* s2n_chv2_kt_spec.ml for the new relations, with names with 2 appended     *)
(* (S2N_KT_STEP2, ..) and one more argument P after ptf. The definitions     *)
(* that do not mention the summary are those of s2n_chv2_kt_spec.ml.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_spec.ml";;
needs "common/tls13_server_policy.ml";;

(* ------------------------------------------------------------------------- *)
(* S2N_KT_RS2: the summary relation of the receive callback of the type j,   *)
(* as S2N_KT_RS but for the key share callback (j = 2), whose curve of the   *)
(* client is the fold over the shares of the hello with the verdicts         *)
(* tls_p_ptv P (tls_group_nid g) k of the model (P: the primitives).         *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_RS2 = new_definition
 `S2N_KT_RS2 (mdr:num->int64->num->(byte)list->bool) (d:num->byte list)
    (nc:num) (cp:num->int64) (cid:num->int16)
    (csz:num->byte) (cnid:num->int32) (kv:num->int64->kex_obj option)
    (ptf:num->byte list->byte list) (P:tls_prims) (j:num) (c:num) (m:num)
    (c':num)
    (m':num) <=>
    j < 20 /\ ~(j = 15) /\ ~(j = 19) /\
    S2N_KT_SAME (S2N_KT_W j) c c' /\
    (j = 2 \/ m' = m) /\ mdr m' = mdr m /\
    (j = 0 ==> s2n_elp_bytes_gcc13_O2 c' 163 1 = 34) /\
    (j = 1
     ==> (!k. k < 4
              ==> S2N_KT_SLOTS c' k =
                  s2n_sg_curve_slot_gcc13_O2 nc cp cid
                   (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS c) k) /\
         ((?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r))
          ==> word(s2n_elp_bytes_gcc13_O2 c' 600 8):int64 =
              s2n_sg_curve_choice_gcc13_O2 nc
               (s2n_sg_curve_slot_gcc13_O2 nc cp cid (S2N_KT_GROUPS (d 1))
                 (S2N_KT_SLOTS c))) /\
         (s2n_get_supported_groups_gcc13_O2 (d 1) = NONE
          ==> s2n_elp_bytes_gcc13_O2 c' 600 8 =
              s2n_elp_bytes_gcc13_O2 c 600 8) /\
         (S2N_KT_KEMZ c ==> S2N_KT_KEMZ c')) /\
    (j = 2
     ==> (S2N_KT_KEMZ c ==> S2N_KT_KEMZ c') /\
         (word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0 /\
          word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0
          ==> (?ks. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                    word(s2n_elp_bytes_gcc13_O2 c' 648 8):int64 =
                    s2n_key_share_curve_gcc13_O2 nc cp cid csz
                     (S2N_KT_SLOTS c) (word 0)
                     (s2n_key_share_zip_gcc13_O2 ks
                       (MAP (\(g,k). tls_p_ptv P (tls_group_nid g) k) ks))) /\
              (!ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                      ==> S2N_KT_KEYS nc cp cid cnid kv ptf ks c' m')) /\
         (33 < val(word(s2n_elp_bytes_gcc13_O2 c 163 1):byte) /\
          bit 4 (word(s2n_elp_bytes_gcc13_O2 c 2028 4):int32)
          ==> !ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                     ==> LENGTH ks = 1) /\
         (s2n_elp_bytes_gcc13_O2 c' 2028 4 = s2n_elp_bytes_gcc13_O2 c 2028 4 \/
          s2n_elp_bytes_gcc13_O2 c' 2028 4 =
          val(word_or (word(s2n_elp_bytes_gcc13_O2 c 2028 4):int32)
                      (word 16))) /\
         (~(s2n_elp_bytes_gcc13_O2 c 4120 4 = 1)
          ==> s2n_elp_bytes_gcc13_O2 c' 4120 4 =
              s2n_elp_bytes_gcc13_O2 c 4120 4) /\
         s2n_elp_bytes_gcc13_O2 c' 784 72 =
         s2n_elp_bytes_gcc13_O2 c 784 72 /\
         s2n_elp_bytes_gcc13_O2 c' 864 8 =
         s2n_elp_bytes_gcc13_O2 c 864 8) /\
    (j = 3
     ==> (s2n_elp_bytes_gcc13_O2 c 1412 1 <= 128
          ==> s2n_elp_bytes_gcc13_O2 c' 1412 1 <= 128) /\
         (!ss r. s2n_get_sig_scheme_list_gcc13_O2 (d 3) = SOME(SOME ss,r)
                 ==> S2N_KT_SIGS ss c') /\
         ~(s2n_get_sig_scheme_list_gcc13_O2 (d 3) = NONE)) /\
    (j = 4
     ==> (s2n_elp_bytes_gcc13_O2 c 2383 1 = 0
          ==> s2n_elp_bytes_gcc13_O2 c' 2383 1 = 0) /\
         (~(s2n_elp_bytes_gcc13_O2 c' 2128 1 = 0)
          ==> ~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0) \/ ~(d 4 = [])) /\
         (!h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                ~(h = []) /\ LENGTH h < 256 /\
                s2n_elp_bytes_gcc13_O2 c 2128 1 = 0
                ==> word(s2n_elp_bytes_gcc13_O2 c' 2128 1):byte = HD h) /\
         (~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0)
          ==> s2n_elp_bytes_gcc13_O2 c' 2128 1 =
              s2n_elp_bytes_gcc13_O2 c 2128 1) /\
         (~(?h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256)
          ==> s2n_elp_bytes_gcc13_O2 c' 2128 1 =
              s2n_elp_bytes_gcc13_O2 c 2128 1)) /\
    (j = 5
     ==> ((?i. i < 256 /\
              (s2n_elp_bytes_gcc13_O2 c 2384 256 DIV 2 EXP (8 * i)) MOD
              256 = 0)
          ==> (?i. i < 256 /\
                   (s2n_elp_bytes_gcc13_O2 c' 2384 256 DIV 2 EXP (8 * i)) MOD
                   256 = 0))) /\
    ((j = 6 \/ j = 11 \/ j = 13 \/ j = 18)
     ==> S2N_KT_WORD c' = S2N_KT_WORD c)`;;

(* ------------------------------------------------------------------------- *)
(* The outcome of the call of the type j, for the summary RS2.               *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_OUT2 = new_definition
 `S2N_KT_OUT2 (mdr:num->int64->num->(byte)list->bool) (d:num->byte list)
    (nc:num) (cp:num->int64) (cid:num->int16)
    (csz:num->byte) (cnid:num->int32) (kv:num->int64->kex_obj option)
    (ptf:num->byte list->byte list) (P:tls_prims) (pt:num) (j:num) (c:num)
    (m:num)
    (c':num) (m':num) <=>
    if S2N_KT_PRES pt j
    then S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P j c m c' m'
    else S2N_KT_MS j c c' /\ m' = m`;;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop (as S2N_KT_INV0, with the verdicts of the model *)
(* in the curve of the client).                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INV02 = new_definition
 `S2N_KT_INV02 (d:num->byte list) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims)
    (pt:num) (i:num) (m:num) (c:num) <=>
    S2N_KT_SAME S2N_KT_WALL ccx c /\
    S2N_KT_WORD c = S2N_KT_WORD ccx /\
    s2n_elp_bytes_gcc13_O2 c 1412 1 <= 128 /\
    s2n_elp_bytes_gcc13_O2 c 2383 1 = 0 /\
    (?q. q < 256 /\
         (s2n_elp_bytes_gcc13_O2 c 2384 256 DIV 2 EXP (8 * q)) MOD 256 = 0) /\
    (1 <= i ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34) /\
    S2N_KT_CURS nc cp cid (S2N_KT_GROUPS (d 1)) c /\
    S2N_KT_CUR0 nc cp c /\ S2N_KT_KEMZ c /\
    (i <= 1 ==> !k. k < 4 ==> S2N_KT_SLOTS c k = S2N_KT_SLOTS ccx k) /\
    (2 <= i
     ==> !k. k < 4
             ==> S2N_KT_SLOTS c k =
                 s2n_sg_curve_slot_gcc13_O2 nc cp cid (S2N_KT_GROUPS (d 1))
                  (S2N_KT_SLOTS ccx) k) /\
    (i <= 1 ==> s2n_elp_bytes_gcc13_O2 c 600 8 =
                s2n_elp_bytes_gcc13_O2 ccx 600 8) /\
    (2 <= i
     ==> ((S2N_KT_PRES pt 1 /\
           (?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r))
           ==> word(s2n_elp_bytes_gcc13_O2 c 600 8):int64 =
               s2n_sg_curve_choice_gcc13_O2 nc
                (s2n_sg_curve_slot_gcc13_O2 nc cp cid (S2N_KT_GROUPS (d 1))
                  (S2N_KT_SLOTS ccx))) /\
          (~(S2N_KT_PRES pt 1 /\
             (?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r)))
           ==> s2n_elp_bytes_gcc13_O2 c 600 8 =
               s2n_elp_bytes_gcc13_O2 ccx 600 8))) /\
    (i <= 2 ==> s2n_elp_bytes_gcc13_O2 c 648 16 =
                s2n_elp_bytes_gcc13_O2 ccx 648 16) /\
    (3 <= i
     ==> (S2N_KT_PRES pt 2
          ==> ?ks. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                   word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 =
                   s2n_key_share_curve_gcc13_O2 nc cp cid csz
                    (S2N_KT_SLOTS c) (word 0)
                    (s2n_key_share_zip_gcc13_O2 ks
                      (MAP (\(g,k). tls_p_ptv P (tls_group_nid g) k) ks))) /\
         (~S2N_KT_PRES pt 2
          ==> word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0)) /\
    (!ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
            ==> S2N_KT_KEYS nc cp cid cnid kv ptf ks c m) /\
    (s2n_elp_bytes_gcc13_O2 c 2028 4 = s2n_elp_bytes_gcc13_O2 ccx 2028 4 \/
     s2n_elp_bytes_gcc13_O2 c 2028 4 =
     val(word_or (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32) (word 16))) /\
    (i <= 2 ==> s2n_elp_bytes_gcc13_O2 c 2028 4 =
                s2n_elp_bytes_gcc13_O2 ccx 2028 4) /\
    (i <= 17 ==> s2n_elp_bytes_gcc13_O2 c 4120 4 =
                 s2n_elp_bytes_gcc13_O2 ccx 4120 4) /\
    (18 <= i ==> s2n_elp_bytes_gcc13_O2 c 4120 4 = 2) /\
    s2n_elp_bytes_gcc13_O2 c 2088 1 = s2n_elp_bytes_gcc13_O2 ccx 2088 1 /\
    s2n_elp_bytes_gcc13_O2 c 2064 2 = s2n_elp_bytes_gcc13_O2 ccx 2064 2 /\
    (~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0)
     ==> ~(s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0) \/
         (S2N_KT_PRES pt 4 /\ ~(d 4 = []))) /\
    (3 <= i
     ==> (S2N_KT_PRES pt 2 /\
          bit 4 (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32)
          ==> !ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                     ==> LENGTH ks = 1)) /\
    (4 <= i
     ==> (S2N_KT_PRES pt 3
          ==> !ss r. s2n_get_sig_scheme_list_gcc13_O2 (d 3) = SOME(SOME ss,r)
                     ==> S2N_KT_SIGS ss c)) /\
    (i <= 4 ==> s2n_elp_bytes_gcc13_O2 c 2128 1 =
                s2n_elp_bytes_gcc13_O2 ccx 2128 1) /\
    (5 <= i
     ==> (!h r. S2N_KT_PRES pt 4 /\
                s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                ~(h = []) /\ LENGTH h < 256 /\
                s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0
                ==> word(s2n_elp_bytes_gcc13_O2 c 2128 1):byte = HD h) /\
         (~(s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0)
          ==> s2n_elp_bytes_gcc13_O2 c 2128 1 =
              s2n_elp_bytes_gcc13_O2 ccx 2128 1) /\
         (~(S2N_KT_PRES pt 4 /\
            ?h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256)
          ==> s2n_elp_bytes_gcc13_O2 c 2128 1 =
              s2n_elp_bytes_gcc13_O2 ccx 2128 1)) /\
    (4 <= i
     ==> (S2N_KT_PRES pt 3
          ==> ~(s2n_get_sig_scheme_list_gcc13_O2 (d 3) = NONE)))`;;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop with the bitmap.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INV2 = new_definition
 `S2N_KT_INV2 (d:num->byte list) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims)
    (pt:num) (i:num) (m:num) (c:num) <=>
    S2N_KT_INV02 d ccx nc cp cid csz cnid kv ptf P pt i m c /\
    S2N_KT_BM pt i c`;;

(* ------------------------------------------------------------------------- *)
(* The lemmas of the induction for RS2 (statements; proofs in                *)
(* s2n_chv2_kt_rs2_proof.ml): the state before the first call, one call of   *)
(* the loop, and the reachable states after i <= 20 calls.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INIT_STMT2 =
 `!d ccx nc cp cid csz cnid kv ptf P pt m n iana resp minv.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid
    ==> S2N_KT_INV2 d ccx nc cp cid csz cnid kv ptf P pt 0 m ccx`;;

let S2N_KT_STEP_STMT2 =
 `!(mdr:num->int64->num->(byte)list->bool) d ccx nc cp cid csz cnid kv ptf P
   pt n iana resp minv j m c m' c1.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    j < 20 /\ S2N_KT_INV2 d ccx nc cp cid csz cnid kv ptf P pt j m c /\
    s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt j m c m' c1
    ==> S2N_KT_INV2 d ccx nc cp cid csz cnid kv ptf P pt (SUC j) m' c1 /\
        mdr m' = mdr m`;;

let S2N_KT_REACH_STMT2 =
 `!(mdr:num->int64->num->(byte)list->bool) d ccx nc cp cid csz cnid kv ptf P
   pt n iana resp minv i m0 m' c'.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    i <= 20 /\
    s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt ccx m0 i m' c'
    ==> S2N_KT_INV2 d ccx nc cp cid csz cnid kv ptf P pt i m' c' /\
        mdr m' = mdr m0`;;

let S2N_KT_INIT2 = assume_spec S2N_KT_INIT_STMT2;;

let S2N_KT_STEP2 = assume_spec S2N_KT_STEP_STMT2;;

let S2N_KT_REACH2 = assume_spec S2N_KT_REACH_STMT2;;

(* ------------------------------------------------------------------------- *)
(* The K/T block for RS2 (see S2N_KT_PURE_STMT of s2n_chv2_kt_spec.ml).      *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_PURE_STMT2 =
 `!(mdr:num->int64->num->(byte)list->bool)
   (d:num->byte list) (ccx:num) (m:num) (n:num) (iana:num->int16)
   (resp:num->byte) (minv:num->int16) (pt:num) (ecnt:byte) (ecv:num->int64)
   (eids:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (P:tls_prims)
   (config:int64) (override:int64) (cpolicy:int64) (gp:int64) (cnt:byte)
   (idv:num).
    S2N_KT_HYP n iana resp minv d pt ccx (val ecnt) ecv eids
    ==> (forall m' ccp. s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO
        S2N_KT_WL S2N_KT_MW S2N_KT_MB (S2N_KT_RS2 mdr d (val ecnt) ecv eids
        csz cnid kv ptf P) pt ccx m n m' ccp ==> s2n_erg_keeps_gcc13_O2
        S2N_CHV2_KEEPS_LIST ccx ccp /\ word_and (word (s2n_elp_bytes_gcc13_O2
        ccp 0 4):int32) (word S2N_CHV2_WORD_KEEP) = word_and (word
        (s2n_elp_bytes_gcc13_O2 ccx 0 4):int32) (word S2N_CHV2_WORD_KEEP) /\
        mdr m' = mdr m /\
        (forall (sn:(byte)list) (flg:int32) (cv1:byte) (sv1:byte) (rf:byte)
        (htype2:int32) (a_cur:int64) (a_ptype:int32) (av0:byte) (sm:int32)
        (eds:int32) (sc:int64) (skg:int64) (skm:int64) (scv:int64) (cc:int64)
        (ckg:int64) (ckm:int64) (ckc:int64) (p0:int64) (p1:int64) (p2:int64)
        (p3:int64) (a_ss:(int16)list) (c1:num) (c2:num) (vmin:byte)
        (vact:byte) (d0:int16) (d1:int16) (d2:int16) (d3:int16) (cid:int16)
        (kd:num) (x2:int64). (LENGTH sn = 256 /\ num_of_bytelist sn =
        s2n_elp_bytes_gcc13_O2 ccp 2128 256) /\ word (s2n_elp_bytes_gcc13_O2
        ccp 0 4) = flg /\ word (s2n_elp_bytes_gcc13_O2 ccp 161 1) = cv1 /\
        word (s2n_elp_bytes_gcc13_O2 ccp 162 1) = sv1 /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 2056 1) = rf /\ s2n_elp_bytes_gcc13_O2 ccp
        912 3368 = c2 /\ word (s2n_elp_bytes_gcc13_O2 ccp 2028 4) = htype2 /\
        word (s2n_elp_bytes_gcc13_O2 ccp 1416 8) = a_cur /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 1152 4) = a_ptype /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 163 1) = av0 /\ s2n_elp_bytes_gcc13_O2 ccp
        4 900 = c1 /\ word (s2n_elp_bytes_gcc13_O2 ccp 2060 4) = sm /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 600 8) = sc /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 664 8) = skg /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 672 8) = skm /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 752 8) = scv /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 768 8) = ckg /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 776 8) = ckm /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 856 8) = ckc /\ word
        (s2n_elp_bytes_gcc13_O2 ccp 616 8) = p0 /\ word
        (s2n_elp_bytes_gcc13_O2 ccp (616 + 8) 8) = p1 /\ word
        (s2n_elp_bytes_gcc13_O2 ccp (616 + 16) 8) = p2 /\ word
        (s2n_elp_bytes_gcc13_O2 ccp (616 + 24) 8) = p3 /\
        s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH a_ss /\ (forall i. i <
        LENGTH a_ss ==> word (s2n_elp_bytes_gcc13_O2 ccp (1156 + 2 * i) 2) =
        EL i a_ss) /\ vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\ vact
        = (if val av0 <= 33 then vmin else av0) /\ d0 = S2N_CHV2_CURID ecnt
        ecv eids p0 /\ d1 = S2N_CHV2_CURID ecnt ecv eids p1 /\ d2 =
        S2N_CHV2_CURID ecnt ecv eids p2 /\ d3 = S2N_CHV2_CURID ecnt ecv eids
        p3 /\ cid = S2N_CHV2_CURID ecnt ecv eids cc /\ (s2n_sks_kind_gcc13_O2
        ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/ override = word
        0 /\ cpolicy = word 0) ckg ckm skg (~(gp = word 0) /\
        s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) < val
        cnt) cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val
        cnt)) = kd) /\ (s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
        (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2)
        ==> LENGTH a_ss <= 128 /\ (exists i. i < 256 /\ EL i sn = word 0) /\
        (exists i. i < 256 /\ (s2n_elp_bytes_gcc13_O2 ccp 2384 256 DIV 2 EXP
        (8 * i)) MOD 256 = 0) /\ val av0 = 34 /\ ALL (\p. p = word 0 \/
        (exists i. i < val ecnt /\ p = ecv i)) [p0; p1; p2; p3; cc]))`;;

let S2N_KT_PURE2 = assume_spec S2N_KT_PURE_STMT2;;

(* ------------------------------------------------------------------------- *)
(* The closure facts for RS2 (see S2N_KT_CLOSURE_STMT of                     *)
(* s2n_chv2_kt_spec.ml); the curve of the client is the fold with the        *)
(* verdicts of the model.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_CLOSURE_STMT2 =
 `!(mdr:num->int64->num->(byte)list->bool)
   (d:num->byte list) (ccx:num) (m:num) (n:num) (iana:num->int16)
   (resp:num->byte) (minv:num->int16) (pt:num) (ecnt:byte) (ecv:num->int64)
   (eids:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (P:tls_prims).
    S2N_KT_HYP n iana resp minv d pt ccx (val ecnt) ecv eids
    ==> !m' ccp.
          s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL
           S2N_KT_MW S2N_KT_MB
           (S2N_KT_RS2 mdr d (val ecnt) ecv eids csz cnid kv ptf P) pt ccx m n
             m'
           ccp
          ==> s2n_elp_bytes_gcc13_O2 ccp 4120 4 = 2 /\
              (s2n_elp_bytes_gcc13_O2 ccp 2028 4 =
               s2n_elp_bytes_gcc13_O2 ccx 2028 4 \/
               s2n_elp_bytes_gcc13_O2 ccp 2028 4 =
               val(word_or (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32)
                           (word 16))) /\
              s2n_elp_bytes_gcc13_O2 ccp 2088 1 =
              s2n_elp_bytes_gcc13_O2 ccx 2088 1 /\
              s2n_elp_bytes_gcc13_O2 ccp 2064 2 =
              s2n_elp_bytes_gcc13_O2 ccx 2064 2 /\
              S2N_KT_KEMZ ccp /\
              S2N_KT_CURS (val ecnt) ecv eids (S2N_KT_GROUPS (d 1)) ccp /\
              (!k. k < 4
                   ==> S2N_KT_SLOTS ccp k =
                       s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids
                        (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS ccx) k) /\
              ((S2N_KT_PRES pt 1 /\
                (?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r))
                ==> word(s2n_elp_bytes_gcc13_O2 ccp 600 8):int64 =
                    s2n_sg_curve_choice_gcc13_O2 (val ecnt)
                     (s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids
                       (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS ccx))) /\
               (~(S2N_KT_PRES pt 1 /\
                  (?gs r. s2n_get_supported_groups_gcc13_O2 (d 1) =
                          SOME(gs,r)))
                ==> s2n_elp_bytes_gcc13_O2 ccp 600 8 =
                    s2n_elp_bytes_gcc13_O2 ccx 600 8)) /\
              (S2N_KT_PRES pt 2
               ==> ?ks. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                        word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 =
                        s2n_key_share_curve_gcc13_O2 (val ecnt) ecv eids
                         csz (S2N_KT_SLOTS ccp) (word 0)
                         (s2n_key_share_zip_gcc13_O2 ks
                           (MAP (\(g,k). tls_p_ptv P (tls_group_nid g) k) ks)))
                             /\
              (~S2N_KT_PRES pt 2
               ==> word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 = word 0) /\
              (!ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                      ==> S2N_KT_KEYS (val ecnt) ecv eids cnid kv ptf ks ccp
                           m') /\
              (~(s2n_elp_bytes_gcc13_O2 ccp 2128 1 = 0)
               ==> ~(s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0) \/
                   (S2N_KT_PRES pt 4 /\ ~(d 4 = []))) /\
              (S2N_KT_PRES pt 2 /\
               bit 4 (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32)
               ==> !ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
                          ==> LENGTH ks = 1) /\
              (S2N_KT_PRES pt 3
               ==> !ss r. s2n_get_sig_scheme_list_gcc13_O2 (d 3) =
                          SOME(SOME ss,r)
                          ==> S2N_KT_SIGS ss ccp) /\
              (!h r. S2N_KT_PRES pt 4 /\
                     s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                     ~(h = []) /\ LENGTH h < 256 /\
                     s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0
                     ==> word(s2n_elp_bytes_gcc13_O2 ccp 2128 1):byte =
                         HD h) /\
              (~(s2n_elp_bytes_gcc13_O2 ccx 2128 1 = 0)
               ==> s2n_elp_bytes_gcc13_O2 ccp 2128 1 =
                   s2n_elp_bytes_gcc13_O2 ccx 2128 1) /\
              (~(S2N_KT_PRES pt 4 /\
                 ?h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                       ~(h = []) /\ LENGTH h < 256)
               ==> s2n_elp_bytes_gcc13_O2 ccp 2128 1 =
                   s2n_elp_bytes_gcc13_O2 ccx 2128 1) /\
              (!j. j < 20 /\ ~(j = 14)
                   ==> (ODD(s2n_elp_bytes_gcc13_O2 ccp 83 3 DIV
                            2 EXP s2n_extension_id_gcc13_O2 (iana j)) <=>
                        S2N_KT_PRES pt j)) /\
              s2n_elp_bytes_gcc13_O2 ccp 2383 1 = 0 /\
              (S2N_KT_PRES pt 3
               ==> ~(s2n_get_sig_scheme_list_gcc13_O2 (d 3) = NONE))`;;

let S2N_KT_CLOSURE2 = assume_spec S2N_KT_CLOSURE_STMT2;;
