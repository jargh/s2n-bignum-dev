(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The K/T lemmas of s2n_chv2_kt_spec.ml with the WEAK form of the curves    *)
(* recorded at the entry (names S2N_KW_...).                               *)
(*                                                                           *)
(* WHY. The lemmas of s2n_chv2_kt_spec.ml need, in the invariant of the      *)
(* loop and in its hypotheses, that each of the four curves recorded in the  *)
(* connection (the slots at 616 + 8k) is NULL or a curve of the preferences  *)
(* of the policy whose code is among the groups of THIS hello                *)
(* (S2N_KT_CURS). That is a fact of the first hello, but at the second hello *)
(* (after a HelloRetryRequest) the curves are those recorded for the first   *)
(* hello, whose groups need not be those of the second one: the machine of   *)
(* the design accepts such a second hello (the library rejects it after the  *)
(* loop by its comparison of the two hellos), and the invariant of the       *)
(* handler cannot say more. The K/T block of the statements of the chain     *)
(* (s2n_process_client_hello_gen_spec.ml, s2n_client_hello_recv_gen_spec.ml) *)
(* has no such hypothesis, and what it claims about the curves is the weak   *)
(* form: each recorded curve (and the curve of the client) is NULL or one of *)
(* the preferences.                                                          *)
(*                                                                           *)
(* WHAT THIS FILE STATES. The same definitions and lemmas for the weak form  *)
(* of the curves: S2N_KW_CURS keeps the first part of S2N_KT_CURS (a slot is *)
(* NULL, or the curve k of the preferences, k < nc) and drops its membership *)
(* in the groups; the invariant, the hypotheses of the lemmas and the lemmas *)
(* INIT, STEP, REACH and PURE (the facts of the K/T block that do not need   *)
(* the membership) are those of s2n_chv2_kt_spec.ml with S2N_KW_CURS. The    *)
(* closure facts (S2N_KT_CLOSURE) need the membership and stay with the      *)
(* strong form. The file is generated from s2n_chv2_kt_spec.ml: the          *)
(* definitions and statements that depend on S2N_KT_CURS, copied under the   *)
(* names S2N_KW_*; the proofs are in s2n_chv2_kw_proof.ml.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The definitions and the statements.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_CURS = new_definition
 `S2N_KW_CURS (nc:num) (cp:num->int64) (cid:num->int16) (gs:int16 list)
    (c:num) <=>
    !k. k < 4
        ==> word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8):int64 = word 0 \/
            (k < nc /\
             word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8) = cp k)`;;

let S2N_KW_ENTRY = new_definition
 `S2N_KW_ENTRY (ccx:num) (nc:num) (cp:num->int64) (cid:num->int16)
    (gs:int16 list) <=>
    nc <= 4 /\
    s2n_elp_bytes_gcc13_O2 ccx 83 3 = 0 /\
    s2n_elp_bytes_gcc13_O2 ccx 1412 1 <= 128 /\
    s2n_elp_bytes_gcc13_O2 ccx 2383 1 = 0 /\
    (?q. q < 256 /\
         (s2n_elp_bytes_gcc13_O2 ccx 2384 256 DIV 2 EXP (8 * q)) MOD
         256 = 0) /\
    S2N_KW_CURS nc cp cid gs ccx /\
    word(s2n_elp_bytes_gcc13_O2 ccx 648 8):int64 = word 0 /\
    word(s2n_elp_bytes_gcc13_O2 ccx 656 8):int64 = word 0 /\
    S2N_KT_KEMZ ccx /\
    (s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 0 \/
     s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 2)`;;

let S2N_KW_INV0 = new_definition
 `S2N_KW_INV0 (d:num->byte list) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (pt:num) (i:num) (m:num) (c:num) <=>
    S2N_KT_SAME S2N_KT_WALL ccx c /\
    S2N_KT_WORD c = S2N_KT_WORD ccx /\
    s2n_elp_bytes_gcc13_O2 c 1412 1 <= 128 /\
    s2n_elp_bytes_gcc13_O2 c 2383 1 = 0 /\
    (?q. q < 256 /\
         (s2n_elp_bytes_gcc13_O2 c 2384 256 DIV 2 EXP (8 * q)) MOD 256 = 0) /\
    (1 <= i ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34) /\
    S2N_KW_CURS nc cp cid (S2N_KT_GROUPS (d 1)) c /\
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
          ==> ?ks vc. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                      LENGTH vc = LENGTH ks /\
                      word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 =
                      s2n_key_share_curve_gcc13_O2 nc cp cid csz
                       (S2N_KT_SLOTS c) (word 0)
                       (s2n_key_share_zip_gcc13_O2 ks vc)) /\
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
                ~(h = []) /\ LENGTH h < 256
                ==> word(s2n_elp_bytes_gcc13_O2 c 2128 1):byte = HD h) /\
         (~(S2N_KT_PRES pt 4 /\
            ?h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256)
          ==> s2n_elp_bytes_gcc13_O2 c 2128 1 =
              s2n_elp_bytes_gcc13_O2 ccx 2128 1))`;;

let S2N_KW_INV = new_definition
 `S2N_KW_INV (d:num->byte list) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (pt:num) (i:num) (m:num) (c:num) <=>
    S2N_KW_INV0 d ccx nc cp cid csz cnid kv ptf pt i m c /\
    S2N_KT_BM pt i c`;;

let S2N_KW_HYP = new_definition
 `S2N_KW_HYP (n:num) (iana:num->int16) (resp:num->byte) (minv:num->int16)
    (d:num->byte list) (pt:num) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) <=>
    S2N_KT_STATIC n iana resp minv /\ S2N_KT_TABLE d pt /\
    S2N_KW_ENTRY ccx nc cp cid (S2N_KT_GROUPS (d 1))`;;

let S2N_KW_INIT_STMT =
 `!d ccx nc cp cid csz cnid kv ptf pt m n iana resp minv.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid
    ==> S2N_KW_INV d ccx nc cp cid csz cnid kv ptf pt 0 m ccx`;;

let S2N_KW_STEP_STMT =
 `!(mdr:num->int64->num->(byte)list->bool) d ccx nc cp cid csz cnid kv ptf
   pt n iana resp minv j m c m' c1.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\
    j < 20 /\ S2N_KW_INV d ccx nc cp cid csz cnid kv ptf pt j m c /\
    s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt j m c m' c1
    ==> S2N_KW_INV d ccx nc cp cid csz cnid kv ptf pt (SUC j) m' c1 /\
        mdr m' = mdr m`;;

let S2N_KW_REACH_STMT =
 `!(mdr:num->int64->num->(byte)list->bool) d ccx nc cp cid csz cnid kv ptf
   pt n iana resp minv i m0 m' c'.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\
    i <= 20 /\
    s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt ccx m0 i m' c'
    ==> S2N_KW_INV d ccx nc cp cid csz cnid kv ptf pt i m' c' /\
        mdr m' = mdr m0`;;

let S2N_KW_INIT = assume_spec S2N_KW_INIT_STMT;;

let S2N_KW_STEP = assume_spec S2N_KW_STEP_STMT;;

let S2N_KW_REACH = assume_spec S2N_KW_REACH_STMT;;

let S2N_KW_PURE_STMT =
 `!(mdr:num->int64->num->(byte)list->bool)
   (d:num->byte list) (ccx:num) (m:num) (n:num) (iana:num->int16)
   (resp:num->byte) (minv:num->int16) (pt:num) (ecnt:byte) (ecv:num->int64)
   (eids:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (config:int64) (override:int64) (cpolicy:int64) (gp:int64) (cnt:byte)
   (idv:num).
    S2N_KW_HYP n iana resp minv d pt ccx (val ecnt) ecv eids
    ==> (forall m' ccp. s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO
        S2N_KT_WL S2N_KT_MW S2N_KT_MB (S2N_KT_RS mdr d (val ecnt) ecv eids
        csz cnid kv ptf) pt ccx m n m' ccp ==> s2n_erg_keeps_gcc13_O2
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

let S2N_KW_PURE = assume_spec S2N_KW_PURE_STMT;;
