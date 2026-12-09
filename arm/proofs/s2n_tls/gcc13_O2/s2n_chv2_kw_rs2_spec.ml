(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The K/T lemmas of s2n_chv2_kt_rs2_spec.ml with the WEAK form of the       *)
(* curves recorded at the entry (names S2N_KW_..2).                          *)
(*                                                                           *)
(* The weak form S2N_KW_CURS of s2n_chv2_kw_spec.ml (a recorded curve is     *)
(* NULL or one of the preferences, without the membership in the groups of   *)
(* this hello) with the summary S2N_KT_RS2 of s2n_chv2_kt_rs2_spec.ml: the   *)
(* invariant, the hypotheses and the lemmas INIT, STEP, REACH and PURE of    *)
(* s2n_chv2_kw_spec.ml, with the verdicts of the model in the clause of the  *)
(* curve of the client and one more argument P after ptf. The names are      *)
(* those of s2n_chv2_kw_spec.ml with 2 appended. The file is generated from  *)
(* s2n_chv2_kw_spec.ml.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_rs2_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop for RS2 with the weak form of the curves        *)
(* (S2N_KW_CURS): as S2N_KW_INV0 with the verdicts of the model.             *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_INV02 = new_definition
 `S2N_KW_INV02 (d:num->byte list) (ccx:num) (nc:num) (cp:num->int64)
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

let S2N_KW_INV2 = new_definition
 `S2N_KW_INV2 (d:num->byte list) (ccx:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims)
    (pt:num) (i:num) (m:num) (c:num) <=>
    S2N_KW_INV02 d ccx nc cp cid csz cnid kv ptf P pt i m c /\
    S2N_KT_BM pt i c`;;

(* ------------------------------------------------------------------------- *)
(* The lemmas INIT, STEP, REACH and PURE for RS2 and the weak curves.        *)
(* ------------------------------------------------------------------------- *)

let S2N_KW_INIT_STMT2 =
 `!d ccx nc cp cid csz cnid kv ptf P pt m n iana resp minv.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid
    ==> S2N_KW_INV2 d ccx nc cp cid csz cnid kv ptf P pt 0 m ccx`;;

let S2N_KW_STEP_STMT2 =
 `!(mdr:num->int64->num->(byte)list->bool) d ccx nc cp cid csz cnid kv ptf P
   pt n iana resp minv j m c m' c1.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\
    j < 20 /\ S2N_KW_INV2 d ccx nc cp cid csz cnid kv ptf P pt j m c /\
    s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt j m c m' c1
    ==> S2N_KW_INV2 d ccx nc cp cid csz cnid kv ptf P pt (SUC j) m' c1 /\
        mdr m' = mdr m`;;

let S2N_KW_REACH_STMT2 =
 `!(mdr:num->int64->num->(byte)list->bool) d ccx nc cp cid csz cnid kv ptf P
   pt n iana resp minv i m0 m' c'.
    S2N_KW_HYP n iana resp minv d pt ccx nc cp cid /\
    i <= 20 /\
    s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt ccx m0 i m' c'
    ==> S2N_KW_INV2 d ccx nc cp cid csz cnid kv ptf P pt i m' c' /\
        mdr m' = mdr m0`;;

let S2N_KW_INIT2 = assume_spec S2N_KW_INIT_STMT2;;

let S2N_KW_STEP2 = assume_spec S2N_KW_STEP_STMT2;;

let S2N_KW_REACH2 = assume_spec S2N_KW_REACH_STMT2;;

let S2N_KW_PURE_STMT2 =
 `!(mdr:num->int64->num->(byte)list->bool)
   (d:num->byte list) (ccx:num) (m:num) (n:num) (iana:num->int16)
   (resp:num->byte) (minv:num->int16) (pt:num) (ecnt:byte) (ecv:num->int64)
   (eids:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
   (P:tls_prims)
   (config:int64) (override:int64) (cpolicy:int64) (gp:int64) (cnt:byte)
   (idv:num).
    S2N_KW_HYP n iana resp minv d pt ccx (val ecnt) ecv eids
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

let S2N_KW_PURE2 = assume_spec S2N_KW_PURE_STMT2;;
