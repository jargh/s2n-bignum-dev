(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_HSL_CH_KEMB (s2n_hsl_ch_kemb_spec.ml): the blobs of the      *)
(* client's KEM groups and the key slot of its group stay zero in the loop   *)
(* of the callbacks: S2N_KT_KEMB_ALL for the number n of calls, which        *)
(* S2N_KT_HYP bounds by 20.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kemb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_rs2_proof.ml";;

let S2N_HSL_CH_KEMB = prove
 (S2N_HSL_CH_KEMB_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n:num <= 20` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_HYP n iana resp minv d pt ccx nc cp cid` THEN
    REWRITE_TAC[S2N_KT_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`;
                `d:num->byte list`; `ccx:num`; `nc:num`;
                `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `P:tls_prims`; `pt:num`;
                `n:num`; `iana:num->int16`; `resp:num->byte`;
                `minv:num->int16`; `m0:num`; `n:num`; `m':num`; `c':num`]
               S2N_KT_KEMB_ALL) THEN
  ASM_REWRITE_TAC[]);;
