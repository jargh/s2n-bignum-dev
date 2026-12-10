(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blobs of the client's KEM groups (conn + 784, 72 bytes) and the key   *)
(* slot of its group (conn + 864, 8 bytes) after the callbacks of a          *)
(* ClientHello (D1b-xv, item 4 of s2n_int_fresh: the last conjunct of the    *)
(* invariant gives them zero at the entry of a hello and asks for them at   *)
(* its exit): if they are zero in the state ccx at which the loop of the    *)
(* callbacks starts, they are zero in every state that the loop reaches,    *)
(* whatever the verdicts of the primitives and the contents of AWS-LC's      *)
(* region: the receive callbacks and the functions for the missing           *)
(* extensions write elsewhere, and the key share callback has the clause     *)
(* that they are unchanged in the summary S2N_KT_RS2.                        *)
(*                                                                           *)
(* The lemma is S2N_KT_KEMB_ALL of s2n_chv2_kt_rs2_proof.ml for the number n *)
(* of calls of the loop, whose bound n <= 20 is that of S2N_KT_HYP; it is   *)
(* proved in s2n_hsl_ch_kemb_proof.ml. The glue of the lift of the handler   *)
(* (s2n_hsl_ch_glue.ml) applies it to the reachability fact of the post of   *)
(* s2n_client_hello_recv.                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_rs2_spec.ml";;

let S2N_HSL_CH_KEMB_STMT =
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
    (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
    (P:tls_prims) pt n (iana:num->int16) (resp:num->byte) (minv:num->int16)
    m0 m' c'.
     S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
     s2n_elp_bytes_gcc13_O2 ccx 784 72 = 0 /\
     s2n_elp_bytes_gcc13_O2 ccx 864 8 = 0 /\
     s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
      S2N_KT_MB (S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P) pt ccx m0 n m'
      c'
     ==> s2n_elp_bytes_gcc13_O2 c' 784 72 = 0 /\
         s2n_elp_bytes_gcc13_O2 c' 864 8 = 0`;;

let () = if frees S2N_HSL_CH_KEMB_STMT <> [] then
  failwith "s2n_hsl_ch_kemb_spec: free variables in the statement";;

let S2N_HSL_CH_KEMB = assume_spec S2N_HSL_CH_KEMB_STMT;;
