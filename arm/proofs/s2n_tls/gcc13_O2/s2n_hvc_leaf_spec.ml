(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The leaf of the key share callback of the ClientHello chain with the      *)
(* verdicts of the library: the statements that s2n_hvc_leaf_proof.ml uses   *)
(* to prove the leaf 0 at the type 2 for the summary S2N_KT_RS2 (the         *)
(* statement S2N_HVC_STMT of s2n_chv2_kt_inst_rs2_spec.ml) from the          *)
(* generalized contract of s2n_client_key_share_recv_gen_hvc_spec.ml.        *)
(*                                                                           *)
(*  - S2N_HVC_I2_STMT is the statement of the leaf 0 for any type i (as      *)
(*    S2N_CHV2_CBL0_RS2_STMT) with the extra hypothesis i = 2: the stages of *)
(*    the proofs of the leaves, which read the type as a variable, apply to  *)
(*    it, and the statement of the leaf at the type 2 follows by             *)
(*    instantiating i.                                                       *)
(*  - THE GAPS, three facts that the invariant of the ClientHello chain      *)
(*    gave only in part, in the form of the ghost extraction lemmas of       *)
(*    s2n_chv2_cbl_gaps_spec.ml (the invariant and the ghost equations of    *)
(*    the entry as antecedent); they are proved in s2n_hvc_leaf_proof.ml:    *)
(*      S2N_HVC_GAP_VC   the seven contracts of AWS-LC for the decoding of   *)
(*                       the points with the verdict ptv, at the window of   *)
(*                       the small class (3072 bytes), for the decoder kko   *)
(*                       and the size of the points tls_nid_share_size: the  *)
(*                       conjunct s2n_lib_vcs of the environment s2n_srv_    *)
(*                       env_lib (D1b-xiv, H-NOFAIL);                        *)
(*      S2N_HVC_GAP_SSZ  the share size byte (offset 16) of the structures   *)
(*                       of the four static curves of the image: 32 for      *)
(*                       X25519, 65, 97 and 133 for the NIST curves (the     *)
(*                       last four conjuncts of s2n_lib_static_tab, D1b-     *)
(*                       xiv);                                               *)
(*      S2N_HVC_GAP_KEMB the client's KEM blobs and KEM key slot are zero at *)
(*                       the entry of the handler of the ClientHello: the    *)
(*                       last conjunct of s2n_int_fresh (D1b-xv, item 4),    *)
(*                       whose premise, that the trace without its last      *)
(*                       message has no ServerHello, holds for the shapes    *)
(*                       of the trace at a ClientHello (S2N_HCP_MS_SHAPE of  *)
(*                       s2n_hsl_ch_parts_spec.ml, from the view of the      *)
(*                       trace and the next event of the entry).             *)
(*    The block of the message of the hello, the data of its raw copy, is    *)
(*    not NULL (the contracts of malloc and free of the allocator with the   *)
(*    block carved out need it): it is the last conjunct of S2N_CHV2_PARSED  *)
(*    (D1b-xv), a hypothesis of the leaf, and no lemma of the invariant at   *)
(*    the entry (the allocation can fail there): it was the gap              *)
(*    S2N_HVC_GAP_MD, assumed here until D1b-xv.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_hvc_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The leaf 0 with the type i = 2 as a hypothesis.                           *)
(* ------------------------------------------------------------------------- *)

let s2n_hvc_add_i2 (tm:term) : term =
  let cnt = ref 0 in
  let rec go t =
    match t with
      Comb(Comb(Const("==>",_),a),b)
        when is_conj a && (try lhand a = `i < n` with Failure _ -> false) ->
        incr cnt; mk_imp(mk_conj(`i = 2`,a),b)
    | Comb(u,v) -> let u' = go u in let v' = go v in mk_comb(u',v')
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> t in
  let t' = go tm in
  if !cnt <> 1 then failwith "s2n_hvc_add_i2: the antecedent i < n /\\ .."
  else t';;

let S2N_HVC_I2_STMT = s2n_hvc_add_i2 S2N_CHV2_CBL0_RS2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The gaps.                                                                 *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "data_s2n_ecc_curve_x25519");;

let S2N_HVC_GAP_VC_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_lib_vc (imp:string->int64) (ea:int64) (el:num) (ev:num) 3072
      (ka:int64) (kl:num) (kv:num->int64->kex_obj option) (kko:num->M)
      (pt:tls_ptf) (ptv:num->byte list->bool) tls_nid_share_size`];;

let S2N_HVC_GAP_SSZ_STMT =
  s2n_hsl_ch_mk_lemma []
   [`read (memory :> bytes8(word(pc + data_s2n_ecc_curve_x25519 + 16)))
          (s:armstate) = word 32 /\
     read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp256r1 + 16)))
          (s:armstate) = word 65 /\
     read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp384r1 + 16)))
          (s:armstate) = word 97 /\
     read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp521r1 + 16)))
          (s:armstate) = word 133`];;

(* S2N_HVC_GAP_KEMB is a fact about the connection at the entry of the       *)
(* handler (the ghost c0e: the bytes of the connection): the client's KEM    *)
(* blobs (the three of 24 bytes at 784, 808 and 832) and the slot of its KEM *)
(* key (864) are zero, at the first hello and at the second one after a      *)
(* HelloRetryRequest.                                                        *)

let S2N_HVC_GAP_KEMB_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_elp_bytes_gcc13_O2 (c0e:num) 784 72 = 0 /\
     s2n_elp_bytes_gcc13_O2 c0e 864 8 = 0`];;

let () =
  if exists (fun t -> frees t <> [])
       [S2N_HVC_I2_STMT; S2N_HVC_GAP_VC_STMT; S2N_HVC_GAP_SSZ_STMT;
        S2N_HVC_GAP_KEMB_STMT]
  then failwith "s2n_hvc_leaf: free variables in a statement";;
