(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ DRIVER: *)
(* the facts about the state of the call that the hypotheses and the         *)
(* precondition of the callee ask and that the head invariant, as it is,     *)
(* does not give (S2N_RRS_HEAD_EXTRA: assumed, and reported to the owner of  *)
(* the invariant). They are the facts of S2N_RRT_HEAD_EXTRA of the other     *)
(* piece of the call (s2n_rrt_stmts_spec.ml), which says them for the        *)
(* streams that are not of the special classes: none of them is about the    *)
(* stream, so that the statement here is that one with the state of the      *)
(* call of this piece (the precondition of s2n_rrs_call_stmts_spec.ml) in    *)
(* place of its premise. In the variables of the callee and its defined      *)
(* ghosts (the kTLS receive flag is clear; the cursor of buffer_in is the    *)
(* number of header bytes when the header is not complete; the cipher        *)
(* suite, the record algorithm and the cipher in use are static objects of   *)
(* the image; the null cipher is a stream cipher, with a version of the      *)
(* record that is not SSLv3; its MAC is a keyed HMAC state, and any other    *)
(* cipher is an AEAD cipher object of AES-GCM or ChaCha20-Poly1305 with the  *)
(* flags that the record layer sets and an object of AWS-LC's table).        *)
(* The seven witnesses are those of the callee's instance.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_stmts_spec.ml";;

(* the conjuncts of the hypotheses and of the precondition of the callee     *)

let rrs_hyp_cs = conjuncts rrs_t2hyp;;
let rrs_pre_cs = conjuncts rrs_pre_s;;

let () = if rrs_ws <> rrt_ws then
  failwith "s2n_rrs_ant_spec: the witnesses of the two instances differ";;

let S2N_RRS_HEAD_EXTRA_STMT =
  let body =
    mk_imp(list_mk_conj [s2n_rio_hyps; rrs_mid_tm; rrs_defs_conj],
           list_mk_exists(rrs_ws,rrt_he_body)) in
  list_mk_forall(frees body,body);;

let () = if frees S2N_RRS_HEAD_EXTRA_STMT <> [] then
  failwith "S2N_RRS_HEAD_EXTRA_STMT has frees";;

let S2N_RRS_HEAD_EXTRA = assume_spec S2N_RRS_HEAD_EXTRA_STMT;;
