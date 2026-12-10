(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the fact of the head state   *)
(* that the outcomes in which a record is opened need (a statement assumed   *)
(* here, as the callers of the outcomes use it; it is proved from the head   *)
(* invariant in s2n_rrt_ok_extra_proof.ml, which rebinds the name):          *)
(*  - the null cipher is used only with the initial parameters: the parse    *)
(*    block p is the pointer initial. The cipher of the secure block (the    *)
(*    suite after the ServerHello) is an AEAD cipher: the suite of the       *)
(*    secure block is a static suite of the image with a known IANA value    *)
(*    (s2n_int_choice), so not the null suite (s2n_int_suite, the tables     *)
(*    s2n_lib_static_tab), the record algorithm of a static suite other than *)
(*    the null one is a static record algorithm other than the null one      *)
(*    (s2n_lib_init), and the cipher of such an algorithm is not the null    *)
(*    cipher (the last conjunct of s2n_lib_static_tab).                      *)
(* The other facts that the proofs of the outcomes need are derived from the *)
(* invariant: the room of the fragment and the offset 5 of the view of in    *)
(* (5 + len <= bsize1 from the exit class X11 and the size 16384 of a block  *)
(* of buffer_in; brc - (iw - ir) = 5 from s2n_srv_in_rel), the number of     *)
(* the protected records read (below 2^64 outside the exit class X14), and   *)
(* that the digest contexts of the handshake hashes are none of the four     *)
(* contexts of the keyed MAC state of the null cipher (B2 of s2n_int_hashes, *)
(* with the contexts that a keyed state stores).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_outcomes_spec.ml";;

let rrt_ok_ctx (off:int) : string =
  "read (memory :> bytes64 (word_add (read (memory :> bytes64 (word_add \
   conn (word 1912))) s) (word " ^ string_of_int off ^ "))) s";;

let rrt_ok_extra_tm : term =
  rrt_parse
   "c = word (pc + 1017784) \
    ==> p = read (memory :> bytes64 (word_add conn (word 168))) s";;

let S2N_RRT_OK_EXTRA_STMT =
  let body = mk_imp(list_mk_conj rrt_common_prem,rrt_ok_extra_tm) in
  list_mk_forall(frees body,body);;

let () =
  if frees S2N_RRT_OK_EXTRA_STMT <> [] then
    failwith "s2n_rrt_ok_extra_spec: frees";;

let S2N_RRT_OK_EXTRA = assume_spec S2N_RRT_OK_EXTRA_STMT;;
