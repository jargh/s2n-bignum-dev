(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the fact of the head state   *)
(* that the invariant does not give and that the outcomes in which a record  *)
(* is opened need (assumed here, reported to the owner of the invariant,     *)
(* like S2N_RRT_HEAD_EXTRA of s2n_rrt_stmts_spec.ml):                        *)
(*  - the null cipher is used only with the initial parameters: the parse    *)
(*    block p is the pointer initial. The cipher of the secure block (the    *)
(*    suite after the ServerHello) is an AEAD cipher, which the invariant    *)
(*    says through the contexts of the AEAD objects but not through the      *)
(*    cipher object of the suite: with the null cipher and the secure block, *)
(*    the parse would write the sequence number that s2n_rel_rec counts.     *)
(*    The static facts of the library that D1b-xiv has (no static suite but  *)
(*    the null suite has the null record algorithm, no static record         *)
(*    algorithm but the null one has the null cipher, the secure block has a *)
(*    static suite) give it once the pointers cs, ra and c are tied to the   *)
(*    static tables; they are not yet (the record algorithm of a suite is a  *)
(*    relocated slot).                                                       *)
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
