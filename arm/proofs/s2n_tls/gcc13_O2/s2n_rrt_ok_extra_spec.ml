(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: four facts of the head       *)
(* state that the invariant does not give and that the outcomes in which a   *)
(* record is opened need (assumed here, reported to the owner of the         *)
(* invariant, like S2N_RRT_HEAD_EXTRA of s2n_rrt_stmts_spec.ml):             *)
(*  - the null cipher is used only with the initial parameters: the parse   *)
(*    block p is the pointer initial. The cipher of the secure block (the    *)
(*    suite after the ServerHello) is an AEAD cipher, which the invariant    *)
(*    says through the contexts of the AEAD objects but not through the      *)
(*    cipher object of the suite: with the null cipher and the secure block, *)
(*    the parse would write the sequence number that s2n_rel_rec counts      *)
(*    (the owner of the invariant adds two static facts of the library:      *)
(*    no static suite but the null suite has the null record algorithm, and  *)
(*    no static record algorithm but the null one has the null cipher);      *)
(*  - the number of the protected records read is less than 2^64 (the        *)
(*    counter wire_bytes_in counts the bytes modulo 2^64, and the sequence   *)
(*    number of the record layer, 8 bytes, is the count of protected         *)
(*    records: the model uses the count as a number; an exit class X14 of    *)
(*    the statement of the driver, TLS_N_PROT_FITS_OF_VIEW, gives it);       *)
(*  - the fragment of a record starts at the offset 5 of the block of        *)
(*    buffer_in, as s2n_int_bufs asks of the stuffer in (its data pointer   *)
(*    is the block plus 5): the block has room for the record after the    *)
(*    header (5 + len <= bsize1: the exit class X11 of the driver, in its  *)
(*    tightened form) and, when the header is complete at the start, the    *)
(*    view of in that is rewound is at 5 (brc - (iw - ir) = 5: s2n_srv_in_  *)
(*    rel gives brc = 5 + iw, and the invariant is to give ir = 0);         *)
(*  - the digest contexts of the handshake hashes (the pointers stored in    *)
(*    the object at conn + 1912 at the offsets 32, 88, ..., 368 and 472) are *)
(*    different from the two contexts ictx and octx of the record MAC of the *)
(*    null cipher (the contexts of s2n_hmac_keyed are distinct from each     *)
(*    other and the hashes object has its own, but nothing says that the    *)
(*    two groups are apart: the frame of the digest functions, s2n_hmac_     *)
(*    frame, keeps the relations of every context but those two).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_outcomes_spec.ml";;

let rrt_ok_ctx (off:int) : string =
  "read (memory :> bytes64 (word_add (read (memory :> bytes64 (word_add \
   conn (word 1912))) s) (word " ^ string_of_int off ^ "))) s";;

let rrt_ok_extra_tm : term =
  rrt_parse
   ("(c = word (pc + 1017784) \
      ==> p = read (memory :> bytes64 (word_add conn (word 168))) s) /\\ \
     s2n_rio_nprot (tls_g_ri g) < 2 EXP 64 /\\ \
     5 + val len <= val bsize1 /\\ \
     (val hwc = 5 ==> val brc - (val iw - val ir) = 5) /\\ \
     (c = word (pc + 1017784) \
      ==> " ^ String.concat " /\\ "
        (map (fun off -> "~(" ^ rrt_ok_ctx off ^ " = ictx) /\\ ~(" ^
                         rrt_ok_ctx off ^ " = octx)")
             [472; 32; 88; 144; 200; 256; 312; 368]) ^ ")");;

let S2N_RRT_OK_EXTRA_STMT =
  let body = mk_imp(list_mk_conj rrt_common_prem,rrt_ok_extra_tm) in
  list_mk_forall(frees body,body);;

let () =
  if frees S2N_RRT_OK_EXTRA_STMT <> [] then
    failwith "s2n_rrt_ok_extra_spec: frees";;

let S2N_RRT_OK_EXTRA = assume_spec S2N_RRT_OK_EXTRA_STMT;;
