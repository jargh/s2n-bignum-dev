(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE READ SET OF THE HANDSHAKE HASHES (s2n_int_hashes) and the lemma that  *)
(* a state which agrees with another on it has the part of the invariant.    *)
(*                                                                           *)
(* s2n_int_hashes reads: the pointer hs to the handshake hashes in the       *)
(* connection and the flags of the required hash algorithms (the bytes 1 to  *)
(* 7 of the array), the 496 bytes at hs (the eight hash states of 56 bytes   *)
(* each, whose fields are the implementation, the algorithm, the flag, the   *)
(* number of bytes absorbed and the context; the contexts are the pointers   *)
(* at the offset 32 of each state), the slice of the table of the digest     *)
(* algorithms of the image (72 bytes), the cipher suite of the connection    *)
(* (s2n_conn_suite: the secure parameters, the suite and its IANA value:     *)
(* the roots of the connection and s2n_fp_suite) and, as the last region,    *)
(* the memory of AWS-LC, whose contents the digest contexts are decoded      *)
(* from (the decoders of the contexts are parameters of the part). Since     *)
(* D1b-xii the part also reads the pointer to the initial crypto parameters  *)
(* and the first 472 bytes of them (the 432 bytes of their record MAC, a    *)
(* keyed HMAC of the algorithm NONE whose four digest contexts are objects   *)
(* of AWS-LC, start at the offset 40: the region begins at the pointer, as   *)
(* the sub-regions of the tactics need; it is written with the offset 0 for  *)
(* the classification of the pointers).                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_agr.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__hashes";
   "s2n_connection__handshake__required_hash_algs"; "data_s2n_evp_mds";
   "s2n_handshake_hashes_size"];;

(* ----------------------------------------------------------------------- *)
(* THE READ SET.                                                           *)
(* ----------------------------------------------------------------------- *)

let s2n_fpl_hashes_c = new_definition
 `s2n_fpl_hashes_c (pc:num) (conn:int64) (s:armstate) : (int64#num)list =
    let hs = read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s in
    let ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    APPEND
     [word_add conn (word s2n_connection__handshake__hashes),8;
      hs,s2n_handshake_hashes_size;
      word_add conn (word s2n_connection__initial),8;
      word_add ini (word 0),472;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 1)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 2)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 3)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 4)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 5)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 6)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 7)),1;
      word(pc + data_s2n_evp_mds),72]
     (APPEND (s2n_fpl_roots conn s) (s2n_fp_suite conn s))`;;

let s2n_fpl_hashes = new_definition
 `s2n_fpl_hashes (pc:num) (ka:int64) (kl:num) (conn:int64) (s:armstate) :
    (int64#num)list =
    APPEND (s2n_fpl_hashes_c pc conn s) [ka,kl]`;;

(* ----------------------------------------------------------------------- *)
(* THE AGREEMENT LEMMA.                                                    *)
(* ----------------------------------------------------------------------- *)

let S2N_AGR_HASHES_IFF = prove
 (`!pc mds mdr ka kl P (conn:int64) ms fl (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_hashes pc ka kl conn s) s s'
     ==> (s2n_int_hashes pc mds mdr ka kl P conn ms fl s' <=>
          s2n_int_hashes pc mds mdr ka kl P conn ms fl s)`,
  S2N_AGR_LEAF_TAC
    [s2n_fpl_hashes; s2n_fpl_hashes_c; s2n_fpl_roots; s2n_fp_suite]
    [s2n_int_hashes; s2n_handshake_hashes_gcc13_O2;
     s2n_hash_state_gcc13_O2; s2n_handshake_hashes_ctxs_gcc13_O2;
     s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
     s2n_conn_suite; ALL]
    [S2N_AGREE_BE16]);;

let S2N_AGREE_HASHES = prove
 (`!pc mds mdr ka kl P (conn:int64) ms fl (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_hashes pc ka kl conn s) s s'
     ==> (s2n_int_hashes pc mds mdr ka kl P conn ms fl s
          ==> s2n_int_hashes pc mds mdr ka kl P conn ms fl s')`,
  MESON_TAC[S2N_AGR_HASHES_IFF]);;
