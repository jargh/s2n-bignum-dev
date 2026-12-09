(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PARTS OF THE HEAD INVARIANT THAT READ THE BLOCKS OF THE HEAP, AFTER A *)
(* SHORT READ: the stored ClientHello (s2n_int_ch), the heap part of the     *)
(* head invariant (s2n_mp_heap_k: the blocks that the connection owns, the   *)
(* configuration and the certificates, the foreign regions that the          *)
(* invariant reads) and the state of handshake.io (s2n_srv_io_state: the     *)
(* bytes of its blob) at the state after the call of s2n_read_full_record    *)
(* that returns before the header of the record is complete                  *)
(* (s2n_rrs_bhead_lemmas.ml has the parts that read the fields of the        *)
(* stuffers). The statement is proved in s2n_rrs_kx5_proof.ml, from the      *)
(* zone of the read (s2n_rio_kzone.ml).                                      *)
(*                                                                           *)
(* The hypotheses are those of S2N_RRS_KBF_AGR (s2n_rrs_rdf_lemmas.ml: the   *)
(* state before and the agreement premise: the bytes outside the regions     *)
(* that the call writes, except the free bytes of the allocator, are those   *)
(* of the state before), with the three pieces of the connection that this   *)
(* outcome keeps besides (the stuffer `in`, the status of the record and the *)
(* version bytes of the first record), the flags byte of buffer_in (which    *)
(* the cursors share a region with), the state of handshake.io and the empty *)
(* flight at the state before (the head invariant), and the new value of     *)
(* the blob of buffer_in: the one that the call allocated (the connection    *)
(* had none: a block of the heap h', apart from the live blocks of h) or the *)
(* old one. The conclusion is at the state after the call, for the heap h'   *)
(* (whose live blocks are those of h and possibly the new block).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_bhead_lemmas.ml";;

let rrs_kx5_caseab =
  rrs_bh5_caseab_tm
   " /\\ ALL (\\q:int64#num. ~(FST q = nd) /\\
                          nonoverlapping (nd,16384) q)
            ((live:H->(int64#num)list) (h:H))" "";;

let rrs_kx5_kept3 =
 `ALL (\r:int64#num. read (memory :> bytes r) (s':armstate) =
                    read (memory :> bytes r) (s:armstate))
      [word_add (conn:int64) (word 1712),40; word_add conn (word 1792),4;
       word_add conn (word 3585),2]`;;

let S2N_RRS_KX5_STMT =
  list_mk_forall(rrs_kbf_vars0 @ [rrs_kbf_sv; `nd:int64`],
    mk_imp(list_mk_conj
      ([rrs_kbf_hy] @ conjuncts rrs_kbf_ante @
       [`tls_g_fl (g:tls_ghost) = []`;
        `s2n_srv_io_state (conn:int64) (tls_g_fl g) (tls_g_hb g)
           (s:armstate)`;
        rrs_agr_tm; rrs_kx5_kept3; rrs_bh5_f1708; rrs_kx5_caseab]),
     `s2n_int_ch (conn:int64) (live:H->(int64#num)list) (h':H)
        (tls_ev_msgs (APPEND (tls_g_tr g') (tls_g_fl g'))) (s':armstate) /\
      s2n_mp_heap_k pc cfg conn live h'
        (tls_ev_msgs (APPEND (tls_g_tr g') (tls_g_fl g'))) s' /\
      s2n_srv_io_state conn (tls_g_fl g') (tls_g_hb g') s'`));;

let () = if frees S2N_RRS_KX5_STMT <> [] then
  failwith ("S2N_RRS_KX5_STMT has frees: " ^
    String.concat " "
      (map (fun v -> fst(dest_var v)) (frees S2N_RRS_KX5_STMT)));;

let S2N_RRS_KX5 = assume_spec S2N_RRS_KX5_STMT;;
