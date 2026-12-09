(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PREMISE OF THE PIECE T23 OF s2n_handshake_read_io (assumed).          *)
(*                                                                           *)
(* An application data record (type 23) is an error of the handshake unless  *)
(* the connection expects early data (bit 9 of the first word of the         *)
(* connection: early_data_expected, then s2n_early_data_validate_recv) or    *)
(* renegotiates (bit 3 of the flags byte at offset 2056: the renegotiation   *)
(* flag, then s2n_renegotiate_validate): with both flags clear the code      *)
(* reports S2N_ERR_BAD_MESSAGE. The configuration of the statements has      *)
(* neither (the two flags are only set by the early data and the             *)
(* renegotiation code, which s2n_cfg_ok excludes) but the invariant does     *)
(* not say so yet (reported to the owner of the invariant): the two flags    *)
(* are the premise of this piece, in the form in which the code reads them,  *)
(* from the state of s2n_rio_rdok. The lemma is proved from the definitions  *)
(* when s2n_cfg_ok has the two conjuncts.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;

let S2N_RT23_BITS_STMT =
 `!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) stackpointer g
    (ty:byte) (d:byte list) (p:bool) (k:num) (hb:byte list) (h':H) s.
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr
       live stackpointer g ty d p k hb h' s
     ==> ~bit 9 (read (memory :> bytes32 conn) s) /\
         ~bit 3 (read (memory :> bytes8 (word_add conn (word 2056))) s)`;;

let S2N_RT23_BITS = assume_spec S2N_RT23_BITS_STMT;;
