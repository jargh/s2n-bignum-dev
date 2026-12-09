(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TRANSPORT OF THE KEY EXCHANGE BYTE OF THE SUITES of the policy from   *)
(* the entry state s0 of the handler of the ClientHello to the exit state s1 *)
(* of the chain of s2n_establish_session (a continuation of                  *)
(* s2n_hsl_ch_transport_spec.ml, for the lemma of the choices).              *)
(*                                                                           *)
(* A suite of the policy (104 bytes at the pointer cs i) holds, at the       *)
(* offset 32, the pointer to its key exchange object, a structure of the     *)
(* image whose first byte is the flag that the choice of the signature       *)
(* scheme reads (bit 0: the exchange is ephemeral). The ghost kx_i of the    *)
(* lift is that pointer taken from the bytes csv i of the suite (as the      *)
(* functions s2n_sca_kex and s2n_sca_effv of the selection of the cipher     *)
(* suite compute it: the bytes of the suite itself for the protocol version  *)
(* word 0), and eph j is the byte read at kx_j at the entry state.           *)
(*                                                                           *)
(* S2N_HCT_KX_G says that the byte at kx_i has the same value at the exit    *)
(* state for each suite i of the policy whose pointer is not NULL. The       *)
(* argument: the pointer is the one that s2n_pol_suite_regions lists with a  *)
(* region of one byte (a member of s2n_pol_regions, since the suite is in    *)
(* the list of suites of the policy), the policy is static                   *)
(* (s2n_pol_static: every region of that list is in the image or in its      *)
(* data), and the image and its data are apart from the frame of the chain   *)
(* (S2N_HCT_STATIC_KEPT). The hypotheses are those of S2N_HCT_SUITE_G (the   *)
(* chain of reads from the connection to the array of suites at s0, the      *)
(* ghosts cs and csv as functions of the state at s0), s2n_pol_static at s0  *)
(* and the ghost eph. It does not need S2N_HCP_AGREE: nothing is read from   *)
(* the connection at s1.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_keptp_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_cipher_as_server_spec.ml";;

let S2N_HCT_KX_G_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64) (cp:int64)
   (ncs:int16) (suites:int64) (cs:num->int64) (csv:num->num)
   (eph:num->byte).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_pol_static pc conn s0 /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 8))) s0 = cp /\
    read (memory :> bytes16 cp) s0 = ncs /\
    read (memory :> bytes64 (word_add cp (word 8))) s0 = suites /\
    (\j. read (memory :> bytes64 (word_add suites (word (8 * j)))) s0) = cs /\
    (\i. read (memory :> bytes (cs i,104)) s0) = csv /\
    (\j. read (memory :> bytes8 (s2n_sca_kex_gcc13_O2
           (s2n_sca_effv_gcc13_O2 (word 0:byte) csv csv j))) s0) = eph
    ==> !i. i < val ncs /\
            ~(s2n_sca_kex_gcc13_O2
                (s2n_sca_effv_gcc13_O2 (word 0:byte) csv csv i) = word 0)
            ==> read (memory :> bytes8 (s2n_sca_kex_gcc13_O2
                  (s2n_sca_effv_gcc13_O2 (word 0:byte) csv csv i))) s1 =
                eph i`;;

(* ------------------------------------------------------------------------- *)
(* The statement as an assumed theorem (until the proof of                   *)
(* s2n_hsl_ch_transport2_proof.ml is linked).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_KX_G = assume_spec S2N_HCT_KX_G_STMT;;
