(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PREMISE OF THE PIECE T23 OF s2n_handshake_read_io, PROVED.            *)
(*                                                                           *)
(* S2N_RT23_BITS_STMT of s2n_rio_t23_spec.ml: the state of s2n_rio_rdok has  *)
(* the flag early_data_expected (bit 9 of the first word of the connection,  *)
(* bit 1 of the byte at offset 1) and the flag renegotiation (bit 3 of the   *)
(* byte at offset 2056) clear. They are the last two conjuncts of            *)
(* s2n_cfg_ok (D1b-xii of the invariant), which the memory part of rdok      *)
(* (s2n_rio_recm, s2n_drv_mem_mid) has. The first flag is read as a word by  *)
(* the code and as a byte by s2n_cfg_ok: the word is the join of the bytes.  *)
(*                                                                           *)
(* The lemma S2N_RT23_BITS_PROVED has the statement of the assumed lemma     *)
(* S2N_RT23_BITS and no hypothesis; it needs the definitions of s2n_cfg_ok   *)
(* with the two conjuncts, so the file is loaded after them.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t23_spec.ml";;

let S2N_RT23_BITS_PROVED = prove(S2N_RT23_BITS_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_rdok; s2n_rio_recm; s2n_drv_mem_mid; s2n_cfg_ok;
              LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT; BIT_WORD_JOIN; DIMINDEX_8;
                DIMINDEX_16; DIMINDEX_32; ARITH] THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;
