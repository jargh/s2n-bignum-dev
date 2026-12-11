(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statements of the read driver s2n_handshake_read_io that are proved   *)
(* in their files without a call of prove on the statement, or before the    *)
(* statement was assumed, discharged from those proofs:                      *)
(*                                                                           *)
(*  - S2N_RIO_T22_CFG_REGS_STMT (s2n_rio_t22_cfg_spec.ml): a frame of the    *)
(*    registers keeps s2n_cfg_ok. It is proved by prove in                   *)
(*    s2n_rio_t21_geom_proof.ml (S2N_RIO_T22_CFG_REGS_PROVED), which the     *)
(*    link loads before the spec that assumes it, so the proof was not       *)
(*    recorded for the contract.                                             *)
(*  - S2N_RIO_T22_STMT (s2n_rio_stmts_spec.ml): the piece of the driver for  *)
(*    a handshake record (the call of s2n_handshake_message_process). The    *)
(*    proof file s2n_rio_t22_proof.ml builds the theorem on the goal stack   *)
(*    and binds S2N_RIO_T22 to the result of top_thm.                        *)
(*  - S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT          *)
(*    (s2n_handshake_read_io_spec.ml): the theorem of the driver itself, the *)
(*    result of top_thm in s2n_handshake_read_io_proof.ml.                   *)
(* A theorem made by top_thm is not recorded as the proof of the assumed     *)
(* statement; this file proves each statement from its theorem (no tactic    *)
(* work), and the link records it. The hypotheses are those of the           *)
(* theorems: the statements of the pieces and of the callees.                *)
(*                                                                           *)
(* In the link: after the entry of s2n_handshake_read_io_proof.ml.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t22_cfg_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_read_io_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_geom_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t22_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_read_io_proof.ml";;

let S2N_RIO_T22_CFG_REGS_DISCHARGED = prove
 (S2N_RIO_T22_CFG_REGS_STMT,
  ACCEPT_TAC S2N_RIO_T22_CFG_REGS_PROVED);;

let S2N_RIO_T22_DISCHARGED = prove
 (S2N_RIO_T22_STMT,
  ACCEPT_TAC S2N_RIO_T22);;

let S2N_HANDSHAKE_READ_IO_DISCHARGED = prove
 (S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  ACCEPT_TAC S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* each contract has a recorded proof (fails loudly, in the log of the link) *)
let () = List.iter (fun (n,t) ->
  match relative_find_contract t with
    Some(s,p,_) when aconv s t && !p <> [] -> ()
  | _ -> failwith (n ^ ": the proof is not recorded"))
  ["S2N_RIO_T22_CFG_REGS_STMT",S2N_RIO_T22_CFG_REGS_STMT;
   "S2N_RIO_T22_STMT",S2N_RIO_T22_STMT;
   "S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT",
   S2N_HANDSHAKE_READ_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT];;
