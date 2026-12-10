(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAIL L972 OF THE WRITE PASS OF s2n_negotiate_impl FOR THE             *)
(* SERVERHELLO: the label lemma S2N_IMW_L972_A2 (the case A2 of              *)
(* s2n_l972_cases.ml), proved from the glue theorem S2N_L972_GLUE2           *)
(* (s2n_l972_sh_spec.ml) with the tactics of s2n_l972_sh_lift_lib.ml.        *)
(*                                                                           *)
(* The proof introduces the ghost values of the entry state, splits on the   *)
(* case (the event in flight is the ServerHello of the server, the secrets   *)
(* of the type 2), instantiates the glue at them (the blocks of the          *)
(* connection, of the hashes, of the crypto parameters, of the configuration *)
(* and of the blobs of handshake.io and out are carved out of the model of   *)
(* the allocator; the contract of the key schedule is that of the server's   *)
(* handshake key (2,0)) and proves the two goals of the lift: the goal after *)
(* the call (the postcondition and the frame of the lemma from those of the  *)
(* glue, at its three exits) and the entry goal (the hypotheses and the      *)
(* precondition of the glue from the invariant at the entry). The goal after *)
(* the call is proved first.                                                 *)
(*                                                                           *)
(* The theorem has as hypotheses the statements assumed in the spec files    *)
(* that it needs: the glue S2N_L972_GLUE2, the blindness lemmas              *)
(* S2N_L972SH_BLIND2 and S2N_L972SH_BLIND2_CFG, the static facts of          *)
(* s2n_l972_statics.ml and the contracts of the callees.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_lift_lib.ml";;

let S2N_IMW_L972_A2 = prove(S2N_IMW_L972_A2_STMT,
  l972sa_intro_tac THEN l972sa_case_tac s2n_l972_case_a2 "s2n_l972_case_a2"
    THEN
  l972sh_statics0_tac THEN l972sa_env_unfold_tac THEN l972sh_ghost_tac THEN
  (fun g -> HSL_LIFT_TAC (l972sh_gth ()) g) THEN
  (CONJ_TAC THENL [ALL_TAC; l972sh_after_tac]) THEN l972sh_entry_tac);;
