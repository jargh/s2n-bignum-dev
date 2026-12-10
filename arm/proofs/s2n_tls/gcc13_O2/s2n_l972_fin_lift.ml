(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAIL L972 OF THE WRITE PASS OF s2n_negotiate_impl FOR THE FINISHED    *)
(* MESSAGE OF THE SERVER: the label lemma S2N_IMW_L972_C (the case C of      *)
(* s2n_l972_cases.ml), proved from the glue theorem S2N_L972_GLUE3           *)
(* (s2n_l972_fin_spec.ml) with the tactics of s2n_l972_fin_lift_lib.ml.      *)
(*                                                                           *)
(* The proof introduces the ghost values of the entry state, splits on the   *)
(* case (the event in flight is the Finished of the server, the secrets of   *)
(* the type 3), instantiates the glue at them (the blocks of the connection, *)
(* of the hashes, of the crypto parameters, of the configuration and of the  *)
(* blobs of handshake.io and out are carved out of the model of the          *)
(* allocator; the contract of the key schedule is that of the server's       *)
(* keys (3,0) and (2,1)) and proves the two goals of the lift: the goal      *)
(* after the call (the postcondition and the frame of the lemma from those   *)
(* of the glue, at its three exits) and the entry goal (the hypotheses and   *)
(* the precondition of the glue from the invariant at the entry). The goal   *)
(* after the call is proved first.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_fin_lift_lib.ml";;

let S2N_IMW_L972_C = prove(S2N_IMW_L972_C_STMT,
  l972fa_intro_tac THEN l972fa_case_tac s2n_l972_case_c "s2n_l972_case_c" THEN
  l972fn_statics0_tac THEN l972fa_env_unfold_tac THEN l972fa_ghost_tac THEN
  (fun g -> HSL_LIFT_TAC l972fn_gth g) THEN
  (CONJ_TAC THENL [ALL_TAC; l972fn_after_tac]) THEN l972fn_entry_tac);;
