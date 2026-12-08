(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statement of s2n_handshake_is_complete (s2n_handshake_is_complete_    *)
(* spec.ml: read its header for what the function does), with two more       *)
(* variables x6 and x7 (the last two) and the registers X6 and X7 kept: the  *)
(* function computes in X0 to X5 only (and the flags), and callers whose     *)
(* code keeps a value in X6 or X7 across the call (the test of the loop of   *)
(* s2n_negotiate_impl: X6 is the handshake type, W7 the state machine, read  *)
(* before the call and used at the top of the loop) need that: the committed *)
(* statement leaves X6 and X7 to the frame of the calling convention. The    *)
(* statement is built from the committed one (the same precondition,         *)
(* postcondition and frame, each with X6 = x6 /\ X7 = x7 added).             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_spec.ml";;

let S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  let stmt =
    S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  let ext f =
    let s,b = dest_abs f in
    mk_abs(s, mk_conj(b, vsubst [s,`s:armstate`]
      `read X6 s = x6 /\ read X7 s = x7`)) in
  let ens' = list_mk_comb(c,[el 0 args; ext(el 1 args); ext(el 2 args);
                             el 3 args]) in
  list_mk_forall(vs @ [`x6:int64`; `x7:int64`], mk_imp(hyp,ens'));;

let () =
  if frees S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_HANDSHAKE_IS_COMPLETE_X67_..._STMT: free variables";;

let S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
