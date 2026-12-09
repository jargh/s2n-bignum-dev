(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Monotonicity in the window of stack for the contracts of RAND_public_     *)
(* bytes and nanosleep, and for the contract of s2n_public_random: as in     *)
(* s2n_skmono_spec.ml and s2n_skmono2_spec.ml, the contract for a window sk  *)
(* gives the contract for every larger window w. The environment of the     *)
(* top-level theorem has the first two at the small window (s2n_lib_small   *)
(* of toplevel_env.ml, window 3072) and the third at the same window         *)
(* (s2n_lib_rng); the error blinding of the connection takes them at 3904   *)
(* and 4016 bytes (its stack region of 4096 bytes less its frame and the     *)
(* 112 bytes of s2n_public_random).                                          *)
(*                                                                           *)
(* The contract of s2n_public_random (s2n_public_random_contract_ek.ml) has  *)
(* the contract of RAND_public_bytes for the same window as an antecedent,   *)
(* which gets weaker as the window grows, so that the lemma for it takes     *)
(* the contract of RAND_public_bytes for the smaller window as an extra      *)
(* hypothesis (the environment has it). These are lemmas about the           *)
(* definitions of the contracts, with no code; the statements (S2N_SKM3_..._ *)
(* STMT) are proved in s2n_skmono3_proof.ml, which the users need (they have *)
(* the type variable K of the contracts, so they cannot be assumed as        *)
(* specs).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_public_random_contract_ek.ml";;

let S2N_SKM3_RAND_PUBLIC_BYTES_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (ko:num->K).
     sk <= w /\ rand_public_bytes_contract f ea el ev sk ka kl ko
     ==> rand_public_bytes_contract f ea el ev w ka kl ko`;;

let S2N_SKM3_NANOSLEEP_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num).
     sk <= w /\ nanosleep_contract f ea el ev sk
     ==> nanosleep_contract f ea el ev w`;;

let S2N_SKM3_PUBLIC_RANDOM_EK_MONO_STMT =
 `!(f:int64) (pc:num) (tga:int64) (rpf:int64) (sk:num) (w:num) (ka:int64)
    (kl:num) (ko:num->K) (tlsb:int64) (ea:int64) (el:num) (ev:num).
     sk <= w /\
     rand_public_bytes_contract rpf ea el ev sk ka kl ko /\
     s2n_public_random_contract_ek_gcc13_O2 f pc tga rpf sk ka kl ko tlsb ea
       el ev
     ==> s2n_public_random_contract_ek_gcc13_O2 f pc tga rpf w ka kl ko tlsb
          ea el ev`;;
