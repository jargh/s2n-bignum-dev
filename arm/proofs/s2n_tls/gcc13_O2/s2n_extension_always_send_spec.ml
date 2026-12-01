(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_always_send(conn) in the image, the should_send callback of *)
(* the extension types that are sent whenever the other conditions of        *)
(* s2n_extension_send hold: it ignores its argument and returns true (1, a   *)
(* C bool). The statement is the contract of the should_send callbacks of    *)
(* s2n_extension_send_spec.ml with the result true, for any bytes cc of the  *)
(* connection. The function uses no stack and writes no memory.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;

let () = ignore(layout "s2n_extension_always_send");;

let S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc.
     s2n_extension_send_should_send_contract_gcc13_O2
      (word(pc + s2n_extension_always_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc T`;;

let S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
