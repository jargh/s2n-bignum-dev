(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The code and read-only data of s2n-tls's libs2n.so compiled by gcc 13.3   *)
(* with -O2 (see s2n_tls/README.md), as one image, cut into chunks as in     *)
(* utils/s2n_tls_image.ml. All the theorems about the image assume that it   *)
(* is loaded at an address pc that is a multiple of 4096, as the dynamic     *)
(* loader does, and that it does not wrap around the end of the address      *)
(* space, i.e. pc + libs2n_size <= 2 EXP 64. A function f in it is then at   *)
(* pc + f, with the names for the addresses and sizes in the binary that are *)
(* listed in layout.ml, and offsets.ml gives the offsets of the fields of    *)
(* the structures and the error codes of this build.                         *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/layout.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/offsets.ml";;
needs "arm/proofs/utils/s2n_tls_image.ml";;

let S2N_TLS_GCC13_O2_IMAGE =
  define_chunked_image "s2n_tls_libs2n_gcc13_O2"
    "arm/s2n_tls/gcc13_O2/libs2n.o" libs2n_layout_chunks;;

let LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC =
  s2n_image_length S2N_TLS_GCC13_O2_IMAGE;;

(* The image has the size given in the layout file.                          *)

let () =
  if dest_small_numeral(rhs(concl LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC)) <>
     layout "libs2n_size"
  then failwith "The size of the image is not libs2n_size";;

(* ------------------------------------------------------------------------- *)
(* The rules of utils/s2n_tls_image.ml for this image: the decoding          *)
(* theorems for the code of the given functions or PLT stubs (as from        *)
(* ARM_MK_EXEC_RANGES_RULE for the whole image), and the loading of the      *)
(* chunk of a function or of read-only data from the loading of the image.  *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS_GCC13_O2_EXEC fs =
  S2N_IMAGE_EXEC_RULE S2N_TLS_GCC13_O2_IMAGE fs;;
let S2N_TLS_GCC13_O2_CODE_RULE f =
  S2N_IMAGE_CODE_RULE S2N_TLS_GCC13_O2_IMAGE f;;
let S2N_TLS_GCC13_O2_DATA_RULE c =
  S2N_IMAGE_DATA_RULE S2N_TLS_GCC13_O2_IMAGE c;;

(* ------------------------------------------------------------------------- *)
(* The thread-local variables of this build, for tls_get_addr_contract of    *)
(* ../contracts.ml: the addresses of their tls_index pairs in the GOT and    *)
(* their addresses in the module's block of thread-local storage at tlsb,    *)
(* which has size libs2n_tls_size.                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_tls_vars_gcc13_O2 = new_definition
 `s2n_tls_vars_gcc13_O2 (pc:num) (tlsb:int64) =
    [word(pc + got_tls_tl_stacktrace):int64,
     word_add tlsb (word tls_tl_stacktrace);
     word(pc + got_tls_s2n_debug_info_1),
     word_add tlsb (word tls_s2n_debug_info);
     word(pc + got_tls_s2n_debug_info_2),
     word_add tlsb (word tls_s2n_debug_info);
     word(pc + got_tls_s2n_errno),word_add tlsb (word tls_s2n_errno)]`;;
