(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kex_includes(kex, query) in the image: whether the key exchange       *)
(* method at kex, a struct s2n_kex (layout below), is the one at query or is *)
(* a hybrid of it. The result is 1 if kex and query are the same pointer;    *)
(* otherwise 0 if one of them is NULL, and else 1 if one of the two pointers *)
(* of the methods that kex combines (the array hybrid of two pointers at     *)
(* s2n_kex__hybrid, NULL for a method that is not a hybrid) is query, and 0  *)
(* if not. The pointers of kex are read only when it is not NULL. The        *)
(* function uses no stack and writes no memory.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of the struct s2n_kex, which offsets.ml does not have (from    *)
(* gen_offsets.py with the structure added): the flag is_ephemeral, the two  *)
(* pointers hybrid and the pointers to the callbacks (connection_supported,  *)
(* configure_connection, ...).                                               *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_kex_size",88;
  "s2n_kex__is_ephemeral",0;
  "s2n_kex__is_ephemeral_size",1;
  "s2n_kex__hybrid",8;
  "s2n_kex__hybrid_size",16;
  "s2n_kex__connection_supported",24;
  "s2n_kex__connection_supported_size",8;
  "s2n_kex__configure_connection",32;
  "s2n_kex__configure_connection_size",8];;

let S2N_KEX_INCLUDES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!kex query h0 h1 pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kex_includes) /\
               read X30 s = returnaddress /\
               read X0 s = kex /\ read X1 s = query /\
               (~(kex = word 0)
                ==> read (memory :> bytes64(word_add kex
                           (word s2n_kex__hybrid))) s = h0 /\
                    read (memory :> bytes64(word_add kex
                           (word(s2n_kex__hybrid + 8)))) s = h1))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if kex = query \/
                   ~(kex = word 0) /\ ~(query = word 0) /\
                   (h0 = query \/ h1 = query)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_KEX_INCLUDES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEX_INCLUDES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
