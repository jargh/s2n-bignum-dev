(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lifting lemma of the key-carrying contract (jcontract of              *)
(* s2n_hssh_kx_spec.ml): the extended contract of a send callback that       *)
(* touches neither the kex_params of the connection nor AWS-LC's region      *)
(* (as those of supported_versions, pre_shared_key and the callbacks of the  *)
(* EncryptedExtensions, s2n_extension_send_spec.ml), for the bytes of the    *)
(* connection with the kex_params of P and any fields of the stuffer,        *)
(* gives the jcontract of the callback for the data d, with the relation     *)
(* that the kex_params and the contents of AWS-LC's region are as before,    *)
(* for any decoder ko of the region (it is kept: the contents are the        *)
(* same), and the same allocator. The clause of the extended contract about  *)
(* the flags byte of the stuffer (its bits other than the tainted bit are    *)
(* as before) is that of the jcontract. The lemma is the one of              *)
(* S2N_EXTENSION_SEND_SEND_KLIFT of s2n_extension_send_gen_spec.ml for the   *)
(* property P x <=> x = kx, the identity decoder, and the relation J.        *)
(*                                                                           *)
(* STATUS: AN ASSUMED SPEC; its proof is s2n_hssh_kx_lift_proof.ml.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_spec.ml";;

let S2N_EXTENSION_SEND_SEND_JLIFT_STMT =
 `!g pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free ins conn cc P d.
     allocator_model regions align heap_repr live alloc free /\
     (!kx wc hwm fl.
        P kx
        ==> s2n_extension_send_send_xcontract_gcc13_O2 g 256 pc
             tga mmf msf tlsb ea el ev xa xl xv ins conn
             (s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl) d)
     ==> s2n_extension_send_send_jcontract_gcc13_O2 g 65536 pc
          tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr
          live ins conn cc P P (LENGTH d) (\x. x = d)
          (\d' kx kx' m m'. kx' = kx /\ m' = m)`;;

let S2N_EXTENSION_SEND_SEND_JLIFT =
  assume_spec S2N_EXTENSION_SEND_SEND_JLIFT_STMT;;
