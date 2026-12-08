(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contracts of the callbacks of the extension list of                   *)
(* EncryptedExtensions (the five extensions server_name,                     *)
(* max_fragment_length, application_layer_protocol_negotiation, QUIC         *)
(* transport parameters and early data) as the list sender of                *)
(* s2n_hsee_ee_flags_spec.ml has them: the should-send callbacks by their    *)
(* generalized contracts, the send callbacks by their key-carrying           *)
(* contracts (jcontract of s2n_hssh_kx_spec.ml, with the constant decoder of *)
(* AWS-LC's region and the relation that the kex_params and that region are  *)
(* kept), for any predicate P on the kex_params: this is                     *)
(* S2N_EES_GCALLBACKS_GCC13_O2 of s2n_encrypted_extensions_send_spec.ml with *)
(* the key-carrying contracts for the send callbacks and the                 *)
(* hypotheses that the callbacks of ALPN and QUIC make stated as facts       *)
(* about states that a state of the call can have (the data segment of the   *)
(* library with the contents dv, the second region (xa,xl) with the          *)
(* contents xv), not about the environment region (ea,el): the slot of       *)
(* strlen is fixed by the data segment, the flags byte of the configuration  *)
(* by the region (xa,xl), which the lift of the handler takes as (a part     *)
(* of) the configuration (s2n_hsee_ee_sx_spec.ml). The size of the           *)
(* transport parameters of the connection is 0 (s2n_cfg_ok): the data of    *)
(* the QUIC extension is empty. With P = (the kex_params are the bytes kx0)  *)
(* the handler of the list keeps the kex_params of the connection, which the *)
(* lift of the handler to the contract of the top-level statement needs (the *)
(* invariant has facts about the key shares kept there). The proof           *)
(* (s2n_hsee_ee_callbacks_proof.ml) is that of S2N_EES_GCALLBACKS_GCC13_O2   *)
(* (the callbacks do not touch the kex_params, so the contracts for P        *)
(* follow from the theorems of the callbacks).                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_encrypted_extensions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_sx_spec.ml";;

let S2N_HSEE_EES_JCALLBACKS_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc slf fflags v P.
     allocator_model regions align heap_repr live alloc free /\
     s2n_alpns_strlen_contract slf ea el ev /\
     (!s. read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
          dv
          ==> read (memory :> bytes64(word(pc + got_strlen))) s = slf) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
          MOD 256 = 0) /\
     (~bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):byte) /\
      ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 = word 0)
      ==> !s. read (memory :> bytes(xa,xl)) s = xv
              ==> read (memory :> bytes8
                     (word(cc DIV 2 EXP (8 * s2n_connection__config)))) s =
                  fflags) /\
     val(s2n_qtps_size_gcc13_O2 cc) = 0
     ==> !j. j < 5
             ==> s2n_extension_send_should_send_gcontract_gcc13_O2
                  (s2n_ees_should_send_gcc13_O2 pc j) pc
                  tga mmf msf tlsb ea el ev xa xl xv T conn
                  (s2n_extension_send_put_gcc13_O2 cc
                    s2n_connection__extension_requests_sent 3 v)
                  P (s2n_ees_b_gcc13_O2 cc fflags j) /\
                 s2n_extension_send_send_jcontract_gcc13_O2
                  (s2n_ees_send_gcc13_O2 pc j) 65536 pc
                  tga mmf msf tlsb ea el ev xa xl xv dv ka kl
                  (\m0:num. 0:num) regions heap_repr live T conn
                  (s2n_extension_send_put_gcc13_O2 cc
                    s2n_connection__extension_requests_sent 3 v)
                  P P (LENGTH(s2n_ees_d_gcc13_O2 cc [] j))
                  (\d. d = s2n_ees_d_gcc13_O2 cc [] j)
                  (\d' x1 x2 m1 m2. x2 = x1 /\ m2 = m1)`;;

let S2N_HSEE_EES_JCALLBACKS =
  assume_spec S2N_HSEE_EES_JCALLBACKS_STMT;;
