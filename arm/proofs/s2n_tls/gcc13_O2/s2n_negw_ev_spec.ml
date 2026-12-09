(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The obligation S2N_NEGW_OBL_EV_R of the proof of s2n_negotiate (the glue  *)
(* s2n_negw_glue.ml): when the handshake is complete (the call of the driver *)
(* s2n_negotiate_impl has returned done), the structures that the two event  *)
(* functions of the wrapper read are as s2n_negw_ev (s2n_negw_defs.ml) says: *)
(* the crypto parameters of the connection, the cipher suite in them and its *)
(* key exchange, the negotiated curve and its name (a string of the image),  *)
(* the configuration and the table of the named security policies are not    *)
(* NULL and apart from the stack window of the wrapper, the connection, the  *)
(* thread-local block and errno; the policy of the connection (its own or    *)
(* that of its configuration) is not NULL, the connection has no KEM group,  *)
(* the configuration has no callback for the events, and the table of the    *)
(* policies ends with a NULL entry after at most 216 entries.                *)
(*                                                                           *)
(* The statement is that of the glue (S2N_NEGW_OBL_EV_R_STMT, assumed there  *)
(* as S2N_NEGW_OBL_EV_R and proved by s2n_negw_ev_proof.ml): at any state s' *)
(* that has the bytes of the image (the strings of the curve names are read  *)
(* from them: the invariant says nothing of the image) and differs from the  *)
(* state s after the call of the driver, where the parts of the invariant of *)
(* the driver hold with the ghost state in the done outcome, only in the     *)
(* window W of the wrapper (its stack window, the flag negotiate_in_use, the *)
(* embedded event, the thread-local block and errno), the witnesses of       *)
(* s2n_negw_ev are the readings at s'.                                       *)
(*                                                                           *)
(* The proof (s2n_negw_ev_proof.ml) has two parts. S2N_NEV_EV_AT is the      *)
(* statement at s itself: the facts of the invariant (the keys part: the     *)
(* crypto parameters are not NULL; the heap part: the configuration is a     *)
(* live block; the suite part: the cipher suite is one of the 37 suites of   *)
(* the image and the curve is NULL or one of the curves of the policy; the   *)
(* choice part: the curve is not NULL once a message is in the trace, which  *)
(* a complete handshake has; the configuration part: the policy is not NULL, *)
(* the curves of the policy are the four of the image, the KEM group and the *)
(* callbacks of the events are NULL; the environment: the key exchange slot *)
(* of each static suite and the name slot of each static curve are           *)
(* relocated pointers to objects of the image, the table of the policies has *)
(* 216 named entries) with the geometry of the regions (the live blocks and  *)
(* the objects of the image and its data are apart from the window W).       *)
(* S2N_NEV_EV_AGREE says that s2n_negw_ev does not change when the state     *)
(* changes in W only: every reading of s2n_negw_ev is in a region that its   *)
(* own facts or the geometry make apart from W.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_glue.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_size"; "s2n_crypto_parameters_size";
   "s2n_cipher_suite_size"; "s2n_kex_size"; "s2n_config_size";
   "s2n_gc_curve"; "s2n_kgn_kem_group"; "s2n_ecc_named_curve__name";
   "s2n_connection__secure"; "s2n_connection__config";
   "s2n_connection__security_policy_override";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake_event__group";
   "s2n_connection__handshake_event__security_policy_label";
   "s2n_cipher_suite__name"; "s2n_cipher_suite__key_exchange_alg";
   "s2n_kex__hybrid"; "s2n_config__security_policy"; "s2n_config__subscriber";
   "s2n_config__on_handshake_event"; "s2n_config__on_timing_checkpoint_cb";
   "data_security_policy_selection"; "libs2n_size"; "libs2n_data";
   "libs2n_data_size"; "libs2n_tls_size"];;

(* ------------------------------------------------------------------------- *)
(* A region x is safe when it is apart from the window of the callees of     *)
(* the wrapper (the 448 bytes below the stack pointer), the connection, the  *)
(* thread-local block and errno (the regions of s2n_negw_ev).                *)
(* ------------------------------------------------------------------------- *)

let s2n_nev_safe = new_definition
 `s2n_nev_safe (stackpointer:int64) (conn:int64) (tlsb:int64) (eloc:int64)
               (x:int64#num) <=>
    ALL (nonoverlapping x)
        [word_sub stackpointer (word 448),448; conn,s2n_connection_size;
         tlsb,libs2n_tls_size; eloc,4]`;;

(* ------------------------------------------------------------------------- *)
(* The statement of the glue, and the two parts of its proof.                *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_EV_R_STMT = S2N_NEGW_OBL_EV_R_STMT;;

(* at the state s after the call (the image loaded at s) *)
let S2N_NEV_EV_AT_STMT =
  mk_imp(list_mk_conj [negw_ant; negw_heap_h negw_h' negw_s;
         negw_parts "s2n_negw_dparts" `OcDone` negw_s;
         parse_term "tls_step P cfg fair_r fair_w g g' OcDone";
         parse_term "aligned_bytes_loaded s (word pc) \
                     s2n_tls_libs2n_gcc13_O2_mc"],
    `s2n_negw_ev pc conn stackpointer tlsb eloc s`);;

(* s2n_negw_ev is blind to a change of the state in the window W *)
let S2N_NEV_EV_AGREE_STMT =
 `!pc sp conn tlsb ea el eloc (s:armstate) (s':armstate).
     s2n_negw_ev pc conn sp tlsb eloc s /\
     s2n_negw_geom pc sp conn tlsb ea el eloc /\
     s2n_negw_agree (s2n_negw_win sp conn tlsb eloc) s s' /\
     ALL (nonoverlapping (word(pc + data_security_policy_selection),24 * 217))
         (s2n_negw_win sp conn tlsb eloc)
     ==> s2n_negw_ev pc conn sp tlsb eloc s'`;;
