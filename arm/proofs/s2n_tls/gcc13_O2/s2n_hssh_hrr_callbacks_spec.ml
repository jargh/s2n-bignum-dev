(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callbacks of the list of the HelloRetryRequest, with the kex_params   *)
(* kept and the flags byte of the stuffer: the lemma of                      *)
(* s2n_server_hello_retry_send_callbacks_spec.ml                             *)
(* (S2N_SHRC_HRR_KCALLBACKS_GCC13_O2) with the predicate on the kex_params   *)
(* PS j = (\kx. kx = kx0), the bytes of the kex_params of the connection at  *)
(* the start, in place of s2n_shrc_kex_gcc13_O2 (the two slots, the curve    *)
(* and the kem group, which no callback changes), and the send contract      *)
(* with the clause on the flags byte (s2n_hrrf_send_contract_gcc13_O2 of     *)
(* s2n_hssh_hrr_flags_spec.ml: the contract of s2n_hssh_kx_spec.ml for the   *)
(* trivial relation, the identity decoder of AWS-LC's region and no          *)
(* allocator) in place of the keeping contract. None of the three callbacks  *)
(* writes the kex_params (their frames have the stuffer, the stack and the   *)
(* thread-local block only): the committed lemma lost that. The curve and    *)
(* the kem group of the lemma are the slots of kx0 (s2n_hssh_slot of         *)
(* s2n_hssh_kx_spec.ml, an extra pair of hypotheses).                        *)
(*                                                                           *)
(* STATUS: AN ASSUMED SPEC, TO BE PROVED, from the theorems of the callbacks *)
(* as the committed lemma is (the three frames do not contain the kex_params *)
(* or AWS-LC's region; the contract of the callbacks has the clause on the   *)
(* flags byte: bit 2 aside, they keep it: their extended contracts in        *)
(* s2n_extension_send_spec.ml); the lift of the HelloRetryRequest handler    *)
(* needs it for the server's and the client's key objects after the handler  *)
(* (the invariant says they are NULL while a HelloRetryRequest is in         *)
(* flight).                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_send_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_hrr_flags_spec.ml";;

let () = ignore(layout "s2n_kss_pq_skg");;

let S2N_HSSH_HRR_KEEP_KCALLBACKS_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev dv ka kl conn cc curve kg ciana
   kgiana (sm:int32) (htype:int32) (mn:int32) hs12 u cv.
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(curve = word 0 <=> kg = word 0) /\
     s2n_hssh_slot (s2n_extension_send_bytes_gcc13_O2 cc
                     s2n_connection__kex_params
                     s2n_connection__kex_params_size)
                   s2n_ecdhe_server_curve = curve /\
     s2n_hssh_slot (s2n_extension_send_bytes_gcc13_O2 cc
                     s2n_connection__kex_params
                     s2n_connection__kex_params_size)
                   s2n_kss_pq_skg = kg /\
     s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
     HELLO_RETRY_MSG /\
     val htype < 256 /\ val mn < 32 /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__state_machine 4 = val sm /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__handshake_type 4 = val htype /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__message_number 4 = val mn /\
     cc < 2 EXP (8 * s2n_connection_size) /\
     (~(curve = word 0)
      ==> contained (curve,2) (word(pc + libs2n_data),libs2n_data_size)) /\
     (~(kg = word 0)
      ==> contained (word_add kg (word s2n_kem_group__iana_id),2)
           (word(pc + libs2n_data),libs2n_data_size)) /\
     (~(s2n_shrc_csize_gcc13_O2 cc = word 0)
      ==> ~(s2n_shrc_cdata_gcc13_O2 cc = word 0) /\
          contained (s2n_shrc_cdata_gcc13_O2 cc,
                     val(s2n_shrc_csize_gcc13_O2 cc))
           (word(pc + libs2n_data),libs2n_data_size)) /\
     (!s. read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
          dv
          ==> (~(curve = word 0)
               ==> read (memory :> bytes16 curve) s = ciana) /\
              (~(kg = word 0)
               ==> read (memory :> bytes16(word_add kg
                          (word s2n_kem_group__iana_id))) s = kgiana) /\
              read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                   s =
              num_of_wordlist tls13_handshakes_gcc13_O2 /\
              read (memory :> bytes(word(pc + data_handshakes),32768)) s =
              hs12 /\
              read (memory :> bytes8
                     (word(pc + data_s2n_in_unit_test_value))) s = u /\
              read (memory :> bytelist(s2n_shrc_cdata_gcc13_O2 cc,
                     val(s2n_shrc_csize_gcc13_O2 cc))) s = cv)
     ==> !v j.
           j < 3
           ==> s2n_extension_send_should_send_gcontract_gcc13_O2
                (s2n_shrc_should_gcc13_O2 pc j) pc
                tga mmf msf tlsb ea el ev
                (word(pc + libs2n_data)) libs2n_data_size dv T conn
                (s2n_extension_send_put_gcc13_O2 (s2n_shrs_conn_gcc13_O2 cc)
                  s2n_connection__extension_requests_sent 3 v)
                (\kx:num. kx = s2n_extension_send_bytes_gcc13_O2 cc
                       s2n_connection__kex_params
                       s2n_connection__kex_params_size)
                (s2n_shrc_b_gcc13_O2 cc u j) /\
               s2n_hrrf_send_contract_gcc13_O2
                (s2n_shrc_send_gcc13_O2 pc j) pc
                tga mmf msf tlsb ea el ev
                (word(pc + libs2n_data)) libs2n_data_size dv dv ka kl conn
                (s2n_extension_send_put_gcc13_O2 (s2n_shrs_conn_gcc13_O2 cc)
                  s2n_connection__extension_requests_sent 3 v)
                (\kx:num. kx = s2n_extension_send_bytes_gcc13_O2 cc
                       s2n_connection__kex_params
                       s2n_connection__kex_params_size)
                (\kx:num. kx = s2n_extension_send_bytes_gcc13_O2 cc
                       s2n_connection__kex_params
                       s2n_connection__kex_params_size)
                (s2n_shrc_l_gcc13_O2 cc cv
                  (if curve = word 0 then kgiana else ciana) j)
                (s2n_shrc_d_gcc13_O2 cc cv
                  (if curve = word 0 then kgiana else ciana) j)`;;

let S2N_HSSH_HRR_KEEP_KCALLBACKS_GCC13_O2 =
  assume_spec S2N_HSSH_HRR_KEEP_KCALLBACKS_GCC13_O2_STMT;;
