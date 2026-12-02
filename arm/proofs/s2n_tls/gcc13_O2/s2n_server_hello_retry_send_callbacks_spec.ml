(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callbacks of the list hello_retry_request_extensions (the list of a   *)
(* HelloRetryRequest, entry 1 of extension_lists): the contracts that the    *)
(* hypothesis of s2n_server_hello_retry_send_spec.ml asks for them (the      *)
(* generalized should_send contract and the keeping send contract of         *)
(* s2n_extension_send_gen_spec.ml, here for any decoder ko of AWS-LC's      *)
(* region and any model of an allocator: none of the callbacks changes the   *)
(* region or allocates), from the theorems of the callbacks. In this build   *)
(* the array of the list holds (by relocations, see reloc.py) the types of   *)
(* supported_versions (should_send s2n_extension_send_if_tls13_connection,   *)
(* send s2n_server_supported_versions_send), cookie                          *)
(* (s2n_server_cookie_should_send and s2n_cookie_send) and key_share         *)
(* (s2n_extension_always_send and s2n_server_key_share_send);                *)
(* s2n_shrc_should_gcc13_O2 and s2n_shrc_send_gcc13_O2 below are those       *)
(* pointers.                                                                 *)
(*                                                                           *)
(* For the bytes of the connection that the hypothesis has (the bytes cc at  *)
(* the start with the random of the HelloRetryRequest and any bitmap of the  *)
(* requests sent v), with the kex_params of s2n_shrc_kex_gcc13_O2 (the       *)
(* server's curve and kem group, which no callback changes) and the second   *)
(* region the library's data (dv): supported_versions sends the selected     *)
(* version (the server protocol version of cc) when the protocol version of  *)
(* the connection is TLS 1.3; cookie sends the cookie cv of the connection   *)
(* (tls_cookie cv) when it is not empty and s2n-tls runs in its unit tests   *)
(* (the byte u of s2n_in_unit_test); key_share always sends the              *)
(* KeyShareHelloRetryRequest of the group (the identifier of the curve, or   *)
(* of the kem group when the curve is NULL). The hypotheses are those of the *)
(* theorems of the callbacks: the current message is a HelloRetryRequest and *)
(* exactly one group is chosen (s2n_server_key_share_send_hrr_spec.ml); the  *)
(* structures that they read through pointers (the curve or kem group, the   *)
(* handshake tables, the byte u and a cookie that is not empty) are in the   *)
(* library's data, with their contents in every state in which the data are  *)
(* dv. (For a connection of a server, whose cookie is empty, the last        *)
(* condition is only about the static data.)                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_supported_versions_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_always_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_cookie_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cookie_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_hrr_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extension_send_if_tls13_connection"; "s2n_server_cookie_should_send";
   "s2n_extension_always_send"; "s2n_server_supported_versions_send";
   "s2n_cookie_send"; "s2n_server_key_share_send";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__cookie__data"; "s2n_connection__cookie__size";
   "s2n_ecdhe_server_curve"; "s2n_kss_pq_skg"; "s2n_kem_group__iana_id";
   "data_s2n_in_unit_test_value"];;

(* ------------------------------------------------------------------------- *)
(* The callbacks, the kex_params, the results of should_send and the data of *)
(* the three types.                                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_shrc_should_gcc13_O2 = new_definition
 `s2n_shrc_should_gcc13_O2 (pc:num) (j:num):int64 =
    word(pc + EL j [s2n_extension_send_if_tls13_connection;
                    s2n_server_cookie_should_send;
                    s2n_extension_always_send])`;;

let s2n_shrc_send_gcc13_O2 = new_definition
 `s2n_shrc_send_gcc13_O2 (pc:num) (j:num):int64 =
    word(pc + EL j [s2n_server_supported_versions_send; s2n_cookie_send;
                    s2n_server_key_share_send])`;;

let s2n_shrc_kex_gcc13_O2 = new_definition
 `s2n_shrc_kex_gcc13_O2 (conn:int64) (curve:int64) (kg:int64) (kx:num) <=>
   kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
   !s. read (memory :> bytes(word_add conn (word s2n_connection__kex_params),
                             s2n_connection__kex_params_size)) s = kx
       ==> read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_server_curve))) s = curve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_skg))) s = kg`;;

let s2n_shrc_csize_gcc13_O2 = new_definition
 `s2n_shrc_csize_gcc13_O2 (cc:num):int32 =
    word(cc DIV 2 EXP (8 * s2n_connection__cookie__size))`;;

let s2n_shrc_cdata_gcc13_O2 = new_definition
 `s2n_shrc_cdata_gcc13_O2 (cc:num):int64 =
    word(cc DIV 2 EXP (8 * s2n_connection__cookie__data))`;;

let s2n_shrc_b_gcc13_O2 = new_definition
 `s2n_shrc_b_gcc13_O2 (cc:num) (u:byte) (j:num) <=>
    EL j
     [33 < val(s2n_connection_protocol_version_gcc13_O2
                (word(cc DIV 2 EXP
                   (8 * s2n_connection__actual_protocol_version)))
                (word(cc DIV 2 EXP (8 * s2n_connection__mode)))
                (word(cc DIV 2 EXP
                   (8 * s2n_connection__client_protocol_version)))
                (word(cc DIV 2 EXP
                   (8 * s2n_connection__server_protocol_version))));
      ~(s2n_shrc_csize_gcc13_O2 cc = word 0) /\ bit 0 u;
      T]`;;

let s2n_shrc_sv_gcc13_O2 = new_definition
 `s2n_shrc_sv_gcc13_O2 (cc:num) =
    tls_supported_versions_server
     (word(256 * (val(word(cc DIV 2 EXP
                    (8 * s2n_connection__server_protocol_version)):byte)
                  DIV 10) +
           val(word(cc DIV 2 EXP
                (8 * s2n_connection__server_protocol_version)):byte)
           MOD 10))`;;

let s2n_shrc_l_gcc13_O2 = new_definition
 `s2n_shrc_l_gcc13_O2 (cc:num) (cv:byte list) (g:int16) (j:num) =
    EL j [LENGTH(s2n_shrc_sv_gcc13_O2 cc); LENGTH(tls_cookie cv);
          LENGTH(tls_key_share_hello_retry_request g)]`;;

let s2n_shrc_d_gcc13_O2 = new_definition
 `s2n_shrc_d_gcc13_O2 (cc:num) (cv:byte list) (g:int16) (j:num) =
    EL j
     [(\d. d = s2n_shrc_sv_gcc13_O2 cc);
      (\d. d = tls_cookie cv);
      (\d. d = tls_key_share_hello_retry_request g)]`;;

(* ------------------------------------------------------------------------- *)
(* The statement: the contracts of the hypothesis of                         *)
(* s2n_server_hello_retry_send_spec.ml for the three callbacks (n = 3), with *)
(* the second region the library's data, for any decoder of AWS-LC's region  *)
(* and model of an allocator, under the hypotheses of the callbacks'         *)
(* theorems for the bytes cc, for a connection that is not NULL and does not *)
(* wrap around the end of the address space.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRC_HRR_KCALLBACKS_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc curve kg ciana
   kgiana (sm:int32) (htype:int32) (mn:int32) hs12 u cv.
     allocator_model regions align heap_repr live alloc free /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(curve = word 0 <=> kg = word 0) /\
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
                (s2n_shrc_kex_gcc13_O2 conn curve kg)
                (s2n_shrc_b_gcc13_O2 cc u j) /\
               s2n_extension_send_send_kcontract_gcc13_O2
                (s2n_shrc_send_gcc13_O2 pc j) 65536 pc
                tga mmf msf tlsb ea el ev
                (word(pc + libs2n_data)) libs2n_data_size dv dv ka kl ko
                regions heap_repr live T conn
                (s2n_extension_send_put_gcc13_O2 (s2n_shrs_conn_gcc13_O2 cc)
                  s2n_connection__extension_requests_sent 3 v)
                (s2n_shrc_kex_gcc13_O2 conn curve kg)
                (s2n_shrc_kex_gcc13_O2 conn curve kg)
                (s2n_shrc_l_gcc13_O2 cc cv
                  (if curve = word 0 then kgiana else ciana) j)
                (s2n_shrc_d_gcc13_O2 cc cv
                  (if curve = word 0 then kgiana else ciana) j)`;;

let S2N_SHRC_HRR_KCALLBACKS_GCC13_O2 =
  assume_spec S2N_SHRC_HRR_KCALLBACKS_GCC13_O2_STMT;;
