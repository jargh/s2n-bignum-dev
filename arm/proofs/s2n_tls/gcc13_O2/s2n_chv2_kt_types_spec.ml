(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The types of the extensions of the ClientHello (list 0 of the library's   *)
(* extension lists) as the invariant states them and as the closure facts at *)
(* the instance of the ClientHello chain (s2n_chv2_kt_inst_spec.ml) read     *)
(* them: the structure of each of the 20 types in the data of the image with *)
(* its IANA value, its response flag and its minimum version                 *)
(* (S2N_KT_EXTT, in the order of S2N_KT_IANA, S2N_KT_RESP and S2N_KT_MINV of *)
(* s2n_chv2_kt_spec.ml); the facts of s2n_lib_static_ch of toplevel_mem.ml   *)
(* about them in the form of a list (S2N_KT_STATIC_CH: the count 20 and the  *)
(* fields of each structure); the relocated pointers of the list (the slot   *)
(* of list 0 points to the array of the 20 types and the slots of the array  *)
(* to their structures: S2N_KT_LIST_RELOC).                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["data_extension_lists"; "data_client_hello_extensions";
   "s2n_extension_type__iana_value"; "s2n_extension_type__is_response";
   "s2n_extension_type__minimum_version"; "s2n_extension_type_list__count";
   "s2n_extension_type_list_size"; "data_s2n_ecc_curve_secp256r1";
   "data_s2n_client_supported_versions_extension";
   "data_s2n_client_supported_groups_extension";
   "data_s2n_client_key_share_extension";
   "data_s2n_client_signature_algorithms_extension";
   "data_s2n_client_server_name_extension";
   "data_s2n_client_alpn_extension"; "data_s2n_client_npn_extension";
   "data_s2n_client_cert_status_request_extension";
   "data_s2n_client_sct_list_extension";
   "data_s2n_client_max_frag_len_extension";
   "data_s2n_client_session_ticket_extension";
   "data_s2n_client_ec_point_format_extension";
   "data_s2n_client_pq_kem_extension";
   "data_s2n_client_renegotiation_info_extension";
   "data_s2n_client_cookie_extension";
   "data_s2n_quic_transport_parameters_extension";
   "data_s2n_psk_key_exchange_modes_extension";
   "data_s2n_client_early_data_indication_extension";
   "data_s2n_client_ems_extension"; "data_s2n_client_psk_extension"];;

(* ------------------------------------------------------------------------- *)
(* The 20 types of the list 0 of the library (list of the ClientHello): the  *)
(* structure of each in the data of the image, its IANA value, its response  *)
(* flag and its minimum version, in the order of the list (that of           *)
(* S2N_KT_IANA, S2N_KT_RESP and S2N_KT_MINV).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_EXTT = new_definition
 `S2N_KT_EXTT : (num#num#num#num)list =
   [data_s2n_client_supported_versions_extension, 43, 0, 0;
    data_s2n_client_supported_groups_extension, 10, 0, 0;
    data_s2n_client_key_share_extension, 51, 0, 34;
    data_s2n_client_signature_algorithms_extension, 13, 0, 0;
    data_s2n_client_server_name_extension, 0, 0, 0;
    data_s2n_client_alpn_extension, 16, 0, 0;
    data_s2n_client_npn_extension, 13172, 0, 0;
    data_s2n_client_cert_status_request_extension, 5, 0, 0;
    data_s2n_client_sct_list_extension, 18, 0, 0;
    data_s2n_client_max_frag_len_extension, 1, 0, 0;
    data_s2n_client_session_ticket_extension, 35, 0, 0;
    data_s2n_client_ec_point_format_extension, 11, 0, 0;
    data_s2n_client_pq_kem_extension, 65025, 0, 0;
    data_s2n_client_renegotiation_info_extension, 65281, 0, 0;
    data_s2n_client_cookie_extension, 44, 1, 34;
    data_s2n_quic_transport_parameters_extension, 57, 0, 34;
    data_s2n_psk_key_exchange_modes_extension, 45, 0, 34;
    data_s2n_client_early_data_indication_extension, 42, 0, 0;
    data_s2n_client_ems_extension, 23, 0, 0;
    data_s2n_client_psk_extension, 41, 0, 34]`;;

(* ------------------------------------------------------------------------- *)
(* What s2n_lib_static_ch of the invariant (toplevel_mem.ml) says of list 0, *)
(* in the form of a list: the count of the types is 20 and the fields of     *)
(* the structure of each are those of S2N_KT_EXTT.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_STATIC_CH = new_definition
 `S2N_KT_STATIC_CH (pc:num) (s:armstate) <=>
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * 0 +
          s2n_extension_type_list__count))) s = word 20 /\
    ALL (\(a,i,r,v).
           read (memory :> bytes16(word(pc + a +
                  s2n_extension_type__iana_value))) s = word i /\
           read (memory :> bytes8(word(pc + a +
                  s2n_extension_type__is_response))) s = word r /\
           read (memory :> bytes16(word(pc + a +
                  s2n_extension_type__minimum_version))) s = word v)
        S2N_KT_EXTT`;;

(* ------------------------------------------------------------------------- *)
(* The relocated pointers of the list: the slot of list 0 points to the      *)
(* array of its 20 types and the slots of the array to their structures      *)
(* (slots of s2n_srv_env_relocated).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_LIST_RELOC = new_definition
 `S2N_KT_LIST_RELOC (pc:num) (s:armstate) <=>
    read (memory :> bytes64(word(pc + data_extension_lists))) s =
    word(pc + data_client_hello_extensions) /\
    !j. j < 20
        ==> read (memory :> bytes64(word(pc + data_client_hello_extensions +
                                         8 * j))) s =
            word(pc + FST(EL j S2N_KT_EXTT))`;;
