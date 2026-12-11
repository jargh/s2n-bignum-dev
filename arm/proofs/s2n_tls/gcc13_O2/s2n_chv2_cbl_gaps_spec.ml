(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE GAPS. The lemmas S2N_CHV2_GAP_* are facts about the connection at the *)
(* entry of the handler of the ClientHello that the callbacks of the         *)
(* extensions need and that the invariant does not give, in the form of the  *)
(* ghost extraction lemmas: the invariant and the ghost equations of the     *)
(* entry as antecedent. They are assumed here and are for the owner of the   *)
(* invariant (see the report of the package C2).                             *)
(*                                                                           *)
(* GAP_RENEG: the renegotiation flag of the handshake (bit 3 of the byte at  *)
(* 2056, which also holds client_hello_received) is clear at both hellos: a  *)
(* server connection that has not renegotiated. GAP_ACT: the actual protocol *)
(* version is 34 (a connection that has not negotiated has the highest       *)
(* version in the three version bytes). GAP_SN: if the first byte of the     *)
(* server name at the entry is not 0 it is the first byte of the name of the *)
(* hello that is processed (at the second hello the retry check compares the *)
(* two hellos). GAP_KP: the kem preferences of the policy are not NULL and   *)
(* are in the image or the data segment (the narrow lemmas of the groups and *)
(* of the key share read them; the invariant has only that they are NULL or  *)
(* without groups).                                                          *)
(*                                                                           *)
(* THE CASE OF THE KEY SHARE. The instance lemma of the type 2 (the key      *)
(* share callback) is S2N_CHV2_CASE_KS_LEMMA: the statement of S2N_CHV2_CBL0 *)
(* with the index i fixed to 2, assumed.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_lift_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__renegotiation";
   "s2n_connection__handshake__renegotiation_bit";
   "s2n_connection__actual_protocol_version";
   "s2n_security_policy__kem_preferences"];;

let S2N_CHV2_GAP_RENEG_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~bit s2n_connection__handshake__renegotiation_bit
       (word(s2n_elp_bytes_gcc13_O2 c0e
              s2n_connection__handshake__renegotiation 1):byte)`];;
let S2N_CHV2_GAP_RENEG = let th = assume_spec S2N_CHV2_GAP_RENEG_STMT in
                         fun () -> th;;

let S2N_CHV2_GAP_ACT_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_elp_bytes_gcc13_O2 c0e s2n_connection__actual_protocol_version 1 =
     34`];;
(* retired: the dumps of the image refute it (see s2n_chv2_cbl_rs2_spec.ml, *)
(* S2N_CHV2_GAP_APV), and the proofs that used it are no longer in the link *)
let S2N_CHV2_GAP_ACT : unit -> thm =
  fun () -> failwith "S2N_CHV2_GAP_ACT: retired";;

let S2N_CHV2_GAP_SN_STMT =
  s2n_hsl_ch_mk_lemma []
   [`!(hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
      (hcm:byte list) (hes:tls_exts option) (hrest:byte list).
       s2n_get_client_hello_gcc13_O2 (l:byte list) =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest)
       ==> ~(s2n_elp_bytes_gcc13_O2 c0e 2128 1 = 0)
           ==> (!h r. s2n_get_server_name_gcc13_O2
                        (S2N_CHV2_EXTD hes (word 0)) = SOME(h,r) /\
                      ~(h = []) /\ LENGTH h < 256
                      ==> word(s2n_elp_bytes_gcc13_O2 c0e 2128 1):byte =
                          HD h)`];;
(* retired with the old leaf 0 (the lemmas of the variant RS2 do not use it) *)
let S2N_CHV2_GAP_SN : unit -> thm =
  fun () -> failwith "S2N_CHV2_GAP_SN: retired";;

let S2N_CHV2_GAP_KP_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~(read (memory :> bytes64 (word_add (if override:int64 = word 0 then
          cpolicy:int64 else override) (word 16))) (s:armstate) = word 0) /\
     s2n_cdx_env_gcc13_O2 pc (config:int64) 552
      (read (memory :> bytes64 (word_add (if override = word 0 then
          cpolicy else override) (word 16))) s,32)`];;
let S2N_CHV2_GAP_KP = let th = assume_spec S2N_CHV2_GAP_KP_STMT in
                      fun () -> th;;

(* the statement of the leaf 0 with the index fixed to the type k *)

let s2n_chv2_fix_index (k:int) (t:term) : term =
  let rec go t =
    if is_forall t then
      (let v,b = dest_forall t in
       if v = `i:num` then vsubst [mk_small_numeral k,v] b
       else mk_forall(v,go b))
    else if is_imp t then
      (let a,b = dest_imp t in mk_imp(a,go b))
    else t in
  go t;;

let s2n_chv2_case_stmt (k:int) (stmt:term) : term =
  let vs,body = strip_forall stmt in
  list_mk_forall(vs,s2n_chv2_fix_index k body);;

let S2N_CHV2_CASE_KS_STMT = s2n_chv2_case_stmt 2 S2N_CHV2_CBL0_STMT;;

let () =
  if frees S2N_CHV2_CASE_KS_STMT <> [] || frees S2N_CHV2_GAP_KP_STMT <> []
  then failwith "s2n_chv2_cbl_gaps: free variables in a statement";;

(* retired with the old leaf 0: the key share case of the variant RS2 is   *)
(* S2N_CHV2_CASE_HVC of s2n_chv2_cbl_rs2_proof.ml                            *)
let S2N_CHV2_CASE_KS_LEMMA : unit -> thm =
  fun () -> failwith "S2N_CHV2_CASE_KS_LEMMA: retired";;
