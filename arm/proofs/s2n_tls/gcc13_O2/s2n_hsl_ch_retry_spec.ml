(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The second ClientHello after a HelloRetryRequest (the retry) as the image *)
(* checks it against the first, for the lift of s2n_establish_session        *)
(* (package D3b). The image compares the views of the two hellos             *)
(* (s2n_pch_retry_ok_gcc13_O2 of s2n_parse_client_hello_spec.ml, in the post *)
(* of s2n_client_hello_recv): the versions and the compression methods are   *)
(* equal, and each of the 21 extension entries of the first hello is equal   *)
(* in the second or is one of the types that may change (pre_shared_key 41,  *)
(* supported_versions 43, cookie 44, key_share 51; early_data 42 must be     *)
(* absent).                                                                  *)
(*                                                                           *)
(* So the data of an extension of any other type that the first hello has    *)
(* (with data that is not empty) is the data of the same extension of the    *)
(* second, and the lists of the groups and of the server name of the two     *)
(* hellos agree where the first has them. The invariant of the first hello   *)
(* states facts about the curves recorded and the server name (s2n_int_fresh *)
(* at the entry) in terms of the first hello; the lemmas turn them into      *)
(* facts about the second.                                                   *)
(*                                                                           *)
(* - S2N_HCR_GROUPS: the groups of the two hellos are equal if both          *)
(*   decode.                                                                 *)
(*                                                                           *)
(* - S2N_HCR_GROUPS1: the groups of the first hello, if they decode, are     *)
(*   the groups of the second hello (which decode too): S2N_HCR_GROUPS       *)
(*   without the decode of the second hello as a hypothesis.                 *)
(*                                                                           *)
(* - S2N_HCR_NAME: if the first hello has a server_name extension with       *)
(*   data that are not empty (and the hello was decoded from a message of    *)
(*   less than 2^32 bytes) the second has the same data.                     *)
(*                                                                           *)
(* - S2N_HCR_OLDC: the curve slots that the entry state holds, which the     *)
(*   key share selection of the post of s2n_process_client_hello takes as    *)
(*   the ghost oldc, are NULL or curves of the policy whose code is among    *)
(*   the groups of the second hello: from s2n_int_fresh at the entry (the    *)
(*   slots are those of the first hello, or NULL for the first hello), the   *)
(*   shape of the messages and the equality of the groups.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_parse_client_hello_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__kex_params__mutually_supported_curves"];;

(* ------------------------------------------------------------------------- *)
(* The groups of the two hellos.                                             *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* If the first hello has a groups list that decodes with the extension data *)
(* d (not empty, and of less than 2^32 bytes: the decode gives the length),  *)
(* the extension entry of the first hello is not 0 and the comparison of the *)
(* entries gives the same data in the second hello.                          *)
(* ========================================================================= *)

let S2N_HCR_GROUPS_STMT =
 `!test (v1:int16) (r1:byte list) (sid1:byte list) (cs1:int16 list)
   (m1:byte list) (e1:tls_exts option)
   (v2:int16) (r2:byte list) (sid2:byte list) (cs2:int16 list)
   (m2:byte list) (e2:tls_exts option) (gs1:int16 list) (gs:int16 list).
    s2n_pch_retry_ok_gcc13_O2 test
      (s2n_pch_hview (ClientHello v1 r1 sid1 cs1 m1 e1))
      (s2n_pch_hview (ClientHello v2 r2 sid2 cs2 m2 e2)) /\
    tls_ch_groups (tls_ch_repair (ClientHello v1 r1 sid1 cs1 m1 e1)) =
    SOME gs1 /\
    tls_ch_groups (tls_ch_repair (ClientHello v2 r2 sid2 cs2 m2 e2)) =
    SOME gs
    ==> gs1 = gs`;;

let S2N_HCR_GROUPS = assume_spec S2N_HCR_GROUPS_STMT;;

(* ========================================================================= *)
(* The groups of the first hello, if they decode, are the groups of the      *)
(* second hello, which decode too: the entry of the groups extension of      *)
(* the first hello is not empty, so that the comparison of the entries       *)
(* gives the same data in the second hello (S2N_HCR_GROUPS has the           *)
(* decode of the second hello as a hypothesis).                              *)
(* ========================================================================= *)

let S2N_HCR_GROUPS1_STMT =
 `!test (v1:int16) (r1:byte list) (sid1:byte list) (cs1:int16 list)
   (m1:byte list) (e1:tls_exts option)
   (v2:int16) (r2:byte list) (sid2:byte list) (cs2:int16 list)
   (m2:byte list) (e2:tls_exts option) (gs1:int16 list).
    s2n_pch_retry_ok_gcc13_O2 test
      (s2n_pch_hview (ClientHello v1 r1 sid1 cs1 m1 e1))
      (s2n_pch_hview (ClientHello v2 r2 sid2 cs2 m2 e2)) /\
    tls_ch_groups (tls_ch_repair (ClientHello v1 r1 sid1 cs1 m1 e1)) =
    SOME gs1
    ==> tls_ch_groups (tls_ch_repair (ClientHello v2 r2 sid2 cs2 m2 e2)) =
        SOME gs1`;;

let S2N_HCR_GROUPS1 = assume_spec S2N_HCR_GROUPS1_STMT;;

(* ------------------------------------------------------------------------- *)
(* The server name of the two hellos.                                        *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The data of the extension server_name (type 0) of the first hello, when   *)
(* they are not empty, are the data of the second hello (the data are        *)
(* shorter than the message of the first hello, which is shorter than 2^32   *)
(* bytes).                                                                   *)
(* ========================================================================= *)

let S2N_HCR_NAME_STMT =
 `!test (body1:byte list) (rest1:byte list) (v1:int16) (r1:byte list)
   (sid1:byte list) (cs1:int16 list) (m1:byte list) (e1:tls_exts option)
   (v2:int16) (r2:byte list) (sid2:byte list) (cs2:int16 list)
   (m2:byte list) (e2:tls_exts option) (d:byte list).
    s2n_get_client_hello_gcc13_O2 body1 =
      SOME(ClientHello v1 r1 sid1 cs1 m1 e1,rest1) /\
    LENGTH body1 < 2 EXP 32 /\
    s2n_pch_retry_ok_gcc13_O2 test
      (s2n_pch_hview (ClientHello v1 r1 sid1 cs1 m1 e1))
      (s2n_pch_hview (ClientHello v2 r2 sid2 cs2 m2 e2)) /\
    tls_ch_ext (tls_ch_repair (ClientHello v1 r1 sid1 cs1 m1 e1))
      tls_ext_server_name = SOME d /\ ~(d = [])
    ==> tls_ch_ext (tls_ch_repair (ClientHello v2 r2 sid2 cs2 m2 e2))
          tls_ext_server_name = SOME d`;;

let S2N_HCR_NAME = assume_spec S2N_HCR_NAME_STMT;;

(* ------------------------------------------------------------------------- *)
(* The curves recorded at the entry.                                         *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The slots at conn + 616 of the entry state s0 (oldc j for j < 4: the      *)
(* function oldc is not given above 4, where the positions are other         *)
(* fields of the connection) and the groups gs of the second hello: for      *)
(* the first hello they are NULL (s2n_int_fresh with no hello in the         *)
(* messages) and for the second they are NULL or the curve j of the list     *)
(* of the policy with its code among the groups of the first hello, which    *)
(* are those of the second (the hypothesis on c is S2N_HCR_GROUPS for the    *)
(* decoded first hello). The list of the policy is read through the chain    *)
(* conn -> config -> policy -> ECC preferences as in S2N_HCC_GROUP.          *)
(* ========================================================================= *)

let S2N_HCR_OLDC_STMT =
 `!(conn:int64) (s0:armstate) (ms:(byte list)list) (gs:int16 list)
   (oldc:num->int64) (config:int64) (override:int64) (cpolicy:int64)
   (pol:int64) (eccp:int64) (ecnt:byte) (ecurves:int64) (ecv:num->int64)
   (eids:num->int16).
    s2n_int_fresh conn ms s0 /\ S2N_HCP_MS_SHAPE ms /\
    (!c ch1 gs1. MEM c ms /\ ~(c = []) /\ HD c = tls_msg_client_hello /\
                 tls_msg_ch c = SOME ch1 /\ tls_ch_groups ch1 = SOME gs1
                 ==> gs1 = gs) /\
    (!j. j < 4
         ==> oldc j = read (memory :> bytes64
               (word_add conn
                 (word(s2n_connection__kex_params__mutually_supported_curves +
                       8 * j)))) s0) /\
    read (memory :> bytes64 (word_add conn (word 8))) s0 = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s0 = override /\
    read (memory :> bytes64 (word_add config (word 96))) s0 = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s0 = eccp /\
    ~(eccp = word 0) /\
    read (memory :> bytes8 eccp) s0 = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s0 = ecurves /\
    (!i. i < val ecnt
         ==> read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s0 =
             ecv i /\
             read (memory :> bytes16 (ecv i)) s0 = eids i)
    ==> !j. j < 4
            ==> oldc j = word 0 \/
                (j < val ecnt /\ oldc j = ecv j /\ MEM (eids j) gs)`;;

let S2N_HCR_OLDC = assume_spec S2N_HCR_OLDC_STMT;;
