(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The presence of the extension types in the table of the parsed hello, at  *)
(* the instance of the ClientHello chain: a lemma in the form of the ghost   *)
(* extraction lemmas of s2n_hsl_ch_ghosts_spec.ml, with the same leaf as     *)
(* S2N_KT_INST_HYP of s2n_chv2_kt_inst_spec.ml (the invariant and the ghost  *)
(* equations at the entry s0 of the handler as antecedent, the quantified    *)
(* hello, parsed connection c0, stored connections cci and ccx and table pt  *)
(* of the parse), and a conclusion about the table pt of the parse:          *)
(*  - for every type j of the 20 of the library (S2N_KT_IANA j), the entry   *)
(*    of the type is in the table (S2N_KT_PRES pt j: its data pointer is     *)
(*    not NULL) exactly if the extension of that type is in the hello that   *)
(*    the machine decodes (tls_ch_ext of the repaired hello is not NONE);    *)
(*  - the scope of the handler: the hello has supported_versions (43) and    *)
(*    has neither early_data (42), quic_transport_parameters (57) nor        *)
(*    pre_shared_key (41), so that the entries of the types 15 (57) and 19   *)
(*    (41) of the table are not present (their callbacks are not called and  *)
(*    their if_missing functions are).                                       *)
(* The hello is that of the first ClientHello or the second one after a     *)
(* HelloRetryRequest, as in the other instance lemmas.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_spec.ml";;

let s2n_kt_pres_concl =
 `(!j. j < 20
       ==> (S2N_KT_PRES (pt:num) j <=>
            ~(tls_ch_ext (tls_ch_repair (ClientHello (hv:int16)
                (hr:byte list) (hsid:byte list) (hcs:int16 list)
                (hcm:byte list) (hes:tls_exts option)))
               (S2N_KT_IANA j) = NONE))) /\
  ~(tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
      (word 43:int16) = NONE) /\
  tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
      (word 42:int16) = NONE /\
  tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
      (word 57:int16) = NONE /\
  tls_ch_ext (tls_ch_repair (ClientHello hv hr hsid hcs hcm hes))
      (word 41:int16) = NONE /\
  ~S2N_KT_PRES pt 15 /\ ~S2N_KT_PRES pt 19`;;

let S2N_KT_INST_PRES_STMT =
  s2n_hsl_ch_mk_lemma [] [s2n_kt_inst_leaf true s2n_kt_pres_concl];;

let () =
  if frees S2N_KT_INST_PRES_STMT <> []
  then failwith "s2n_chv2_kt_inst_pres: free variables in the statement";;

let S2N_KT_INST_PRES = let th = assume_spec S2N_KT_INST_PRES_STMT in
                       fun () -> th;;
