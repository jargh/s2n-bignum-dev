(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The versions of the ClientHello at the instance of the chain, in the form *)
(* of S2N_KT_INST_PRES (the leaf of S2N_KT_INST_HYP): the hello that the     *)
(* machine decodes has the extension supported_versions (43), whose data     *)
(* decode with the decoder of the image to a list of versions that contains  *)
(* 0x0304, so that the callback of the type 0 selects TLS 1.3 when the       *)
(* server supports it.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_spec.ml";;

let s2n_kt_vers_concl =
 `?es d vs. (hes:tls_exts option) = SOME es /\
            tls_find_ext (word 43:int16) es = SOME(d:byte list) /\
            s2n_get_supported_versions_gcc13_O2 d = SOME(vs:int16 list,[]) /\
            MEM (word 0x0304:int16) vs`;;

let S2N_KT_INST_VERS_STMT =
  s2n_hsl_ch_mk_lemma [] [s2n_kt_inst_leaf true s2n_kt_vers_concl];;

let () =
  if frees S2N_KT_INST_VERS_STMT <> []
  then failwith "s2n_chv2_kt_inst_vers: free variables in the statement";;

let S2N_KT_INST_VERS = let th = assume_spec S2N_KT_INST_VERS_STMT in
                       fun () -> th;;
