(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statics of the tail L972 of the write pass that the environment of    *)
(* the top-level statement gives (D1b-xvi): the statement                    *)
(* S2N_L972_STATICS_REST of s2n_l972_statics.ml (assumed there, by the lifts *)
(* of the ServerHello and of the server's Finished: the label "derived" with *)
(* its blob and the 48 bytes of zeros of the data of the library) follows    *)
(* from the lemma S2N_L972_DERIVED_OF_ENV of                                 *)
(* s2n_contracts_discharged_hsfr_labels.ml (hyps 0), since the label and the *)
(* zeros are conjuncts of s2n_lib_static and the slots of the blob are       *)
(* relocated slots of the environment. The statement has the hypotheses of   *)
(* the environment of the hash function (s2n_srv_env_hyp) besides the image  *)
(* and s2n_srv_env; the lemma does not need the first.                       *)
(*                                                                           *)
(* The theorem S2N_L972_STATICS_REST_PROVED has the statement of the assumed *)
(* one (the same term), and no hypothesis; the link counts the assumption   *)
(* of S2N_L972_STATICS_REST (and so the hypothesis of S2N_L972_STATICS and   *)
(* of the theorems that use it) as discharged by it.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_statics.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_hsfr_labels.ml";;

let S2N_L972_STATICS_REST_PROVED = prove
 (S2N_L972_STATICS_REST_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `s:armstate`] S2N_L972_DERIVED_OF_ENV) THEN
  ASM_REWRITE_TAC[]);;

let () =
  if not(aconv (concl S2N_L972_STATICS_REST_PROVED)
               S2N_L972_STATICS_REST_STMT) ||
     hyp S2N_L972_STATICS_REST_PROVED <> []
  then failwith "S2N_L972_STATICS_REST_PROVED: the statement or hypotheses";;
