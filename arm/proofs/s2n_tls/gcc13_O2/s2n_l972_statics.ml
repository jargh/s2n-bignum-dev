(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Static facts that the tail of the write pass (s2n_negotiate_impl, offsets *)
(* 972 to 1036) needs of the environment of the top-level statement. They    *)
(* are the statics that the secrets update reads when it extracts the next   *)
(* secret of the key schedule (the Handshake Secret for the ServerHello, the *)
(* Master Secret for the server's Finished): the digests of the empty string *)
(* of the two hashes in the data of the library (the digests that the hash   *)
(* function H of the environment gives for the empty message), the label     *)
(* "derived" with its blob, and the 48 bytes of zeros of the data.           *)
(*                                                                           *)
(* The digests are PROVED from the environment (s2n_hfr_empty_digests of     *)
(* s2n_srv_env_lib and the two last conjuncts of s2n_lib_init, D1b-xv). The  *)
(* label "derived" and the zeros are ASSUMED (S2N_L972_STATICS_REST) until   *)
(* they are conjuncts of s2n_lib_static (an item of D1b-xvi, with a lemma    *)
(* of the same statement).                                                   *)
(*                                                                           *)
(* The statements have the hypotheses of the environment (s2n_srv_env_hyp:   *)
(* it is the one that gives the hash function H), the image and s2n_srv_env  *)
(* for a state s. S2N_L972_STATICS is shared by the lifts of the ServerHello *)
(* and of the server's Finished (s2n_l972_fin_*.ml and the files of the      *)
(* ServerHello).                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_ws_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["got_s2n_tls13_label_derived_secret"; "data_s2n_tls13_label_derived_secret";
   "data_s2n_tls13_label_derived_secret_data"; "data_zero_value_bytes";
   "data_sha256_empty_digest"; "data_sha384_empty_digest"];;

let s2n_l972_statics_stmt (conc:term) =
  let env = lhand(snd(strip_forall(concl s2n_srv_env_hyp))) in
  let vs = snd(strip_comb env) in
  let ant = list_mk_conj
    [env;
     `aligned_bytes_loaded (s:armstate) (word pc:int64)
        s2n_tls_libs2n_gcc13_O2_mc`;
     `s2n_srv_env pc imp (hs12:num) (sm12:num) (s:armstate)`] in
  list_mk_forall(vs @ [`hs12:num`; `sm12:num`; `s:armstate`],
                 mk_imp(ant,conc));;

let S2N_L972_EMPTY_DIGESTS_STMT =
  s2n_l972_statics_stmt
   `s2n_tls13_empty_digests_gcc13_O2 (H:tls_hashf) pc (s:armstate)`;;

let S2N_L972_STATICS_REST_STMT =
  s2n_l972_statics_stmt
   `s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_derived_secret
      data_s2n_tls13_label_derived_secret
      data_s2n_tls13_label_derived_secret_data "derived" s /\
    read (memory :> bytes(word(pc + data_zero_value_bytes),48)) s = 0`;;

let S2N_L972_STATICS_STMT =
  s2n_l972_statics_stmt
   `s2n_tls13_empty_digests_gcc13_O2 (H:tls_hashf) pc (s:armstate) /\
    s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_derived_secret
      data_s2n_tls13_label_derived_secret
      data_s2n_tls13_label_derived_secret_data "derived" s /\
    read (memory :> bytes(word(pc + data_zero_value_bytes),48)) s = 0`;;

let () = if frees S2N_L972_STATICS_STMT <> [] ||
            frees S2N_L972_EMPTY_DIGESTS_STMT <> [] ||
            frees S2N_L972_STATICS_REST_STMT <> []
         then failwith "S2N_L972_STATICS_STMT: free variables";;

(* the digests of the empty string: the hash function of the environment and *)
(* the two buffers of the library                                            *)
let S2N_L972_EMPTY_DIGESTS_OF_ENV = prove
 (S2N_L972_EMPTY_DIGESTS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_tls13_empty_digests_gcc13_O2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_env_hyp"
        with Failure _ -> false)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
                                  s2n_hfr_empty_digests] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_env"
        with Failure _ -> false)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(REWRITE_RULE[s2n_srv_env; s2n_lib_init; LET_DEF;
                                  LET_END_DEF] th))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972_STATICS_REST = assume_spec S2N_L972_STATICS_REST_STMT;;

let S2N_L972_STATICS = prove
 (S2N_L972_STATICS_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_L972_EMPTY_DIGESTS_OF_ENV) THEN
  MP_TAC(SPEC_ALL S2N_L972_STATICS_REST) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;
