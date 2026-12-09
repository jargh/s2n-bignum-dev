(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF THE ENVIRONMENT, THE CONFIGURATION AND THE HEAP POINTERS *)
(* TO THE WRITES OF THE CALL OF s2n_read_full_record THAT DOES NOT PARSE THE *)
(* RECORD.                                                                   *)
(*                                                                           *)
(* The failed outcome of a read whose record does not parse may also write   *)
(* the pointers client and server of the connection (conn+576 and conn+584), *)
(* which the part Kn reads (s2n_rio_misc_rest), so S2N_RIO_KBLIND_N does not *)
(* apply to it. The parts of the invariant that the failed outcome needs     *)
(* from the blindness (the environment of the image, s2n_srv_env, the        *)
(* configuration, s2n_cfg_ok, and the pointers of the owned blocks of the    *)
(* connection, s2n_srv_heap, at the new heap model) do not read them:        *)
(* S2N_RIO_KBLIND_C has the antecedent of S2N_RIO_KBLIND_N                   *)
(* (s2n_rio_kblind_spec.ml) and holds of the three parts at every state that *)
(* agrees with s outside the regions of N and these two pointers, except on  *)
(* the free bytes of the allocator.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__client"; "s2n_connection__server"];;

let S2N_RIO_KBLIND_C_STMT =
  s2n_rio_kb_stmt ""
   ("s2n_rio_blind \
       (\\s'. s2n_srv_env pc imp hs12 sm12 s' /\\ s2n_cfg_ok pc conn s' /\\ \
              s2n_srv_heap conn live (h':H) s') \
       (APPEND (s2n_rio_wrd conn s) \
          (APPEND (s2n_rio_wcp conn s) [" ^ s2n_rio_kb_win ^ "; ka,kl; \
             word_add conn (word s2n_connection__client),8; \
             word_add conn (word s2n_connection__server),8])) \
       regions live h s");;

let () =
  let t = S2N_RIO_KBLIND_C_STMT in
  if frees t <> [] then
    failwith ("KBLIND_C has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
  then failwith "KBLIND_C has invented type variables";;

let S2N_RIO_KBLIND_C = assume_spec S2N_RIO_KBLIND_C_STMT;;
