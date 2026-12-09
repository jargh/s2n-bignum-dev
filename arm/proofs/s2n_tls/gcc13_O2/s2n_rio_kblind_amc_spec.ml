(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF THE PARTS Ka OF THE INVARIANT THAT DO NOT READ THE       *)
(* DECODER OF THE AEAD CONTEXTS, FOR THE CALL OF s2n_read_full_record WHEN   *)
(* A RECORD FAILS TO DECRYPT (assumed lemma, requested by the owner of the   *)
(* driver of the read).                                                      *)
(*                                                                           *)
(* S2N_RIO_KBLIND_AM (s2n_rrt_kbo_spec.ml) asks for the equality             *)
(* aeadv m' = aeadv m of the decoder of the AEAD contexts, which the         *)
(* decryption contract does not give after a failure: it only says that the  *)
(* context still decodes (~(aeadv m' actx = NONE)) and lets the object of    *)
(* the context change (aead_frame). The parts of the invariant that the      *)
(* failed outcome needs from the blindness do not read aeadv: s2n_cfg_rel    *)
(* reads the region of AWS-LC (ka,kl) only through pkv, s2n_int_kex through  *)
(* kv, and s2n_int_hashes through the decoder mdr of the digest contexts.    *)
(* The part that reads aeadv (with blkv and cipv) is s2n_int_aead, which is  *)
(* not in the conclusion here.                                               *)
(*                                                                           *)
(* S2N_RIO_KBLIND_AMC has the antecedent and the regions of                  *)
(* S2N_RIO_KBLIND_AM and, at every state that agrees with s outside the      *)
(* regions (the free bytes of the allocator excepted), one clause for each   *)
(* part, with only the hypothesis that the part needs:                       *)
(*  - pkv m' = pkv m: s2n_cfg_rel at s';                                     *)
(*  - kv m' = kv m: s2n_int_kex at s';                                       *)
(*  - the eight forward implications mdr m c a bs ==> mdr m' c a bs of the   *)
(*    digest contexts c of the handshake hashes (as in AM): s2n_int_hashes   *)
(*    at s' under its last conjunct (the HMAC state of the record MAC, as in *)
(*    S2N_RIO_KBLIND_A and AM).                                              *)
(* The equalities of blkv, cipv and aeadv are not hypotheses.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_a_spec.ml";;

(* the forward implications of the decoder of the digest contexts, at the    *)
(* eight contexts of the handshake hashes                                    *)
let s2n_rkq_dig : string =
  String.concat " /\\ "
   (map (fun off ->
          "(!a bs. mdr (" ^ s2n_rka_m ^ ") (" ^ s2n_rka_ctx off ^
          ") a bs ==> mdr (" ^ s2n_rka_m' ^ ") (" ^ s2n_rka_ctx off ^
          ") a bs)")
        [472; 32; 88; 144; 200; 256; 312; 368]);;

let S2N_RIO_KBLIND_AMC_STMT =
  s2n_rio_kb_stmt ""
   ("s2n_rio_blind \
       (\\s'. (pkv (" ^ s2n_rka_m' ^ ") = pkv (" ^ s2n_rka_m ^ ") \
               ==> s2n_cfg_rel pkv ka kl conn cfg s') /\\ \
              (kv (" ^ s2n_rka_m' ^ ") = kv (" ^ s2n_rka_m ^ ") \
               ==> s2n_int_kex P ka kl kv conn \
                     (tls_ev_msgs (APPEND (tls_g_tr g') (tls_g_fl g'))) \
                     (tls_g_fl g') (tls_g_ss g') s') /\\ \
              ((" ^ s2n_rkq_dig ^ ") \
               ==> (" ^ s2n_rka_mac_at "s'" ^ " \
                    ==> s2n_int_hashes pc mds mdr ka kl P conn \
                          (tls_ev_msgs (tls_g_tr g')) (tls_g_fl g') s'))) \
       (APPEND (s2n_rio_wrd conn s) \
          (APPEND (s2n_rio_wcp conn s) [" ^ s2n_rio_kb_win ^ "; ka,kl])) \
       regions live h s");;

let () =
  let t = S2N_RIO_KBLIND_AMC_STMT in
  if frees t <> [] then
    failwith ("KBLIND_AMC has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
  then failwith "KBLIND_AMC has invented type variables";;

let S2N_RIO_KBLIND_AMC = assume_spec S2N_RIO_KBLIND_AMC_STMT;;
