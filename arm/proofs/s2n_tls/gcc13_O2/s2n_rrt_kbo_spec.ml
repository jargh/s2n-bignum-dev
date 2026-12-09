(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* TWO BLINDNESS LEMMAS FOR THE RECORDS THAT THE CALL OF                     *)
(* s2n_read_full_record OPENS (assumed lemmas, requested from the owner of   *)
(* the zone of the read: s2n_rio_kzone.ml, s2n_rio_kzone_n.ml,               *)
(* s2n_rio_kzone_a.ml).                                                      *)
(*                                                                           *)
(* S2N_RIO_KBLIND_R: the sequence numbers and IVs of the record layer        *)
(* (s2n_rel_rec) at the state after the call, for the records ri' of the     *)
(* ghost state: the call writes the client's sequence number of the crypto   *)
(* parameters (the protected record counts one more), and keeps the IVs and  *)
(* the server's sequence number, which the zone has as pieces of the two     *)
(* blocks; the antecedent has the new value of the client's sequence number  *)
(* of the secure block, as the clauses of s2n_rel_rec for the traces with    *)
(* one or two Finished messages state it.                                    *)
(*                                                                           *)
(* S2N_RIO_KBLIND_AM is S2N_RIO_KBLIND_A (s2n_rio_kblind_a_spec.ml) with the *)
(* eight equalities mdr m' c = mdr m c of the digest contexts of the         *)
(* handshake hashes replaced by the implications that the frame of the       *)
(* digest functions gives: for the plain records (the null cipher) the       *)
(* callee gives s2n_hmac_frame, every relation that held of a context other  *)
(* than the two of the record MAC still holds (!a bs. mdr m c a bs ==>       *)
(* mdr m' c a bs), and the relation mdr has no converse. The hashes          *)
(* (s2n_int_hashes) are positive in mdr, so the conclusion is the same. The  *)
(* antecedent and the regions are those of S2N_RIO_KBLIND_A, and it serves  *)
(* the AEAD records too (the equalities imply the implications).             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_a_spec.ml";;

(* the decoders of the new contents: those of pkv, aeadv, blkv, cipv and kv *)
(* are equal, the relation of each digest context is preserved              *)
let s2n_rrt_dec_am : string =
  String.concat " /\\ "
   (map (fun d -> d ^ " (" ^ s2n_rka_m' ^ ") = " ^ d ^ " (" ^ s2n_rka_m ^ ")")
        ["pkv"; "aeadv"; "blkv"; "cipv"; "kv"] @
    map (fun off ->
          "(!a bs. mdr (" ^ s2n_rka_m ^ ") (" ^ s2n_rka_ctx off ^
          ") a bs ==> mdr (" ^ s2n_rka_m' ^ ") (" ^ s2n_rka_ctx off ^
          ") a bs)")
        [472; 32; 88; 144; 200; 256; 312; 368]);;

let S2N_RIO_KBLIND_AM_STMT =
  s2n_rio_kb_stmt ""
   ("s2n_rio_blind \
       (\\s'. (" ^ s2n_rrt_dec_am ^ ") \
              ==> s2n_cfg_rel pkv ka kl conn cfg s' /\\ \
                  s2n_int_aead P ka kl aeadv blkv cipv conn \
                    (tls_ev_msgs (tls_g_tr g')) (tls_g_ss g') s' /\\ \
                  s2n_int_kex P ka kl kv conn \
                    (tls_ev_msgs (APPEND (tls_g_tr g') (tls_g_fl g'))) \
                    (tls_g_fl g') (tls_g_ss g') s' /\\ \
                  (" ^ s2n_rka_mac_at "s'" ^ " \
                   ==> s2n_int_hashes pc mds mdr ka kl P conn \
                         (tls_ev_msgs (tls_g_tr g')) (tls_g_fl g') s')) \
       (APPEND (s2n_rio_wrd conn s) \
          (APPEND (s2n_rio_wcp conn s) [" ^ s2n_rio_kb_win ^ "; ka,kl])) \
       regions live h s");;

(* the client's sequence number of the secure block *)
let s2n_rrt_cseq (st:string) : string =
  "read (memory :> bytelist (word_add (read (memory :> bytes64 \
     (word_add conn (word s2n_connection__secure))) s) \
     (word s2n_crypto_parameters__client_sequence_number),8)) " ^ st;;

let S2N_RIO_KBLIND_R_STMT =
  s2n_rio_kb_stmt ""
   ("s2n_rio_blind \
       (\\s'. ((tls_nfin (tls_ev_msgs (tls_g_tr g')) = 1 \
                 ==> " ^ s2n_rrt_cseq "s'" ^ " = \
                     tls_uint 8 (LENGTH (FILTER tls_rec_prot \
                                         (tls_g_ri g')))) /\\ \
                (tls_nfin (tls_ev_msgs (tls_g_tr g')) = 2 \
                 ==> " ^ s2n_rrt_cseq "s'" ^ " = tls_uint 8 0)) \
               ==> s2n_rel_rec P conn (tls_g_tr g') (tls_g_ri g') \
                     (tls_g_ro g') (tls_g_ss g') s') \
       (APPEND (s2n_rio_wrd conn s) \
          (APPEND (s2n_rio_wcp conn s) [" ^ s2n_rio_kb_win ^ "; ka,kl])) \
       regions live h s");;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then
    failwith (n ^ " has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
  then failwith (n ^ " has invented type variables"))
 ["KBLIND_AM",S2N_RIO_KBLIND_AM_STMT; "KBLIND_R",S2N_RIO_KBLIND_R_STMT];;

let S2N_RIO_KBLIND_AM = assume_spec S2N_RIO_KBLIND_AM_STMT;;
let S2N_RIO_KBLIND_R = assume_spec S2N_RIO_KBLIND_R_STMT;;
