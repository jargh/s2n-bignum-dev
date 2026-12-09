(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF THE PARTS Ka OF THE INVARIANT TO THE WRITES OF THE CALL  *)
(* OF s2n_read_full_record WHEN THE REGION OF AWS-LC HAS CHANGED BUT ITS     *)
(* DECODERS ARE TIED.                                                        *)
(*                                                                           *)
(* The parts of s2n_rio_Ka (s2n_rio_kblind_spec.ml) read AWS-LC's region     *)
(* (ka,kl) only through the decoders of its contents m (pkv for the keys of  *)
(* the certificates, aeadv, blkv and cipv for the AEAD and cipher contexts   *)
(* of the session keys, kv for the key exchange objects and mdr for the      *)
(* digest contexts). S2N_RIO_KBLIND_F needs the contents to be kept; the     *)
(* outcomes in which the region has changed (the error blinding, the open    *)
(* of a record) give instead that the decoders of the new contents m' agree  *)
(* with those of m on what the parts read. S2N_RIO_KBLIND_A has the          *)
(* antecedent of S2N_RIO_KBLIND_N and, at every state that agrees with s     *)
(* outside the regions of N ((ka,kl) among them) and whose contents m' of    *)
(* (ka,kl) have the decoders of m:                                           *)
(*  - pkv m' = pkv m, aeadv m' = aeadv m, blkv m' = blkv m, cipv m' =        *)
(*    cipv m and kv m' = kv m (as functions);                                *)
(*  - mdr m' c = mdr m c for the eight digest contexts c of the handshake    *)
(*    hashes (the pointers stored at 32, 88, 144, 200, 256, 312, 368 and     *)
(*    472 bytes after the pointer hs of the handshake hashes, as read at s); *)
(* the parts hold at s': s2n_cfg_rel, s2n_int_aead and s2n_int_kex, and      *)
(* s2n_int_hashes under its last conjunct (the HMAC state of the record MAC  *)
(* of the initial parameters, in the first 472 bytes of that block, which    *)
(* the read writes when it opens a record: the conjunct is for the caller to *)
(* prove from the frame of the callee).                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__hashes"; "s2n_connection__initial";
   "s2n_crypto_parameters__client_record_mac"];;

(* the contents of AWS-LC's region at s and at s' *)
let s2n_rka_m = "read (memory :> bytes(ka,kl)) s"
and s2n_rka_m' = "read (memory :> bytes(ka,kl)) s'";;

(* the pointer of the a-th digest context of the handshake hashes at s *)
let s2n_rka_ctx (off:int) : string =
  "read (memory :> bytes64 (word_add (read (memory :> bytes64 (word_add \
   conn (word s2n_connection__handshake__hashes))) s) (word " ^
  string_of_int off ^ "))) s";;

(* the decoders of the new contents agree with those of the old: the        *)
(* decoders of the contents (pkv, aeadv, blkv, cipv, kv) and the one of the  *)
(* digest contexts (mdr) at the contexts of the handshake hashes            *)
let s2n_rka_dec_mdr : string =
  String.concat " /\\ "
   (map (fun off ->
          "mdr (" ^ s2n_rka_m' ^ ") (" ^ s2n_rka_ctx off ^ ") = mdr (" ^
          s2n_rka_m ^ ") (" ^ s2n_rka_ctx off ^ ")")
        [472; 32; 88; 144; 200; 256; 312; 368]);;

let s2n_rka_dec : string =
  String.concat " /\\ "
   (map (fun d -> d ^ " (" ^ s2n_rka_m' ^ ") = " ^ d ^ " (" ^ s2n_rka_m ^ ")")
        ["pkv"; "aeadv"; "blkv"; "cipv"; "kv"] @ [s2n_rka_dec_mdr]);;

(* the last conjunct of s2n_int_hashes at the state st: the HMAC state of    *)
(* the record MAC of the initial parameters, with its four contexts apart    *)
(* from the eight contexts of the handshake hashes (D1b-xiv, B2)             *)
let s2n_rka_mac_at (st:string) : string =
  "(let ini = read (memory :> bytes64 \
      (word_add conn (word s2n_connection__initial))) " ^ st ^ " in \
    ?ictx ikctx octx okctx mkey. \
      s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P) \
        (read (memory :> bytes(ka,kl)) " ^ st ^ ") \
        (word_add ini (word s2n_crypto_parameters__client_record_mac)) \
        ictx ikctx octx okctx 0 mkey " ^ st ^ " /\\ \
      ALL (\\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 \
            (\\a. read (memory :> bytes64 (word_add (read (memory :> bytes64 \
              (word_add conn (word s2n_connection__handshake__hashes))) " ^
  st ^ ") (word (if a = 0 then 440 + 32 else 56 * (a - 1) + 32)))) " ^
  st ^ "))) [ictx; ikctx; octx; okctx])";;

let S2N_RIO_KBLIND_A_STMT =
  s2n_rio_kb_stmt ""
   ("s2n_rio_blind \
       (\\s'. (" ^ s2n_rka_dec ^ ") \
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

let () =
  let t = S2N_RIO_KBLIND_A_STMT in
  if frees t <> [] then
    failwith ("KBLIND_A has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
  then failwith "KBLIND_A has invented type variables";;

let S2N_RIO_KBLIND_A = assume_spec S2N_RIO_KBLIND_A_STMT;;
