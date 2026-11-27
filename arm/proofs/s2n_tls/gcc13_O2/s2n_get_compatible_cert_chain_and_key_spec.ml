(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_get_compatible_cert_chain_and_key(conn, t) in the image: the          *)
(* certificate chain and key that the struct s2n_connection at conn would    *)
(* use for the certificate type t (a 32-bit index into arrays of 4           *)
(* pointers, one per type). If the byte ex at                                *)
(* s2n_connection__handshake_params__exact_sni_match_exists is not 0, it is  *)
(* the pointer em of index t in the array                                    *)
(* s2n_connection__handshake_params__exact_sni_matches; otherwise, if the    *)
(* byte wc at s2n_connection__handshake_params__wc_sni_match_exists is not   *)
(* 0, the pointer wm of index t in s2n_connection__handshake_params__        *)
(* wc_sni_matches; otherwise the pointer dc of index t in the array          *)
(* s2n_config__default_certs_by_type of the struct s2n_config at config,     *)
(* the pointer at s2n_connection__config. The result is that pointer (NULL   *)
(* if there is no such certificate), as s2n_compatible_cert_gcc13_O2 below   *)
(* gives it. The code does not test conn or config for NULL, so the          *)
(* statement is for any pointers (the values read are those of the           *)
(* precondition). The function uses no stack and writes no memory.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "s2n_connection__handshake_params__exact_sni_matches");;
let () = ignore(layout "s2n_config__default_certs_by_type");;

(* The certificate chosen, from the two flags and the three pointers.        *)

let s2n_compatible_cert_gcc13_O2 = new_definition
 `s2n_compatible_cert_gcc13_O2 (ex:byte) (wc:byte) (em:int64) (wm:int64)
                               (dc:int64) =
    if ~(ex = word 0) then em else if ~(wc = word 0) then wm else dc`;;

let S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn t ex wc em wm config dc pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     val t < 4
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_get_compatible_cert_chain_and_key) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\ read W1 s = t /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__exact_sni_match_exists)))
                    s = ex /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__wc_sni_match_exists)))
                    s = wc /\
               read (memory :> bytes64(word_add conn (word
                 (s2n_connection__handshake_params__exact_sni_matches +
                  8 * val t)))) s = em /\
               read (memory :> bytes64(word_add conn (word
                 (s2n_connection__handshake_params__wc_sni_matches +
                  8 * val t)))) s = wm /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes64(word_add config (word
                 (s2n_config__default_certs_by_type + 8 * val t)))) s = dc)
          (\s. read PC s = returnaddress /\
               read X0 s = s2n_compatible_cert_gcc13_O2 ex wc em wm dc)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
