(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Record protection of TLS 1.3 (RFC 8446, 5.2 and 5.3) over the AEAD        *)
(* primitives of the library: the protected record of a content, and the     *)
(* relation that a received record opens to a content. The nonce is          *)
(* tls_record_nonce, which s2n_record_parse_aead_spec.ml of the image uses.  *)
(* ========================================================================= *)

needs "common/tls13.ml";;

(* ------------------------------------------------------------------------- *)
(* The per-record nonce of RFC 8446, 5.3, for the IV iv (client_write_iv or  *)
(* server_write_iv) and the sequence number sn: sn in network byte order,    *)
(* padded to the left with zeros to the length of iv, XORed with iv.         *)
(* ------------------------------------------------------------------------- *)

let tls_record_nonce = new_definition
 `tls_record_nonce (iv:byte list) (sn:num) =
    MAP2 word_xor (tls_uint (LENGTH iv) sn) iv`;;

(* ------------------------------------------------------------------------- *)
(* PART 2. Record protection (RFC 8446, 5.2 and 5.3) over the AEAD           *)
(* primitives SEAL and OPEN of crypto_aead_contracts.ml, for an algorithm a, *)
(* a key k, the IV iv of the direction and the sequence number sn: the       *)
(* nonce is tls_record_nonce (above), the additional                         *)
(* data the record header, with the length of the encrypted_record, and the  *)
(* inner plaintext the content, its type and no padding.                     *)
(* ------------------------------------------------------------------------- *)

let tls_record_aad = new_definition
 `tls_record_aad (n:num) =
    CONS (word 23:byte) (APPEND (tls_u16 (word 0x303)) (tls_u16 (word n)))`;;

let tls_protect = new_definition
 `tls_protect (SEAL:num->byte list->byte list->byte list->byte list->byte list)
              (a:num) (k:byte list) (iv:byte list) (sn:num) (t:byte)
              (d:byte list) =
    tls_record (word 23, word 0x303,
      SEAL a k (tls_record_nonce iv sn)
        (tls_record_aad (LENGTH (tls_inner_plaintext (d,t,0)) + 16))
        (tls_inner_plaintext (d,t,0)))`;;

(* A received protected record r opens, under the key k and IV iv at the     *)
(* sequence number sn, to the content d of type t (padding removed). The     *)
(* only bound is that of the ciphertext (2^14 + 256 bytes, RFC 8446, 5.2:    *)
(* tls_get_ciphertext): the library's own bound on the inner plaintext (2^14 *)
(* + 17 bytes, any content length) is stricter, so the model is wider (item  *)
(* 1.4 of the second review; the first draft had 2^14 + 1).                  *)

let tls_unprotect = new_definition
 `tls_unprotect
    (OPEN:num->byte list->byte list->byte list->byte list->(byte list)option)
    (a:num) (k:byte list) (iv:byte list) (sn:num) (r:byte list)
    (t:byte) (d:byte list) <=>
    ?e inner pad.
      tls_decode tls_get_ciphertext r = SOME(word 23,word 0x303,e) /\
      OPEN a k (tls_record_nonce iv sn) (tls_record_aad (LENGTH e)) e =
      SOME inner /\
      tls_unpad 0 (REVERSE inner) = SOME(d,t,pad)`;;

(* A plaintext record (before any keys): type t, version 0x0303, fragment d. *)

let tls_plain = new_definition
 `tls_plain (t:byte) (d:byte list) = tls_record (t,word 0x303,d)`;;
