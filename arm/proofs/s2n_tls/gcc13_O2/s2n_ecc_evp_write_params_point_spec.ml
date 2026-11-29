(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_evp_write_params_point(params, out) in the image: the writing of  *)
(* the public key of the struct s2n_ecc_evp_params at params (the curve at   *)
(* 0, a struct s2n_ecc_named_curve whose share_size cs is the byte at 16,    *)
(* and the key pkey at 8) to the struct s2n_stuffer at out (data pointer     *)
(* bdata, size bsize, write cursor wc, high water mark hwm and flags byte    *)
(* fl, as in s2n_stuffer_write_bytes_spec.ml). In TLS 1.3 these are the      *)
(* bytes of the key_exchange field of a KeyShareEntry (RFC 8446, 4.2.8): the *)
(* encoding pub g k of the public key of the key pair (g,k), whose length    *)
(* the code checks against the share size of the curve (the 32 bytes of the  *)
(* X25519 public value, or for the NIST curves the uncompressed point of     *)
(* 4.2.8.2: the byte 4 and the two coordinates, 65, 97 or 133 bytes).        *)
(*                                                                           *)
(* If params, the curve, the key or out is NULL, the error S2N_ERR_NULL is   *)
(* reported and the result is -1, with nothing else changed. Otherwise       *)
(* AWS-LC's EVP_PKEY_get1_tls_encodedpoint (with the contract of             *)
(* crypto_kex_contracts.ml) gives the encoding in a buffer of its own, of    *)
(* the length that it returns; if the length is not cs, the error            *)
(* S2N_ERR_ECDHE_SERIALIZING is reported and the result is -1; otherwise the *)
(* cs bytes are written with s2n_stuffer_write_bytes, and the result is 0:   *)
(* the cs bytes after the write cursor are pub g k, the write cursor         *)
(* advances by cs and the high water mark becomes the larger of itself and   *)
(* the new cursor. The buffer, if any, is freed with OPENSSL_free, so that   *)
(* no object of AWS-LC changes (evp_kex_frame at NULL).                      *)
(*                                                                           *)
(* The statement assumes that a nonzero share size cs fits before the end of *)
(* the stuffer's data (which is not NULL and does not wrap around the end of *)
(* the address space), so that s2n_stuffer_write_bytes does not grow the     *)
(* stuffer. The function uses 48 bytes of stack for its frame and, below it, *)
(* the sk bytes that the AWS-LC functions may use or the 128 bytes of        *)
(* s2n_stuffer_write_bytes (two stack regions).                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecc_evp_write_params_point"; "s2n_stuffer_write_bytes";
   "got_EVP_PKEY_get1_tls_encodedpoint"; "got_OPENSSL_free"; "got_memmove";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL";
   "S2N_ERR_ECDHE_SERIALIZING"];;

let S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params out curve pkey cs g k bdata bsize wc hwm fl m pc returnaddress
   stackpointer tga mmf gef osf sk ka kl (kv:num->int64->kex_obj option)
   (ko:num->K) (pub:num->num->byte list) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     evp_pkey_get1_tls_encodedpoint_contract gef ea el ev sk ka kl kv ko pub /\
     openssl_free_contract osf ea el ev sk ka kl kv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,16))
           [word_sub stackpointer (word(sk + 48)),sk + 48;
            word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
            ka,kl]) /\
     (~(params = word 0) /\ ~(curve = word 0) /\ ~(pkey = word 0) /\
      ~(out = word 0)
      ==> kv m pkey = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
          ~(cs = word 0) /\ val wc + val cs <= val bsize /\
          ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (curve,32))
           [word_sub stackpointer (word(sk + 48)),sk + 48;
            word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
            ka,kl] /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 48)),sk + 48;
            word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
            ea,el; ka,kl; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 48)),sk + 48;
            word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
            ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_write_params_point) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\ read X1 s = out /\
               (~(params = word 0)
                ==> read (memory :> bytes64 params) s = curve /\
                    read (memory :> bytes64(word_add params (word 8))) s =
                    pkey /\
                    (~(curve = word 0)
                     ==> read (memory :> bytes8(word_add curve (word 16))) s =
                         cs)) /\
               (~(out = word 0)
                ==> read (memory :> bytes64 out) s = bdata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    bsize /\
                    read (memory :> bytes32(word_add out (word 28))) s = wc /\
                    read (memory :> bytes32(word_add out (word 32))) s = hwm /\
                    read (memory :> bytes8(word_add out (word 36))) s = fl) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_get1_tls_encodedpoint))) s =
               gef /\
               read (memory :> bytes64(word(pc + got_OPENSSL_free))) s = osf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if params = word 0 \/ curve = word 0 \/ pkey = word 0 \/
                   out = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m (word 0) m' /\
                       (if read X0 s = word 0
                        then LENGTH(pub g k) = val cs /\
                             read (memory :> bytelist
                                    (word_add bdata (word(val wc)),val cs)) s =
                             pub g k /\
                             read (memory :> bytes32
                                    (word_add out (word 28))) s =
                             word(val wc + val cs) /\
                             read (memory :> bytes32
                                    (word_add out (word 32))) s =
                             word(MAX (val hwm) (val wc + val cs))
                        else read X0 s = word 0xffffffff /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_ECDHE_SERIALIZING /\
                             read (memory :> bytes32
                                    (word_add out (word 28))) s =
                             wc /\
                             read (memory :> bytes32
                                    (word_add out (word 32))) s =
                             hwm)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(word_sub stackpointer (word 176),176);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if params = word 0 \/ curve = word 0 \/ pkey = word 0 \/
               out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val cs);
                            memory :> bytes(word_add out (word 28),8)]))`;;

let S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
