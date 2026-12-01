(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_evp_parse_params_point(point, params) in the image: the decoding  *)
(* of an encoded point into a key of AWS-LC (EVP_PKEY) for the curve of the  *)
(* struct s2n_ecc_evp_params at params (the curve pointer curve at 0 and the *)
(* key pointer at 8), with the EVP_PKEY functions of AWS-LC, called through  *)
(* the PLT with the contracts of crypto_kex_contracts.ml. The point is the   *)
(* struct s2n_blob at point (the data pointer pdata at 0 and the 32-bit size *)
(* psize at 8, with the bytes b at pdata); the curve is a struct             *)
(* s2n_ecc_named_curve, whose libcrypto_nid nid is read at offset 4 and      *)
(* whose share size ss (the length of an encoded point) is the byte at       *)
(* offset 16.                                                                *)
(*                                                                           *)
(* For a NULL pdata or curve the error S2N_ERR_NULL is reported, and for a   *)
(* size psize other than ss S2N_ERR_ECDHE_SERIALIZING; the result is -1 and  *)
(* nothing else changes. Otherwise the key is made with the parameters of    *)
(* the curve: for X25519 (nid 948) a new key (EVP_PKEY_new; S2N_ERR_BAD_     *)
(* MESSAGE if it is NULL) whose type is set to nid (EVP_PKEY_set_type, whose *)
(* result is checked only for being negative, which gives -1 without an     *)
(* error report), and for the other curves a context for the EC key type     *)
(* 408 (EVP_PKEY_CTX_new_id), initialized for parameter generation           *)
(* (EVP_PKEY_paramgen_init) with the curve nid                               *)
(* (EVP_PKEY_CTX_set_ec_paramgen_curve_nid), generates a key with the        *)
(* parameters (EVP_PKEY_paramgen, which stores it in the key pointer), and   *)
(* is freed (EVP_PKEY_CTX_free) on every path where it was made; failures    *)
(* report S2N_ERR_ECDHE_SERIALIZING. Then EVP_PKEY_set1_tls_encodedpoint     *)
(* sets the point b in the key, and its failure reports S2N_ERR_ECDHE_       *)
(* SERIALIZING. The result is 0 if all the calls succeed; the key pk is then *)
(* the public key pt (val nid) b of the group val nid. Otherwise the result  *)
(* is -1 (the statement does not say which error a failure of the library   *)
(* reports) and pk is NULL or a new key that the failed calls left (the code *)
(* does not free it). No other object of AWS-LC changes (evp_kex_frame at    *)
(* pk).                                                                      *)
(*                                                                           *)
(* The statement assumes that the key pointer of params is NULL on entry (as *)
(* for the new parameters of its callers), and that the structures that the *)
(* code reads (the blob, the curve pointer, the 32 bytes of the curve and    *)
(* the bytes of the point) are apart from what it changes. The function      *)
(* uses 48 bytes of stack for its frame and, below it, the sk bytes that the *)
(* AWS-LC functions may use.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecc_evp_parse_params_point"; "got_EVP_PKEY_new";
   "got_EVP_PKEY_set_type"; "got_EVP_PKEY_set1_tls_encodedpoint";
   "got_EVP_PKEY_CTX_new_id"; "got_EVP_PKEY_paramgen_init";
   "got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid"; "got_EVP_PKEY_paramgen";
   "got_EVP_PKEY_CTX_free"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_NULL"; "S2N_ERR_ECDHE_SERIALIZING"];;

let S2N_ECC_EVP_PARSE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!point params pdata psize b curve nid ss m pc returnaddress stackpointer
   tga pnf stf s1f cnf pif scf pgf cff sk ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) pt tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_new_contract pnf ea el ev sk ka kl kv ko /\
     evp_pkey_set_type_contract stf ea el ev sk ka kl kv ko /\
     evp_pkey_set1_tls_encodedpoint_contract s1f ea el ev sk ka kl kv ko pt /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add params (word 8),8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 48)),sk + 48;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (point,12))
         [word_sub stackpointer (word(sk + 48)),sk + 48; ka,kl;
          word_add params (word 8),8] /\
     ALL (nonoverlapping (params,8))
         [word_sub stackpointer (word(sk + 48)),sk + 48; ka,kl] /\
     (~(curve = word 0)
      ==> ALL (nonoverlapping (curve,32))
           [word_sub stackpointer (word(sk + 48)),sk + 48; ka,kl;
            word_add params (word 8),8]) /\
     (~(pdata = word 0)
      ==> ALL (nonoverlapping (pdata,val psize))
           [word_sub stackpointer (word(sk + 48)),sk + 48; ka,kl;
            word_add params (word 8),8])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_parse_params_point) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = point /\ read X1 s = params /\
               read (memory :> bytes64 point) s = pdata /\
               read (memory :> bytes32(word_add point (word 8))) s = psize /\
               read (memory :> bytelist(pdata,val psize)) s = b /\
               read (memory :> bytes64 params) s = curve /\
               read (memory :> bytes64(word_add params (word 8))) s =
               word 0 /\
               (~(curve = word 0)
                ==> read (memory :> bytes32(word_add curve (word 4))) s =
                    nid /\
                    read (memory :> bytes8(word_add curve (word 16))) s =
                    ss) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_new))) s =
               pnf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_set_type))) s =
               stf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_set1_tls_encodedpoint))) s =
               s1f /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
               cnf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                    s = scf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
               pgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if pdata = word 0 \/ curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes64(word_add params (word 8))) s =
                  word 0 /\
                  read (memory :> bytes(ka,kl)) s = m
                else if ~(val psize = val ss) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ECDHE_SERIALIZING /\
                  read (memory :> bytes64(word_add params (word 8))) s =
                  word 0 /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?pk m'. read (memory :> bytes64(word_add params (word 8)))
                               s = pk /\
                          read (memory :> bytes(ka,kl)) s = m' /\
                          evp_kex_frame kv ko m pk m' /\
                          (~(pk = word 0)
                           ==> kv m pk = NONE /\
                               ?v. kv m' pk = SOME(Kex_pkey v)) /\
                          (if read X0 s = word 0
                           then ~(pk = word 0) /\
                                kv m' pk =
                                SOME(Kex_pkey(Evp_pkey_public (val nid)
                                                (pt (val nid) b)))
                           else read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ECC_EVP_PARSE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_EVP_PARSE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
