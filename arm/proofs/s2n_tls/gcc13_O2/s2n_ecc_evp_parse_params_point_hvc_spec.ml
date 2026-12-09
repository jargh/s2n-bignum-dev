(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_evp_parse_params_point(point, params) in the image with the       *)
(* verdict of the library: the statement of                                  *)
(* s2n_ecc_evp_parse_params_point_spec.ml (read it for the description of    *)
(* the function: the decoding of an encoded point into a key of AWS-LC for   *)
(* the curve of params) for the contracts of AWS-LC of                       *)
(* s2n_lib_vc_hvc_spec.ml (the seven contracts of the decoder that do not    *)
(* fail, and the verdict of the point and the value of the key in ONE        *)
(* contract for EVP_PKEY_set1_tls_encodedpoint) in place of the generic      *)
(* ones, with three changes.                                                 *)
(*  (1) The curve is one that the image has: its libcrypto NID is that of    *)
(*      X25519 (948) or of a NIST curve (415, 715, 716), and its share size  *)
(*      byte is the size of the points of the group, ssz (the parameter of   *)
(*      the contract of the point: tls_nid_share_size in the environment).   *)
(*  (2) The result of the library's verdict: for a point of the share size,  *)
(*      the result is 0 exactly when the point is valid in the group, ptv    *)
(*      (val nid) b (a failure of the decoder is then no failure of the      *)
(*      library: the other six calls succeed).                               *)
(*  (3) The rest of the postcondition is that of the generic statement: in  *)
(*      particular the result 0 gives the key that is the public key of the  *)
(*      group for the point (pt (val nid) b).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_parse_params_point_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_lib_vc_hvc_spec.ml";;

let S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!point params pdata psize b curve nid ss m pc returnaddress stackpointer
   tga pnf stf s1f cnf pif scf pgf cff sk ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) pt
   (ptv:num->byte list->bool) (ssz:num->num) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_new_vc_contract pnf ea el ev sk ka kl kv ko /\
     evp_pkey_set_type_vc_contract stf ea el ev sk ka kl kv ko /\
     evp_pkey_set1_tls_encodedpoint_vc_contract s1f ea el ev sk ka kl kv ko
      pt ptv ssz /\
     evp_pkey_ctx_new_id_vc_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_vc_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_vc_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_vc_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     (~(curve = word 0)
      ==> (val(nid:int32) = 948 \/ val nid = 415 \/ val nid = 715 \/
           val nid = 716) /\
          val(ss:byte) = ssz (val nid)) /\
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
                           else read X0 s = word 0xffffffff) /\
                          (read X0 s = word 0 <=> ptv (val nid) b)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let () = assert
  (frees
    S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
   []);;

let S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
