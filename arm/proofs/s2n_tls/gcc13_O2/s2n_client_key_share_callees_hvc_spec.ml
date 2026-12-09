(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract of s2n_ecc_evp_parse_params_point for the key share callback *)
(* with the verdict of the library: s2n_ks_parse_point_contract_gcc13_O2 of  *)
(* s2n_client_key_share_callees_spec.ml (read it) with two additions.        *)
(*  (1) The curve of the parameters (when not NULL) is one that the image    *)
(*      has: the NID is that of X25519 or of a NIST curve and the share size *)
(*      byte is the size of the points of the group, ssz (val nid).          *)
(*  (2) When the point has the size of the curve and the pointers are not    *)
(*      NULL, the result is 0 exactly when the point is valid in the group   *)
(*      (ptv (val nid) b), for the contracts of AWS-LC of                    *)
(*      s2n_lib_vc_hvc_spec.ml (no failure of the library but the verdict).  *)
(* The theorem of the decoder with the contracts of AWS-LC replaced by the   *)
(* seven of s2n_lib_vc_hvc_spec.ml is in                                     *)
(* s2n_ecc_evp_parse_params_point_hvc_spec.ml and proof; the lemma that      *)
(* gives this contract from it is in s2n_client_key_share_callees_hvc_proof. *)
(* The stack n of the contract is that of the theorem of the decoder, sk +   *)
(* 48, for the stack sk of the library.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_parse_params_point_hvc_spec.ml";;

let s2n_ks_parse_point_vc_contract_gcc13_O2 = new_definition
 `s2n_ks_parse_point_vc_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (pnf:int64) (stf:int64) (s1f:int64)
    (cnf:int64) (pif:int64) (scf:int64) (pgf:int64) (cff:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (kv:num->int64->kex_obj option) (ko:num->K)
    (pt:num->byte list->byte list) (ptv:num->byte list->bool)
    (ssz:num->num) <=>
  !point params pdata psize b curve nid ss m returnaddress stackpointer.
     aligned 16 stackpointer /\
     (~(curve = word 0)
      ==> (val(nid:int32) = 948 \/ val nid = 415 \/ val nid = 715 \/
           val nid = 716) /\
          val(ss:byte) = ssz (val nid)) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add params (word 8),8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word n),n;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (point,12))
         [word_sub stackpointer (word n),n; ka,kl;
          word_add params (word 8),8] /\
     ALL (nonoverlapping (params,8))
         [word_sub stackpointer (word n),n; ka,kl] /\
     (~(curve = word 0)
      ==> ALL (nonoverlapping (curve,32))
           [word_sub stackpointer (word n),n; ka,kl;
            word_add params (word 8),8]) /\
     (~(pdata = word 0)
      ==> ALL (nonoverlapping (pdata,val psize))
           [word_sub stackpointer (word n),n; ka,kl;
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
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;
