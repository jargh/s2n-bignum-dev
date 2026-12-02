(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_find_cert_matches(map, dns_name, matches, match_exists) in the image: *)
(* the certificates of a configuration for a domain name. It looks up the    *)
(* name (the bytes kb of the struct s2n_blob at dns_name: kd its data and ks *)
(* its 32-bit size) in the struct s2n_map at map with s2n_map_lookup, which  *)
(* gives the value stored for it in a blob in the frame and a flag (a byte   *)
(* in the frame, cleared first). If the lookup fails, the result is -1. If   *)
(* the name is not in the map, the result is 0 and nothing else is written.  *)
(* Otherwise the first 32 bytes of the value (in the configuration's map of  *)
(* domain names, a struct certs_by_type: 4 pointers to certificate chains,   *)
(* one per type of key) are copied to the 32 bytes at matches, 1 is stored   *)
(* in the byte at match_exists, and the result is 0. It uses 64 bytes of     *)
(* stack for its frame.                                                      *)
(*                                                                           *)
(* The map is given by its representation s2n_map_gcc13_O2 of                *)
(* s2n_map_lookup_spec.ml (in the region (ma,ml) with the contents mv, the   *)
(* view mfound, mdata, mval). s2n_map_lookup hashes the key (SHA-256,        *)
(* through s2n_hash and AWS-LC, which creates and frees a digest context)    *)
(* and probes the table of the map; it is proved in s2n_map_lookup_proof.ml, *)
(* and its behaviour is the hypothesis s2n_fcm_lookup_contract_gcc13_O2 of   *)
(* s2n_find_cert_matches_callees_spec.ml, with 4096 bytes of stack           *)
(* (S2N_FCM_LOOKUP_CONTRACT_GCC13_O2 derives it from the theorem for an      *)
(* AWS-LC stack bound of 3744), whose parameters fix the GOT slots of the    *)
(* library functions and the slots of s2n_evp_hash that the lookup uses, and *)
(* AWS-LC's region (ka,kl), whose contexts other than NULL keep their        *)
(* relations. The lookup may fail (an AWS-LC function fails), with the       *)
(* result -1. The statement assumes that the values of the map have 32       *)
(* bytes, apart from matches.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_callees_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_find_cert_matches"; "s2n_map_lookup"];;

(* ------------------------------------------------------------------------- *)
(* The statement, for a lookup that uses at most 4096 bytes of stack.        *)
(* ------------------------------------------------------------------------- *)

let S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!map dnsname matches mexists kd ks kb ma ml mv mfound mdata mval m pc
   returnaddress stackpointer tga mcf nwf dif mdf duf szf fnf xff fcf mds
   (H:num->byte list->byte list) ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     s2n_fcm_lookup_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf
       fnf xff fcf mds H ka kl mdr ko tlsb ea el ev /\
     s2n_map_gcc13_O2 H map ma ml mv mfound mdata mval /\
     (!k. mfound k
          ==> LENGTH(mval k) = 32 /\
              nonoverlapping (mdata k,32) (matches,32)) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word 4160),4160))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; ma,ml; dnsname,12;
          kd,val ks] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; ma,ml; dnsname,12; kd,val ks] /\
     nonoverlapping (ma,ml) (ka,kl) /\
     nonoverlapping (dnsname,12) (ka,kl) /\
     nonoverlapping (kd,val ks) (ka,kl) /\
     ALLPAIRS nonoverlapping [matches,32; mexists,1]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word 4160),4160; tlsb,libs2n_tls_size; ea,el;
       ka,kl; ma,ml] /\
     nonoverlapping (matches,32) (mexists,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_find_cert_matches) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [map; dnsname; matches; mexists] s /\
               read (memory :> bytes64 dnsname) s = kd /\
               read (memory :> bytes32(word_add dnsname (word 8))) s = ks /\
               read (memory :> bytelist(kd,val ks)) s = kb /\
               read (memory :> bytes(ma,ml)) s = mv /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 /\
                (mfound kb
                 ==> read (memory :> bytelist(matches,32)) s = mval kb /\
                     read (memory :> bytes8 mexists) s = word 1) \/
                read X0 s = word 0xffffffff) /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m (word 0) m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4160),4160);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl)] ,,
           (if mfound kb
            then MAYCHANGE [memory :> bytes(matches,32);
                            memory :> bytes(mexists,1)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word 4160),4160)]))`;;

let S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
