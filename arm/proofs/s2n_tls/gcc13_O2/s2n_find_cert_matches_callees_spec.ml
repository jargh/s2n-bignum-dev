(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The corrected contract of s2n_map_lookup for the callers that state it as *)
(* a hypothesis of a fixed form (s2n_find_cert_matches_spec.ml and, through  *)
(* it, s2n_conn_find_name_matching_certs_spec.ml). It replaces               *)
(* s2n_fcm_map_lookup_contract_gcc13_O2, formerly of                         *)
(* s2n_find_cert_matches_spec.ml, which no implementation could meet: it     *)
(* fixed neither the GOT slots of memcmp and of the AWS-LC digest functions  *)
(* nor the relocated slots of s2n_evp_hash and the table data_s2n_evp_mds,   *)
(* which the lookup reads or jumps through (s2n_map_slot hashes the key with *)
(* s2n_hash_new, _init, _update, _digest and _free), and its view of the map *)
(* (the keys found, and their values) was not tied to the contents of the    *)
(* map's memory.                                                             *)
(*                                                                           *)
(* The contract below is the theorem of s2n_map_lookup_spec.ml with its      *)
(* hypotheses about the library (the contracts of __tls_get_addr, memcmp and *)
(* the eight digest functions of AWS-LC, and HL 4 = 32) taken out, and with  *)
(* its outcomes merged into success (with the key found or not, as the view  *)
(* of the representation s2n_map_gcc13_O2 says) and -1, which a NULL map, a  *)
(* mutable map and the failures of the library give; the stack that the      *)
(* lookup uses is the parameter n. s2n_find_cert_matches_callees_proof.ml    *)
(* derives it from the theorem (S2N_FCM_LOOKUP_CONTRACT_GCC13_O2), for n =   *)
(* sk + 352 with sk the stack bound of the AWS-LC functions.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_lookup_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_map_lookup"; "got_memcmp"; "got_EVP_MD_CTX_new";
   "got_EVP_DigestInit_ex"; "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate";
   "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF";
   "got_EVP_MD_CTX_free"; "data_s2n_evp_hash"; "data_s2n_evp_mds"];;

(* ------------------------------------------------------------------------- *)
(* s2n_map_lookup(map, key, value, found) at pc + s2n_map_lookup, for the    *)
(* library functions at the GOT values tga (__tls_get_addr), mcf (memcmp),   *)
(* nwf, dif, mdf, duf, szf, fnf, xff and fcf (EVP_MD_CTX_new,                *)
(* EVP_DigestInit_ex, EVP_MD_CTX_md, EVP_DigestUpdate, EVP_MD_CTX_size,      *)
(* EVP_DigestFinal_ex, EVP_DigestFinalXOF and EVP_MD_CTX_free), the objects  *)
(* mds of the digest algorithms, the hash H of the slots, AWS-LC's region    *)
(* (ka,kl) with its decoders mdr and ko, and n bytes of stack: for the map   *)
(* at map (the representation s2n_map_gcc13_O2 of s2n_map_lookup_spec.ml,    *)
(* in the region (ma,ml) with the contents mv and the view mfound, mdata and *)
(* mval) and the key in the struct s2n_blob at key (kd, ks, the bytes kb),   *)
(* the result is 0 with the byte at found 1 and the blob at value the value  *)
(* of the key (its data mdata kb and the size of its bytes mval kb, which    *)
(* are there) if mfound kb, and with the byte at found 0 otherwise; or -1.   *)
(* The other contexts of AWS-LC keep their relations.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_fcm_lookup_contract_gcc13_O2 = new_definition
 `s2n_fcm_lookup_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (mcf:int64) (nwf:int64) (dif:int64)
    (mdf:int64) (duf:int64) (szf:int64) (fnf:int64) (xff:int64) (fcf:int64)
    (mds:num->int64) (H:num->byte list->byte list) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) <=>
  !map key value found kd ks kb ma ml mv mfound mdata mval m
   returnaddress stackpointer.
     aligned 16 stackpointer /\
     s2n_map_gcc13_O2 H map ma ml mv mfound mdata mval /\
     ~(value = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; ma,ml; key,12; kd,val ks;
          value,24; found,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; ma,ml; key,12; kd,val ks; value,24; found,1] /\
     ALL (nonoverlapping (ma,ml)) [ka,kl; value,24; found,1] /\
     ALL (nonoverlapping (value,24))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; found,1] /\
     ALL (nonoverlapping (found,1))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (key,12) (ka,kl) /\ nonoverlapping (kd,val ks) (ka,kl)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_map_lookup) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [map; key; value; found] s /\
               read (memory :> bytes(ma,ml)) s = mv /\
               read (memory :> bytes64 key) s = kd /\
               read (memory :> bytes32(word_add key (word 8))) s = ks /\
               read (memory :> bytelist(kd,val ks)) s = kb /\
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
                (if mfound kb then
                   read (memory :> bytes8 found) s = word 1 /\
                   read (memory :> bytes64 value) s = mdata kb /\
                   read (memory :> bytes32(word_add value (word 8))) s =
                   word(LENGTH(mval kb)) /\
                   read (memory :> bytelist(mdata kb,LENGTH(mval kb))) s =
                   mval kb
                 else read (memory :> bytes8 found) s = word 0) \/
                read X0 s = word 0xffffffff) /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m (word 0) m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(value,24); memory :> bytes(found,1);
                      memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;
