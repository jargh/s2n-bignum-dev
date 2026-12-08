(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_find_cert_matches(map, dns_name, matches, match_exists) in the image  *)
(* with the map given by its pieces, and the contract of the call of         *)
(* s2n_map_lookup that it takes. The function is that of                     *)
(* s2n_find_cert_matches_spec.ml, whose header describes it; the contract    *)
(* is that of s2n_find_cert_matches_callees_spec.ml. The theorem is assumed  *)
(* here, as the others of this directory; it is proved in                    *)
(* s2n_find_cert_matches_regs_proof.ml.                                      *)
(*                                                                           *)
(* WHAT CHANGES from the committed statements: the representation of the     *)
(* map, as in s2n_map_lookup_regs_spec.ml (which this file needs: the        *)
(* ghosts ma, ml and mv by cap, tbl, keys, kp and mvr in the same place of   *)
(* the lists of variables; s2n_map_gcc13_O2 by s2n_map_regs_gcc13_O2; the    *)
(* fact on the contents of (ma,ml) by s2n_map_in_gcc13_O2; the apartness     *)
(* conjuncts of (ma,ml) by those of every piece). The contract is renamed    *)
(* s2n_fcm_lookup_regs_contract_gcc13_O2; the statement of                   *)
(* s2n_find_cert_matches is relative to it.                                  *)
(*                                                                           *)
(* WHY. In the real heap the map of the configuration is not one region:     *)
(* its struct, its table and the key and the value of each entry are         *)
(* separate blocks of the allocator, scattered over the heap (in the dumps   *)
(* of the regression the hull of a map with one entry covers 145 KB, with    *)
(* the configuration block and other live blocks inside it). The committed   *)
(* statements take one region (ma,ml) that holds the whole map: no state of  *)
(* an application satisfies them, since the hull is in no live block and     *)
(* cannot be apart from the regions of the allocator. The pieces are all     *)
(* that the function reads of the map.                                       *)
(*                                                                           *)
(* THE PROOF (s2n_find_cert_matches_regs_proof.ml) is that of                *)
(* s2n_find_cert_matches_proof.ml with the pieces: the function calls        *)
(* s2n_map_lookup through the contract (its precondition and postcondition   *)
(* are the pieces form of the statement above) and copies the value, as      *)
(* four words, to matches and the flag to match_exists. The state fact       *)
(* s2n_map_in_gcc13_O2 is not carried by the simulation: it is kept from     *)
(* the precondition to the call by the frame of the 11 steps before it       *)
(* (S2N_MIF_UPDATE_TAC of s2n_map_in_frame.ml), and the apartness of the     *)
(* pieces from the stack window of the callee is shown by S2N_MIF_SIM_TAC,   *)
(* the call tactic of that file. That the real s2n_map_lookup meets the      *)
(* contract is the lemma S2N_FCM_LOOKUP_REGS_CONTRACT_GCC13_O2 of            *)
(* s2n_contracts_discharged_fcm_regs.ml, from the theorem of                 *)
(* s2n_map_lookup_regs_spec.ml.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_lookup_regs_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_spec.ml";;

let s2n_fcm_lookup_regs_contract_gcc13_O2 = new_definition
 `s2n_fcm_lookup_regs_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (mcf:int64) (nwf:int64) (dif:int64)
    (mdf:int64) (duf:int64) (szf:int64) (fnf:int64) (xff:int64) (fcf:int64)
    (mds:num->int64) (H:num->byte list->byte list) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) <=>
  !map key value found kd ks kb (cap:num) (tbl:int64) (keys:num->byte list)
  (kp:num->int64) (mvr:int64#num->num) mfound mdata mval m
   returnaddress stackpointer.
     aligned 16 stackpointer /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     ~(value = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n)) [word
     pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
     tlsb,libs2n_tls_size; ea,el; ka,kl; key,12; kd,val ks; value,24; found,1]
     /\ ALL (nonoverlapping (word_sub stackpointer (word n),n))
     (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word(pc
     + libs2n_data),libs2n_data_size; ea,el; ka,kl; key,12; kd,val ks;
     value,24; found,1] /\ ALL (nonoverlapping (tlsb,libs2n_tls_size))
     (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (\r. ALL (nonoverlapping r) [ka,kl; value,24; found,1])
     (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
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
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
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

let S2N_FIND_CERT_MATCHES_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!map dnsname matches mexists kd ks kb (cap:num) (tbl:int64) (keys:num->byte
 list) (kp:num->int64) (mvr:int64#num->num) mfound mdata mval m pc
   returnaddress stackpointer tga mcf nwf dif mdf duf szf fnf xff fcf mds
   (H:num->byte list->byte list) ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     s2n_fcm_lookup_regs_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf
       fnf xff fcf mds H ka kl mdr ko tlsb ea el ev /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     (!k. mfound k
          ==> LENGTH(mval k) = 32 /\
              nonoverlapping (mdata k,32) (matches,32)) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word 4160),4160)) [word
     pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
     tlsb,libs2n_tls_size; ea,el; ka,kl; dnsname,12; kd,val ks] /\ ALL
     (nonoverlapping (word_sub stackpointer (word 4160),4160))
     (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word(pc
     + libs2n_data),libs2n_data_size; ea,el; ka,kl; dnsname,12; kd,val ks] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) (s2n_map_pieces_gcc13_O2 map
     cap tbl keys kp mdata mval) /\
     ALL (\r. nonoverlapping r (ka,kl)) (s2n_map_pieces_gcc13_O2 map cap tbl
     keys kp mdata mval) /\
     nonoverlapping (dnsname,12) (ka,kl) /\
     nonoverlapping (kd,val ks) (ka,kl) /\
     ALLPAIRS nonoverlapping [matches,32; mexists,1] [word pc,libs2n_size;
     word(pc + libs2n_data),libs2n_data_size; word_sub stackpointer (word
     4160),4160; tlsb,libs2n_tls_size; ea,el; ka,kl] /\ ALL (\r. ALL (\a.
     nonoverlapping a r) [matches,32; mexists,1]) (s2n_map_pieces_gcc13_O2 map
     cap tbl keys kp mdata mval) /\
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
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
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

let S2N_FIND_CERT_MATCHES_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_FIND_CERT_MATCHES_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
