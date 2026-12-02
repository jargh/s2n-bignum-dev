(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_map_lookup(map, key, value, key_found) in the image: the lookup of a  *)
(* key in a struct s2n_map (see s2n_map_slot_spec.ml for its fields), whose  *)
(* table has cap entries of 48 bytes (struct s2n_map_entry: the struct       *)
(* s2n_blob of the key at s2n_map_entry__key and that of the value at        *)
(* s2n_map_entry__value), for the key in the struct s2n_blob at key (the     *)
(* data kd, the 32-bit size ks and the ks bytes kb at kd):                   *)
(*                                                                           *)
(*  - if map is NULL the error S2N_ERR_NULL is reported, and if the flag     *)
(*    immutable of the map is 0 the error S2N_ERR_MAP_MUTABLE; the result    *)
(*    is then -1;                                                            *)
(*                                                                           *)
(*  - otherwise s2n_map_slot gives the slot of the key (the result is -1 if  *)
(*    it fails), and the entries are probed from there in turn (linear       *)
(*    probing, back to entry 0 after the last): an entry whose key has the   *)
(*    size 0 is free and ends the search; for an entry whose key has the     *)
(*    size ks, memcmp compares the bytes, and if they are equal the blob at  *)
(*    value becomes the value of the entry (s2n_blob_init with its data and  *)
(*    size; the result is -1 if that fails), the byte at key_found becomes   *)
(*    1 and the result is 0; the search also ends when it comes back to the  *)
(*    slot it started at; if it ends without a match the byte at key_found   *)
(*    becomes 0 and the result is 0.                                         *)
(*                                                                           *)
(* The representation of the map, s2n_map_gcc13_O2 H map ma ml mv mfound     *)
(* mdata mval below, says that the struct of the map lies in the region      *)
(* (ma,ml) and that in every state in which the region has the contents mv,  *)
(* the struct has the capacity cap (from 1 to 2^32 - 1) and the table tbl    *)
(* (s2n_map_table_gcc13_O2), each entry i below cap has the key keys i (free *)
(* if it is empty), stored at kp i, and a non-free entry has the value       *)
(* mval(keys i) stored at mdata(keys i); the keys of the non-free entries    *)
(* are distinct and each is stored at or after its slot, with no free entry  *)
(* between (s2n_map_probing_gcc13_O2, the invariant of linear probing); and  *)
(* the abstract view of the map is the set mfound of the keys of the         *)
(* non-free entries, with the values mval and their data mdata. So a key is  *)
(* found exactly when mfound holds for it (the empty key never is).          *)
(*                                                                           *)
(* With the AWS-LC contracts of crypto_contracts.ml for the digest functions *)
(* (for s2n_map_slot) and the contract of memcmp of                          *)
(* s2n_cipher_suite_from_iana_spec.ml, the result is the error of the first  *)
(* two cases, or 0 with key_found and value as the view says, or -1 (the     *)
(* AWS-LC functions may fail); the other contexts of AWS-LC keep their       *)
(* relations. The statement assumes that the blob at value is not NULL       *)
(* (s2n_blob_init would report S2N_ERR_NULL; the callers have it in their    *)
(* frames). The function uses 112 bytes of stack for its frame, and          *)
(* s2n_map_slot 240 + sk below it.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cipher_suite_from_iana_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_slot_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_map_lookup"; "s2n_map__capacity"; "s2n_map__immutable";
   "s2n_map__table"; "s2n_map_entry_size"; "s2n_map_entry__key__data";
   "s2n_map_entry__key__size"; "s2n_map_entry__value__data";
   "s2n_map_entry__value__size"; "got_memcmp"; "S2N_ERR_NULL";
   "S2N_ERR_MAP_MUTABLE"];;

(* ------------------------------------------------------------------------- *)
(* The struct of the map at map in the state s: the capacity cap and the     *)
(* table tbl, and for each entry i below cap the size of its key keys i      *)
(* and, for a non-free entry (keys i not empty), the data kp i of the key,   *)
(* the key's bytes, and the data mdata(keys i), the size and the bytes       *)
(* mval(keys i) of its value.                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_map_table_gcc13_O2 = new_definition
 `s2n_map_table_gcc13_O2 (map:int64) (cap:num) (tbl:int64)
     (keys:num->byte list) (kp:num->int64) (mdata:byte list->int64)
     (mval:byte list->byte list) (s:armstate) <=>
    read (memory :> bytes32(word_add map (word s2n_map__capacity))) s =
    word cap /\
    read (memory :> bytes64(word_add map (word s2n_map__table))) s = tbl /\
    !i. i < cap
        ==> read (memory :> bytes32(word_add tbl
                   (word(s2n_map_entry_size * i +
                         s2n_map_entry__key__size)))) s =
            word(LENGTH(keys i)) /\
            (~(keys i = [])
             ==> read (memory :> bytes64(word_add tbl
                        (word(s2n_map_entry_size * i +
                              s2n_map_entry__key__data)))) s = kp i /\
                 read (memory :> bytelist(kp i,LENGTH(keys i))) s = keys i /\
                 read (memory :> bytes64(word_add tbl
                        (word(s2n_map_entry_size * i +
                              s2n_map_entry__value__data)))) s =
                 mdata(keys i) /\
                 read (memory :> bytes32(word_add tbl
                        (word(s2n_map_entry_size * i +
                              s2n_map_entry__value__size)))) s =
                 word(LENGTH(mval(keys i))) /\
                 read (memory :> bytelist(mdata(keys i),LENGTH(mval(keys i))))
                      s = mval(keys i))`;;

(* ------------------------------------------------------------------------- *)
(* The invariant of linear probing for the slot function h: the entries from *)
(* the slot h(keys i) of a non-free entry i up to i (in the cyclic order)    *)
(* are not free, and the keys of the non-free entries are distinct.          *)
(* ------------------------------------------------------------------------- *)

let s2n_map_probing_gcc13_O2 = new_definition
 `s2n_map_probing_gcc13_O2 (h:byte list->num) (cap:num)
                           (keys:num->byte list) <=>
    (!i j. i < cap /\ ~(keys i = []) /\ j < (i + cap - h(keys i)) MOD cap
           ==> ~(keys((h(keys i) + j) MOD cap) = [])) /\
    (!i j. i < cap /\ j < cap /\ ~(keys i = []) /\ keys i = keys j
           ==> i = j)`;;

(* ------------------------------------------------------------------------- *)
(* The map at map in the region (ma,ml) with the contents mv, with the view  *)
(* (mfound, mdata, mval), for the hash H of the slots.                       *)
(* ------------------------------------------------------------------------- *)

let s2n_map_gcc13_O2 = new_definition
 `s2n_map_gcc13_O2 (H:num->byte list->byte list) (map:int64) (ma:int64)
     (ml:num) (mv:num) (mfound:byte list->bool) (mdata:byte list->int64)
     (mval:byte list->byte list) <=>
    contained (map,24) (ma,ml) /\
    ?cap tbl keys kp.
      0 < cap /\ cap < 2 EXP 32 /\
      (!i. i < cap ==> LENGTH(keys i) < 2 EXP 32) /\
      s2n_map_probing_gcc13_O2 (s2n_map_slot_gcc13_O2 H cap) cap keys /\
      (!k. mfound k <=> ?i. i < cap /\ ~(keys i = []) /\ keys i = k) /\
      (!s. read (memory :> bytes(ma,ml)) s = mv
           ==> s2n_map_table_gcc13_O2 map cap tbl keys kp mdata mval s)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_LOOKUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!map key value found kd ks kb imm ma ml mv mfound mdata mval mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga mcf
   nwf dif mdf duf szf fnf xff fcf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     HL 4 = 32 /\
     (~(map = word 0)
      ==> s2n_map_gcc13_O2 H map ma ml mv mfound mdata mval) /\
     ~(value = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 352)),sk + 352))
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
               (~(map = word 0)
                ==> read (memory :> bytes32
                           (word_add map (word s2n_map__immutable))) s =
                    imm) /\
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
               (if map = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if imm = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_MAP_MUTABLE
                else
                  read X0 s = word 0 /\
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
                      memory :> bytes(word_sub stackpointer (word(sk + 352)),
                                      sk + 352);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_MAP_LOOKUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_MAP_LOOKUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
