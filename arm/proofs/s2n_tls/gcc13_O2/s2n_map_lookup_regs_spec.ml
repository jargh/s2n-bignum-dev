(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_map_lookup(map, key, value, key_found) in the image, with the map     *)
(* given by its pieces. The function is that of s2n_map_lookup_spec.ml,      *)
(* whose header describes it: the lookup of a key in the struct s2n_map by   *)
(* linear probing from the slot of the SHA-256 hash of the key. The theorem  *)
(* is assumed here, as the others of this directory; it is proved in         *)
(* s2n_map_lookup_regs_proof.ml.                                             *)
(*                                                                           *)
(* WHAT CHANGES from the committed statement: only the representation of     *)
(* the map. The ghosts ma, ml and mv (the region of the map and its          *)
(* contents) are replaced by cap, tbl, keys, kp and mvr (the capacity, the   *)
(* table, the keys of the entries and where they are stored, and the         *)
(* contents of each piece), in the same place of the list of variables; the  *)
(* representation s2n_map_gcc13_O2 by s2n_map_regs_gcc13_O2 below, the fact  *)
(* that the region has the contents mv by s2n_map_in_gcc13_O2 (all the       *)
(* pieces have their contents), and the apartness conjuncts of (ma,ml) by    *)
(* those of every piece (all guarded by map not NULL: for a NULL map the     *)
(* pieces mean nothing). The postcondition and the frame are the committed   *)
(* ones.                                                                     *)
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
(* THE PROOF (s2n_map_lookup_regs_proof.ml) adapts s2n_map_lookup_proof.ml.  *)
(* The probing loop is the lemma S2N_MLR_LOOP, by induction on the number    *)
(* of entries left, whose precondition and postcondition carry               *)
(* s2n_map_in_gcc13_O2 where the committed lemma carries the contents of     *)
(* (ma,ml); the facts of the table (s2n_map_table_gcc13_O2) are read from    *)
(* the representation, by the implication of s2n_map_regs_gcc13_O2, at the   *)
(* states where the loads need them. The state fact s2n_map_in_gcc13_O2 is   *)
(* not carried by the simulation: S2N_MIF_UPDATE_TAC of s2n_map_in_frame.ml  *)
(* proves it at such a state from the precondition and the frame of the      *)
(* steps in between, with the apartness of every piece from what the frame   *)
(* writes (the stack window, the value blob, the flag, AWS-LC's region and   *)
(* the thread-local block). The struct, the first piece, is also given to    *)
(* the simulation as nonoverlapping facts, so that it keeps the fields that  *)
(* the function loads.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_lookup_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_map_lookup"; "s2n_map_entry_size"; "s2n_map__immutable"];;

(* ------------------------------------------------------------------------- *)
(* The pieces of the map at map, from the ghosts of its view: the struct     *)
(* (24 bytes), the table of cap entries of 48 bytes at tbl, and for each     *)
(* entry that is not free (keys i not empty) the bytes of its key at kp i    *)
(* and those of its value at the data mdata(keys i) of the entry. They are   *)
(* the regions that the lookup reads, each one a block of the allocator or a *)
(* part of one; the empty region (word 0,0) stands for a free entry. In the  *)
(* state s the pieces have the contents mvr r (s2n_map_in_gcc13_O2): that    *)
(* is the state fact of the precondition, and, as the old fact that the      *)
(* region (ma,ml) has the contents mv, it determines what s2n_map_table_     *)
(* gcc13_O2 says (s2n_map_regs_gcc13_O2 below).                              *)
(* ------------------------------------------------------------------------- *)

let s2n_map_pieces_gcc13_O2 = new_definition
 `s2n_map_pieces_gcc13_O2 (map:int64) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mdata:byte list->int64)
    (mval:byte list->byte list) : (int64#num)list =
    APPEND [map,24; tbl,s2n_map_entry_size * cap]
     (APPEND
       (list_of_seq (\i. if keys i = [] then (word 0:int64,0)
                        else (kp i,LENGTH(keys i))) cap)
       (list_of_seq (\i. if keys i = [] then (word 0:int64,0)
                        else (mdata(keys i),LENGTH(mval(keys i)))) cap))`;;

let s2n_map_in_gcc13_O2 = new_definition
 `s2n_map_in_gcc13_O2 (map:int64) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mdata:byte list->int64)
    (mval:byte list->byte list) (mvr:int64#num->num) (s:armstate) <=>
    ALL (\r. read (memory :> bytes r) s = mvr r)
        (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval)`;;

(* ------------------------------------------------------------------------- *)
(* The map at map (not NULL) with the capacity cap, the table tbl, the keys  *)
(* keys i of its entries (the empty list: free) stored at kp i, and the view *)
(* (mfound, mdata, mval), for the hash H of the slots: the representation of *)
(* s2n_map_gcc13_O2 of s2n_map_lookup_spec.ml with the region (ma,ml) and    *)
(* its contents replaced by the pieces and their contents mvr.               *)
(* ------------------------------------------------------------------------- *)

let s2n_map_regs_gcc13_O2 = new_definition
 `s2n_map_regs_gcc13_O2 (H:num->byte list->byte list) (map:int64)
    (cap:num) (tbl:int64) (keys:num->byte list) (kp:num->int64)
    (mfound:byte list->bool) (mdata:byte list->int64)
    (mval:byte list->byte list) (mvr:int64#num->num) <=>
    ~(map = word 0) /\ val map + 24 <= 2 EXP 64 /\
    val tbl + s2n_map_entry_size * cap <= 2 EXP 64 /\
    0 < cap /\ cap < 2 EXP 32 /\
    (!i. i < cap ==> LENGTH(keys i) < 2 EXP 32) /\
    s2n_map_probing_gcc13_O2 (s2n_map_slot_gcc13_O2 H cap) cap keys /\
    (!k. mfound k <=> ?i. i < cap /\ ~(keys i = []) /\ keys i = k) /\
    (!s. s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s
         ==> s2n_map_table_gcc13_O2 map cap tbl keys kp mdata mval s)`;;

let S2N_MAP_LOOKUP_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!map key value found kd ks kb imm (cap:num) (tbl:int64) (keys:num->byte list)
 (kp:num->int64) (mvr:int64#num->num) mfound mdata mval mds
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
      ==> s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr) /\
     ~(value = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 352)),sk + 352))
     [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
     tlsb,libs2n_tls_size; ea,el; ka,kl; key,12; kd,val ks; value,24; found,1]
     /\ (~(map = word 0) ==> ALL (nonoverlapping (word_sub stackpointer
     (word(sk + 352)),sk + 352)) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp
     mdata mval)) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word(pc
     + libs2n_data),libs2n_data_size; ea,el; ka,kl; key,12; kd,val ks;
     value,24; found,1] /\ (~(map = word 0) ==> ALL (nonoverlapping
     (tlsb,libs2n_tls_size)) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata
     mval)) /\
     (~(map = word 0) ==> ALL (\r. ALL (nonoverlapping r) [ka,kl; value,24;
     found,1]) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval)) /\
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
               (~(map = word 0) ==> s2n_map_in_gcc13_O2 map cap tbl keys kp
               mdata mval mvr s) /\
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

let S2N_MAP_LOOKUP_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_MAP_LOOKUP_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
