(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_map_slot(map, key, slot) in the image (the function                   *)
(* s2n_map_slot.constprop.0, layout name s2n_map_slot): the slot of the      *)
(* table of a struct s2n_map at which the search for a key starts. For the   *)
(* map at map (24 bytes: the 32-bit capacity cap at s2n_map__capacity, the   *)
(* 32-bit number of entries at s2n_map__size, the 32-bit flag immutable at   *)
(* s2n_map__immutable and the pointer to the table at s2n_map__table) and    *)
(* the key, the struct s2n_blob at key (the data kd, the 32-bit size ks and  *)
(* the ks bytes kb at kd):                                                   *)
(*                                                                           *)
(*  - if map is NULL the error S2N_ERR_NULL is reported, and if cap is 0 the *)
(*    error S2N_ERR_SAFETY; the result is then -1;                           *)
(*  - otherwise the function zeroes a struct s2n_hash_state and a buffer of  *)
(*    32 bytes in its frame and calls s2n_hash_new on the state,             *)
(*    s2n_hash_init with S2N_HASH_SHA256 (4), s2n_hash_update with the key   *)
(*    and s2n_hash_digest into the buffer with the size 32, stopping at the  *)
(*    first that fails; if all succeed it stores at slot the first 4 bytes   *)
(*    of the digest, as a little-endian 32-bit number, modulo cap, and the   *)
(*    result is 0, otherwise -1; in both cases it then frees the state with  *)
(*    s2n_hash_free (whose result it ignores).                               *)
(*                                                                           *)
(* With the AWS-LC contracts of crypto_contracts.ml for the digest functions *)
(* (H the hash and HL the lengths of the digests; the statement assumes that *)
(* HL 4, the length of the digests of SHA-256, is 32) the slot is            *)
(* s2n_map_slot_gcc13_O2 H cap kb below. The AWS-LC functions may fail, so   *)
(* the result may always be -1; the digest context that s2n_hash_new        *)
(* creates is freed again, and every other context of AWS-LC keeps its      *)
(* relations (evp_md_ctx_frame at NULL). The preconditions are those of the  *)
(* callees (s2n_hash_new_spec.ml and the specs of the other s2n_hash         *)
(* functions): their GOT slots, the relocated slots of the functions of the  *)
(* implementation s2n_evp_hash and the table data_s2n_evp_mds. The function  *)
(* uses 144 bytes of stack for its frame and the callees sk + 96 below it.   *)
(*                                                                           *)
(* The offsets of the fields of struct s2n_map and struct s2n_map_entry,     *)
(* which offsets.ml lacks, are installed below, from a probe of this build   *)
(* (gen_offsets.py with the two structures added); the size of struct        *)
(* s2n_map, 24, cannot have the name s2n_map_size, which is the function of  *)
(* that name.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_free_spec.ml";;

install_layout [
  "s2n_map__capacity",0;
  "s2n_map__capacity_size",4;
  "s2n_map__size",4;
  "s2n_map__size_size",4;
  "s2n_map__immutable",8;
  "s2n_map__immutable_size",4;
  "s2n_map__table",16;
  "s2n_map__table_size",8;
  "s2n_map_entry_size",48;
  "s2n_map_entry__key",0;
  "s2n_map_entry__key_size",24;
  "s2n_map_entry__key__data",0;
  "s2n_map_entry__key__data_size",8;
  "s2n_map_entry__key__size",8;
  "s2n_map_entry__key__size_size",4;
  "s2n_map_entry__value",24;
  "s2n_map_entry__value_size",24;
  "s2n_map_entry__value__data",24;
  "s2n_map_entry__value__data_size",8;
  "s2n_map_entry__value__size",32;
  "s2n_map_entry__value__size_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_map_slot"; "s2n_hash_new"; "s2n_hash_init"; "s2n_hash_update";
   "s2n_hash_digest"; "s2n_hash_free"; "s2n_evp_hash_init";
   "s2n_evp_hash_update"; "s2n_evp_hash_digest"; "s2n_evp_hash_free";
   "data_s2n_evp_hash"; "data_s2n_evp_mds"; "s2n_hash__init";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_hash__free";
   "got_EVP_MD_CTX_new"; "got_EVP_DigestInit_ex"; "got_EVP_MD_CTX_md";
   "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "got_EVP_MD_CTX_free"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The slot of the key k in a table of cap entries: the first 4 bytes of its *)
(* SHA-256 digest H 4 k, as a little-endian number, modulo cap.              *)
(* ------------------------------------------------------------------------- *)

let s2n_map_slot_gcc13_O2 = new_definition
 `s2n_map_slot_gcc13_O2 (H:num->byte list->byte list) (cap:num)
                        (k:byte list) =
    (num_of_bytelist(H 4 k) MOD 2 EXP 32) MOD cap`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!map key slot cap kd ks kb mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer tga nwf dif mdf duf szf fnf xff fcf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     HL 4 = 32 /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 240)),sk + 240))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; key,12; kd,val ks;
          slot,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; key,12; kd,val ks; slot,4] /\
     ALL (nonoverlapping (slot,4))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (key,12) (ka,kl) /\ nonoverlapping (kd,val ks) (ka,kl) /\
     (~(map = word 0)
      ==> ALL (nonoverlapping (map,4))
           [word_sub stackpointer (word(sk + 240)),sk + 240;
            tlsb,libs2n_tls_size; ka,kl; slot,4])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_map_slot) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [map; key; slot] s /\
               (~(map = word 0) ==> read (memory :> bytes32 map) s = cap) /\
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
                else if cap = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 slot) s =
                  word(s2n_map_slot_gcc13_O2 H (val cap) kb) \/
                  read X0 s = word 0xffffffff) /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m (word 0) m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(slot,4);
                      memory :> bytes(word_sub stackpointer (word(sk + 240)),
                                      sk + 240);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_MAP_SLOT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_MAP_SLOT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
