(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kem_group_free(params) in the image: for a NULL params the result is  *)
(* 0 and nothing changes. Otherwise, for the struct s2n_kem_group_params at  *)
(* params (the group pointer at 0, the struct s2n_kem_params at              *)
(* s2n_kem_group_params__kem_params and the struct s2n_ecc_evp_params at     *)
(* s2n_kem_group_params__ecc_params), the three blobs of the KEM parameters  *)
(* (the public key b1, the private key b2 and the shared secret b3) are      *)
(* released with s2n_free_or_wipe in the order b2, b1, b3 (as s2n_kem_free   *)
(* does, inlined), and then the key pkey of the curve's parameters with      *)
(* s2n_ecc_evp_params_free (see their specs); the result is 0, or -1 if a    *)
(* release of a blob fails (without the later ones). For the blobs that the  *)
(* statement covers, each blob that owns memory is zeroed, its block freed   *)
(* and its 24 bytes become 0, and an empty blob is kept; the key is freed if *)
(* it is not NULL and its field becomes NULL; the result is 0.               *)
(*                                                                           *)
(* The statement covers the blobs as s2n_kem_free_spec.ml does               *)
(* (s2n_blob_freeable, s2n_blobs_distinct) and a key that EVP_PKEY_free can  *)
(* free (NULL or a key of AWS-LC's region (ka,kl), with the contract of      *)
(* crypto_kex_contracts.ml). The allocator ends with the live blocks of h    *)
(* other than those of the blobs, and the live blocks in the list bl, which  *)
(* are not those of the blobs, keep their contents cont; the other objects   *)
(* of AWS-LC keep their values (evp_kex_frame at pkey). The function uses 32 *)
(* bytes of stack for its frame and, below it, the stack of s2n_free_or_wipe *)
(* (sk + 80 bytes) or of s2n_ecc_evp_params_free (sk + 32 bytes). The names  *)
(* s2n_kgp_pub, s2n_kgp_priv, s2n_kgp_ss and s2n_kgp_pkey are the offsets of *)
(* the three blobs and of the key in the struct, installed here from the     *)
(* offsets of the structs in the connection.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_or_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_params_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_free_spec.ml";;

let s2n_kgp_field f =
  layout("s2n_connection__kex_params__server_kem_group_params" ^ f) -
  layout "s2n_connection__kex_params__server_kem_group_params";;

install_layout
 ["s2n_kem_group_params_size",
  layout "s2n_connection__kex_params__server_kem_group_params_size";
  "s2n_kem_group_params__kem_params",s2n_kgp_field "__kem_params";
  "s2n_kem_group_params__ecc_params",s2n_kgp_field "__ecc_params";
  "s2n_kgp_pub",s2n_kgp_field "__kem_params__public_key";
  "s2n_kgp_priv",s2n_kgp_field "__kem_params__private_key";
  "s2n_kgp_ss",s2n_kgp_field "__kem_params__shared_secret";
  "s2n_kgp_pkey",s2n_kgp_field "__ecc_params__evp_pkey"];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_kem_group_free"; "s2n_free_or_wipe"; "s2n_ecc_evp_params_free";
   "got_free"; "got_memset"; "got_EVP_PKEY_free"; "data_s2n_mem_free_cb";
   "data_initialized"; "libs2n_data"; "libs2n_data_size"];;

let () = assert
 (layout "s2n_kem_group_params_size" = 104 &&
  layout "s2n_kem_group_params__kem_params" = 8 &&
  layout "s2n_kem_group_params__ecc_params" = 88 &&
  layout "s2n_kgp_pub" = layout "s2n_kem_group_params__kem_params" +
                         layout "s2n_kem_params__public_key" &&
  layout "s2n_kgp_priv" = layout "s2n_kem_group_params__kem_params" +
                          layout "s2n_kem_params__private_key" &&
  layout "s2n_kgp_ss" = layout "s2n_kem_group_params__kem_params" +
                        layout "s2n_kem_params__shared_secret" &&
  layout "s2n_kgp_pkey" = layout "s2n_kem_group_params__ecc_params" +
                          layout "s2n_ecc_evp_params__evp_pkey" &&
  map layout ["s2n_kgp_pub"; "s2n_kgp_priv"; "s2n_kgp_ss"; "s2n_kgp_pkey"] =
  [16; 40; 64; 96]);;

let S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params b1 b2 b3 pkey bl m h cont pc returnaddress stackpointer regions
   align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf pff ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (!x. MEM x bl ==> MEM x (live h)) /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,s2n_kem_group_params_size)) regions /\
          ALL (nonoverlapping (params,s2n_kem_group_params_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 112)),sk + 112] /\
          ALL (s2n_blob_freeable (live h)) [b1; b2; b3] /\
          s2n_blobs_distinct [b1; b2; b3] /\
          ALL (\x. ~MEM (FST x) (MAP s2n_blobv_data [b1; b2; b3])) bl /\
          (pkey = word 0 \/ ?v. kv m pkey = SOME(Kex_pkey v)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_group_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               (~(params = word 0)
                ==> read (memory :> bytes(word_add params
                           (word s2n_kgp_pub),24)) s = b1 /\
                    read (memory :> bytes(word_add params
                           (word s2n_kgp_priv),24)) s = b2 /\
                    read (memory :> bytes(word_add params
                           (word s2n_kgp_ss),24)) s = b3 /\
                    read (memory :> bytes64(word_add params
                           (word s2n_kgp_pkey))) s = pkey) /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl /\
               (if params = word 0 then
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s
                else
                  read (memory :> bytes(word_add params
                         (word s2n_kgp_pub),24)) s =
                  (if s2n_blobv_data b1 = word 0 then b1 else 0) /\
                  read (memory :> bytes(word_add params
                         (word s2n_kgp_priv),24)) s =
                  (if s2n_blobv_data b2 = word 0 then b2 else 0) /\
                  read (memory :> bytes(word_add params
                         (word s2n_kgp_ss),24)) s =
                  (if s2n_blobv_data b3 = word 0 then b3 else 0) /\
                  read (memory :> bytes64(word_add params
                         (word s2n_kgp_pkey))) s = word 0 /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        evp_kex_frame kv ko m pkey m' /\
                        (~(pkey = word 0) ==> kv m' pkey = NONE) /\
                        (pkey = word 0 ==> m' = m)) /\
                  ?h'. heap_repr h' s /\
                       live h' =
                       FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                                [b1; b2; b3]))
                              (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if params = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]
            else MAYCHANGE [memory :> bytes(word_add params
                                             (word s2n_kgp_pub),24);
                            memory :> bytes(word_add params
                                             (word s2n_kgp_priv),24);
                            memory :> bytes(word_add params
                                             (word s2n_kgp_ss),24);
                            memory :> bytes(word_add params
                                             (word s2n_kgp_pkey),8);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
