(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kem_free(params) in the image: for a NULL params the result is 0 and  *)
(* nothing changes. Otherwise the three blobs of the struct s2n_kem_params   *)
(* at params (the public key b1 at s2n_kem_params__public_key, the private   *)
(* key b2 at s2n_kem_params__private_key and the shared secret b3 at         *)
(* s2n_kem_params__shared_secret; the KEM pointer at 0 is kept) are released *)
(* with s2n_free_or_wipe (see s2n_free_or_wipe_spec.ml), in the order b2, b1 *)
(* and b3, and the result is that of the last one (-1 if a release fails,    *)
(* without the later ones). For the blobs that the statement covers, each    *)
(* blob that owns memory is zeroed, its block freed and its 24 bytes become  *)
(* 0, and an empty blob is kept; the result is 0.                            *)
(*                                                                           *)
(* The statement covers the blobs as s2n-tls makes them (s2n_blob_freeable): *)
(* each blob is empty (a NULL data pointer with sizes 0) or a growable blob  *)
(* whose memory is the live block (data,allocated) of the allocator, with a  *)
(* size at most the allocated size, the blocks of different blobs different  *)
(* (s2n_blobs_distinct). The allocator ends with the live blocks of h other  *)
(* than those of the blobs (live h' below), and the live blocks in the list  *)
(* bl, which are not those of the blobs, keep their contents cont. The       *)
(* parameters, the thread-local block and the stack are outside the owned    *)
(* regions. The function uses 32 bytes of stack for its frame and, below it, *)
(* the stack of s2n_free_or_wipe (sk + 80 bytes).                            *)
(*                                                                           *)
(* The fields of the struct s2n_kem_params other than the private key come   *)
(* from s2n_kem_encapsulate_spec.ml; the private key is installed here, as   *)
(* the difference of its offsets in the connection.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_or_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_encapsulate_spec.ml";;

install_layout
 ["s2n_kem_params__private_key",
  layout("s2n_connection__kex_params__server_kem_group_params__kem_params" ^
         "__private_key") -
  layout "s2n_connection__kex_params__server_kem_group_params__kem_params"];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_kem_free"; "s2n_free_or_wipe"; "got_free"; "got_memset";
   "data_s2n_mem_free_cb"; "data_initialized"; "libs2n_data";
   "libs2n_data_size"];;

let () = assert (layout "s2n_kem_params_size" = 80 &&
                 layout "s2n_kem_params__public_key" = 8 &&
                 layout "s2n_kem_params__private_key" = 32 &&
                 layout "s2n_kem_params__shared_secret" = 56);;

(* ------------------------------------------------------------------------- *)
(* The fields of a struct s2n_blob from the number v of its 24 bytes (as in  *)
(* s2n_alloc_spec.ml: data at 0, size at 8, allocated at 12, the flags byte  *)
(* at 16), and the blobs that s2n_free and s2n_free_or_wipe release without  *)
(* failing: a NULL data pointer with size and allocated size 0 (an empty     *)
(* blob), or a growable blob whose memory is a live block (data,allocated)   *)
(* of nonzero size of the allocator, with the size at most the allocated     *)
(* size.                                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_blobv_data = new_definition
 `s2n_blobv_data (v:num) = word(v MOD 2 EXP 64):int64`;;

let s2n_blobv_size = new_definition
 `s2n_blobv_size (v:num) = word(v DIV 2 EXP 64 MOD 2 EXP 32):int32`;;

let s2n_blobv_alloc = new_definition
 `s2n_blobv_alloc (v:num) = word(v DIV 2 EXP 96 MOD 2 EXP 32):int32`;;

let s2n_blobv_flags = new_definition
 `s2n_blobv_flags (v:num) = word(v DIV 2 EXP 128 MOD 2 EXP 8):byte`;;

let s2n_blob_freeable = new_definition
 `s2n_blob_freeable (live:(int64#num)list) (v:num) <=>
    (s2n_blobv_data v = word 0
     ==> s2n_blobv_size v = word 0 /\ s2n_blobv_alloc v = word 0) /\
    (~(s2n_blobv_data v = word 0)
     ==> bit 0 (s2n_blobv_flags v) /\ ~(s2n_blobv_alloc v = word 0) /\
         MEM (s2n_blobv_data v,val(s2n_blobv_alloc v)) live /\
         val(s2n_blobv_size v) <= val(s2n_blobv_alloc v))`;;

(* Different blobs own different blocks                                      *)

let s2n_blobs_distinct = new_definition
 `s2n_blobs_distinct (vs:num list) <=>
    PAIRWISE (\v w. s2n_blobv_data v = word 0 \/
                    ~(s2n_blobv_data v = s2n_blobv_data w)) vs`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KEM_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params b1 b2 b3 bl h cont pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (!x. MEM x bl ==> MEM x (live h)) /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,s2n_kem_params_size)) regions /\
          ALL (nonoverlapping (params,s2n_kem_params_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 112)),sk + 112] /\
          ALL (s2n_blob_freeable (live h)) [b1; b2; b3] /\
          s2n_blobs_distinct [b1; b2; b3] /\
          ALL (\x. ~MEM (FST x) (MAP s2n_blobv_data [b1; b2; b3])) bl)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               (~(params = word 0)
                ==> read (memory :> bytes(word_add params
                           (word s2n_kem_params__public_key),24)) s = b1 /\
                    read (memory :> bytes(word_add params
                           (word s2n_kem_params__private_key),24)) s = b2 /\
                    read (memory :> bytes(word_add params
                           (word s2n_kem_params__shared_secret),24)) s =
                    b3) /\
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
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl /\
               (if params = word 0 then heap_repr h s
                else
                  read (memory :> bytes(word_add params
                         (word s2n_kem_params__public_key),24)) s =
                  (if s2n_blobv_data b1 = word 0 then b1 else 0) /\
                  read (memory :> bytes(word_add params
                         (word s2n_kem_params__private_key),24)) s =
                  (if s2n_blobv_data b2 = word 0 then b2 else 0) /\
                  read (memory :> bytes(word_add params
                         (word s2n_kem_params__shared_secret),24)) s =
                  (if s2n_blobv_data b3 = word 0 then b3 else 0) /\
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
                              (word s2n_kem_params__public_key),24);
                            memory :> bytes(word_add params
                              (word s2n_kem_params__private_key),24);
                            memory :> bytes(word_add params
                              (word s2n_kem_params__shared_secret),24);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_KEM_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEM_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
