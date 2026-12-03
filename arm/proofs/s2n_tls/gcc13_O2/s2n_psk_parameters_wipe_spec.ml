(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_psk_parameters_wipe(params) in the image: for a NULL params the error *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise each of the len  *)
(* pre-shared keys of the array psk_list of the struct s2n_psk_parameters at *)
(* params (as in s2n_psk_parameters_wipe_secrets_spec.ml: the memory of the  *)
(* array the blob of data ad, size asz, allocated size aal and growable flag *)
(* in the byte ag, with the element size es; the struct s2n_psk with index i *)
(* at ad + i * es, as s2n_array_get gives it) is released with s2n_psk_wipe  *)
(* (see s2n_psk_wipe_spec.ml: its five blobs are zeroed and freed), then the *)
(* memory of the array is released with s2n_free (zeroed and its block       *)
(* freed), and the struct is initialized again with s2n_psk_parameters_init  *)
(* (its 64 bytes 0 but the element size s2n_psk_size of the new empty       *)
(* array). The result is 0 (-1 as soon as a callee fails, which the          *)
(* statement excludes).                                                      *)
(*                                                                           *)
(* The statement covers the arrays as s2n-tls makes them: the conditions     *)
(* that s2n_array_validate checks, the memory of the array empty (a NULL     *)
(* data pointer with sizes 0) or growable with a live block (ad,aal) of the  *)
(* allocator, and the five blobs of each PSK (s2n_psk_wipe_blobs of          *)
(* s2n_psk_wipe_spec.ml, of the contents of that block) as there:            *)
(* s2n_blob_freeable, all of them s2n_blobs_distinct, and none owning the    *)
(* array's memory. s2n_ppw_blobs lists them in the order in which they are   *)
(* released; the allocator ends in the state s2n_ppw_heap (their blocks and  *)
(* then the array's block freed in turn), with the live blocks of h other    *)
(* than those, which keep their contents cont. The struct, the thread-local  *)
(* block and the stack are outside the owned regions and apart from the      *)
(* address 0. The function uses 64 bytes of stack for its frame and, below   *)
(* it, the stack of s2n_array_get (112 bytes), s2n_psk_wipe (sk + 144),      *)
(* s2n_free (sk + 80) or s2n_psk_parameters_init (sk + 240): sk + 304 bytes  *)
(* in all. The frame is conditional on params being NULL.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_secrets_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_wipe_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_psk_parameters_wipe"; "s2n_psk_wipe"; "s2n_array_get"; "s2n_free";
   "s2n_psk_parameters_init"; "s2n_psk_size"; "s2n_psk_parameters_size";
   "s2n_psk_parameters__psk_list__mem__data";
   "s2n_psk_parameters__psk_list__mem__size";
   "s2n_psk_parameters__psk_list__mem__allocated";
   "s2n_psk_parameters__psk_list__mem__growable";
   "s2n_psk_parameters__psk_list__len";
   "s2n_psk_parameters__psk_list__element_size"; "got_malloc"; "got_free";
   "got_memset"; "got_memmove"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized"; "libs2n_data";
   "libs2n_data_size"; "S2N_ERR_NULL"];;

let () = assert
 (map layout ["s2n_psk_size"; "s2n_psk_parameters_size";
              "s2n_psk_parameters__psk_list__mem__data";
              "s2n_psk_parameters__psk_list__mem__size";
              "s2n_psk_parameters__psk_list__mem__allocated";
              "s2n_psk_parameters__psk_list__mem__growable";
              "s2n_psk_parameters__psk_list__len";
              "s2n_psk_parameters__psk_list__element_size"] =
  [168; 64; 8; 16; 20; 24; 32; 36]);;

(* ------------------------------------------------------------------------- *)
(* The blobs of the first i PSKs of an array whose memory has the bytes c    *)
(* and the element size es, in the order in which they are released (five   *)
(* for each PSK, as s2n_psk_wipe releases them), and the state of the        *)
(* allocator after the release of the blobs of the len PSKs and then of the  *)
(* memory ad of the array (unless it is NULL).                               *)
(* ------------------------------------------------------------------------- *)

let s2n_ppw_blobs = define
 `s2n_ppw_blobs (c:num) es 0 = [] /\
  s2n_ppw_blobs c es (SUC i) =
    APPEND (s2n_ppw_blobs c es i) (s2n_psk_wipe_blobs c (i * es))`;;

let s2n_ppw_heap = new_definition
 `s2n_ppw_heap (free:H->int64->H) h (ad:int64) c es len =
    if ad = word 0 then s2n_blobs_free_heap free h (s2n_ppw_blobs c es len)
    else free (s2n_blobs_free_heap free h (s2n_ppw_blobs c es len)) ad`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params ad asz aal ag len es h cont pc returnaddress stackpointer regions
   align (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 304)),sk + 304]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 304)),sk + 304))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,s2n_psk_parameters_size)) regions /\
          ALL (nonoverlapping (params,s2n_psk_parameters_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 304)),sk + 304] /\
          (ad = word 0 ==> asz = word 0 /\ aal = word 0) /\
          (~(ad = word 0)
           ==> bit 0 ag /\ MEM (ad,val aal) (live h) /\ val asz <= val aal) /\
          (~(len = word 0)
           ==> ~(ad = word 0) /\ s2n_psk_size <= val es /\
               val len * val es <= val asz /\
               ALL (s2n_blob_freeable (live h))
                   (s2n_ppw_blobs (cont(ad,val aal)) (val es) (val len)) /\
               s2n_blobs_distinct
                (s2n_ppw_blobs (cont(ad,val aal)) (val es) (val len)) /\
               ALL (\v. ~(s2n_blobv_data v = ad))
                   (s2n_ppw_blobs (cont(ad,val aal)) (val es) (val len))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_parameters_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               (~(params = word 0)
                ==> read (memory :> bytes64(word_add params
                      (word s2n_psk_parameters__psk_list__mem__data))) s =
                    ad /\
                    read (memory :> bytes32(word_add params
                      (word s2n_psk_parameters__psk_list__mem__size))) s =
                    asz /\
                    read (memory :> bytes32(word_add params
                      (word s2n_psk_parameters__psk_list__mem__allocated)))
                         s = aal /\
                    read (memory :> bytes8(word_add params
                      (word s2n_psk_parameters__psk_list__mem__growable)))
                         s = ag /\
                    read (memory :> bytes32(word_add params
                      (word s2n_psk_parameters__psk_list__len))) s = len /\
                    read (memory :> bytes32(word_add params
                      (word s2n_psk_parameters__psk_list__element_size)))
                         s = es) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                             (s2n_ppw_blobs (cont(ad,val aal)) (val es)
                                            (val len))))
                           (live h)))
          (\s. read PC s = returnaddress /\
               (if params = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                (s2n_ppw_blobs (cont(ad,val aal)) (val es)
                                               (val len))))
                              (live h))
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(params,s2n_psk_parameters_size)) s =
                  2 EXP (8 * s2n_psk_parameters__psk_list__element_size) *
                  s2n_psk_size /\
                  heap_repr (s2n_ppw_heap free h ad (cont(ad,val aal))
                                          (val es) (val len)) s /\
                  live (s2n_ppw_heap free h ad (cont(ad,val aal)) (val es)
                                     (val len)) =
                  FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                   (s2n_ppw_blobs (cont(ad,val aal)) (val es)
                                                  (val len))) /\
                                  ~(q = ad))
                         (live h) /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live (s2n_ppw_heap free h ad (cont(ad,val aal))
                                          (val es) (val len)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if params = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 304)),sk + 304)]
            else MAYCHANGE [memory :> bytes(params,s2n_psk_parameters_size);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 304)),sk + 304)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
