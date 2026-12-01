(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_psk_parameters_wipe_secrets(params) in the image: for a NULL params   *)
(* the error S2N_ERR_NULL is reported and the result is -1. Otherwise, for   *)
(* each of the len pre-shared keys of the array psk_list of the struct       *)
(* s2n_psk_parameters at params (its memory the blob of data ad, size asz,   *)
(* allocated size aal and growable flag in the byte ag, with the element     *)
(* size es), whose struct s2n_psk with index i is at ad + es * i (as         *)
(* s2n_array_get gives it), the blobs of its early secret and of its secret  *)
(* are released with s2n_free: their memory is zeroed and their blocks       *)
(* freed, and their 24 bytes become 0. The result is 0.                      *)
(*                                                                           *)
(* The statement covers the arrays and blobs as s2n-tls makes them (the      *)
(* conditions that s2n_array_validate checks, and the blobs of the keys as   *)
(* in s2n_kem_free_spec.ml, s2n_blob_freeable and s2n_blobs_distinct, none   *)
(* of them owning the array's memory). The blobs are numbers of the contents *)
(* ac of the array's block (s2n_pw_blobs), and after the call that block has *)
(* the contents s2n_pw_wiped ac es len (the 24 bytes of each of those blobs  *)
(* 0); the allocator ends with the live blocks of h other than those of the  *)
(* blobs, which keep their contents. The struct is apart from the address 0  *)
(* (the array at params + 8 is passed to s2n_array_get, which reports a NULL *)
(* array as an error). The name s2n_psk_size is installed by                 *)
(* s2n_early_data_validate_spec.ml; the offsets of the two blobs in a struct *)
(* s2n_psk (s2n_psk__early_secret and s2n_psk__secret) come from a probe of  *)
(* the build. The function uses 64 bytes of stack for its frame and, below   *)
(* it, the stack of s2n_array_get (112 bytes) or of s2n_free (sk + 80        *)
(* bytes).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_all_keyshares_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mem_free_no_mlock_impl_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the struct s2n_psk that the function uses (from a probe of  *)
(* the build, as offsets.ml has no s2n_psk): the blobs of the secret and of  *)
(* the early secret.                                                         *)
(* ------------------------------------------------------------------------- *)

install_layout ["s2n_psk__secret",32; "s2n_psk__early_secret",72];;

let () = assert (layout "s2n_psk_size" = 168);;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_psk_parameters_wipe_secrets"; "s2n_array_get"; "s2n_free";
   "s2n_psk_parameters__psk_list__mem__data";
   "s2n_psk_parameters__psk_list__mem__size";
   "s2n_psk_parameters__psk_list__mem__allocated";
   "s2n_psk_parameters__psk_list__mem__growable";
   "s2n_psk_parameters__psk_list__len";
   "s2n_psk_parameters__psk_list__element_size"; "got_free"; "got_memset";
   "data_s2n_mem_free_cb"; "data_initialized"; "S2N_ERR_NULL"];;

let () = assert
 (map layout ["s2n_psk_parameters__psk_list__mem__data";
              "s2n_psk_parameters__psk_list__mem__size";
              "s2n_psk_parameters__psk_list__mem__allocated";
              "s2n_psk_parameters__psk_list__mem__growable";
              "s2n_psk_parameters__psk_list__len";
              "s2n_psk_parameters__psk_list__element_size"] =
  [8; 16; 20; 24; 32; 36]);;

(* ------------------------------------------------------------------------- *)
(* The PSKs of the list: the struct s2n_psk with index i is at es * i in the *)
(* memory of the array, whose bytes are ac; the blobs of its early secret    *)
(* and its secret, in the order in which the function frees them             *)
(* (s2n_pw_blobs), and the bytes of the array after they are zeroed          *)
(* (s2n_pw_wiped, with s2n_bytes_clear x a n the number x with its n bytes   *)
(* from a zeroed).                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_bytes_clear = new_definition
 `s2n_bytes_clear (x:num) a n =
    x - (x DIV 2 EXP (8 * a) MOD 2 EXP (8 * n)) * 2 EXP (8 * a)`;;

let s2n_pw_blob = new_definition
 `s2n_pw_blob (ac:num) es i off = ac DIV 2 EXP (8 * (es * i + off)) MOD
                                  2 EXP 192`;;

let s2n_pw_blobs = define
 `s2n_pw_blobs ac es 0 = [] /\
  s2n_pw_blobs ac es (SUC i) =
    APPEND (s2n_pw_blobs ac es i)
           [s2n_pw_blob ac es i s2n_psk__early_secret;
            s2n_pw_blob ac es i s2n_psk__secret]`;;

let s2n_pw_wiped = define
 `s2n_pw_wiped ac es 0 = ac /\
  s2n_pw_wiped ac es (SUC i) =
    s2n_bytes_clear (s2n_bytes_clear (s2n_pw_wiped ac es i)
                                     (es * i + s2n_psk__early_secret) 24)
                    (es * i + s2n_psk__secret) 24`;;

let S2N_PSK_PARAMETERS_WIPE_SECRETS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params ad asz aal ag len es h cont pc returnaddress stackpointer regions
   align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea
   el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 176)),sk + 176]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 176)),sk + 176))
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
            word_sub stackpointer (word(sk + 176)),sk + 176] /\
          (~(len = word 0)
           ==> ~(es = word 0) /\ s2n_psk_size <= val es /\
               val len * val es <= val asz /\ val asz <= val aal /\
               (~(asz = word 0) ==> bit 0 ag) /\ ~(ad = word 0) /\
               MEM (ad,val aal) (live h) /\
               ALL (s2n_blob_freeable (live h))
                   (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)) /\
               s2n_blobs_distinct
                (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)) /\
               ALL (\v. ~(s2n_blobv_data v = ad))
                   (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_parameters_wipe_secrets) /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                             (s2n_pw_blobs (cont(ad,val aal)) (val es)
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
                                (s2n_pw_blobs (cont(ad,val aal)) (val es)
                                              (val len))))
                              (live h))
                else
                  read X0 s = word 0 /\
                  ?h'. heap_repr h' s /\
                       live h' =
                       FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                (s2n_pw_blobs (cont(ad,val aal)) (val es)
                                              (val len))))
                              (live h) /\
                       ALL (\blk. read (memory :> bytes blk) s =
                                  (if blk = (ad,val aal)
                                   then s2n_pw_wiped (cont blk) (val es)
                                                     (val len)
                                   else cont blk))
                           (live h')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 176)),
                                      sk + 176)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PSK_PARAMETERS_WIPE_SECRETS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_PSK_PARAMETERS_WIPE_SECRETS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
