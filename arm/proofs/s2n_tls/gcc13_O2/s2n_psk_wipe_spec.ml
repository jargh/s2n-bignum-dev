(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_psk_wipe(psk) in the image, for the struct s2n_psk at psk (168 bytes; *)
(* the blobs identity at 8, secret at 32 and early_secret at 72, and its     *)
(* early data config at 96, with the blobs application_protocol and context  *)
(* at 112 and 136): for a NULL psk the result is 0 at once. Otherwise the    *)
(* blobs early_secret, identity and secret are released in turn with         *)
(* s2n_free (see s2n_free_spec.ml: their memory is zeroed, their blocks are  *)
(* freed and their 24 bytes become 0), and then the early data config with   *)
(* s2n_early_data_config_free, which releases application_protocol and       *)
(* context in the same way; the result is 0 (-1 as soon as a callee fails,   *)
(* which the statement excludes).                                            *)
(*                                                                           *)
(* The statement covers the blobs as s2n-tls makes them (s2n_blob_freeable   *)
(* of s2n_kem_free_spec.ml: empty, or growable with a live block of the      *)
(* allocator), different blobs owning different blocks (s2n_blobs_distinct): *)
(* the allocator ends in the state s2n_blobs_free_heap free h [b1; ...; b5] *)
(* (h with the blobs' blocks freed in turn), with the live blocks of h other *)
(* than those of the five blobs, and the blocks of the list bl, live blocks  *)
(* other than the blobs', keep their contents cont. The struct, the          *)
(* thread-local block and the stack are outside the owned regions. The       *)
(* function uses 32 bytes of stack for its frame and, below it, the stack of *)
(* s2n_free (sk + 80 bytes) or of s2n_early_data_config_free (sk + 112       *)
(* bytes); the frame is conditional on psk being NULL.                       *)
(*                                                                           *)
(* s2n_early_data_config_free has no spec of its own: this file states it,   *)
(* S2N_PSK_WIPE_EDCF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT, in the form that     *)
(* s2n_psk_wipe needs (for the struct s2n_early_data_config at config, not   *)
(* NULL, with the blobs v1 at 16 and v2 at 40, both blobs are released with  *)
(* s2n_free as above, the result is 0, and it uses 32 bytes of stack for its *)
(* frame and s2n_free's below it), and s2n_psk_wipe_proof.ml proves it from  *)
(* the theorem of s2n_free. The field s2n_psk__identity, which no other spec *)
(* installs, is installed here (from gen_offsets.py with the structure       *)
(* added).                                                                   *)
(*                                                                           *)
(* Those statements need the struct apart from the owned regions of the      *)
(* allocator. Two more cover a struct in a live block (an element of an      *)
(* array, as in s2n_psk_parameters_wipe, or a block of its own, as in        *)
(* s2n_psk_free): S2N_PSK_WIPE_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT, for  *)
(* a psk at the offset off of a live block (ad,an) of the list bl whose      *)
(* contents cc give the five blobs (s2n_psk_wipe_blobs, freeable and         *)
(* distinct as above): they are released, the block ends with their bytes    *)
(* zeroed (s2n_psk_wiped) and the other blocks of bl keep their contents;    *)
(* and S2N_PSK_WIPE_EDCF_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT, the same   *)
(* for s2n_early_data_config_free. The proof file proves both, from the      *)
(* theorems of s2n_blob_zero, s2n_blob_validate and                          *)
(* s2n_mem_free_no_mlock_impl (through the code of s2n_free).                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_secrets_spec.ml";;

install_layout ["s2n_psk__identity",8; "s2n_psk__identity_size",24];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_psk_wipe"; "s2n_free"; "s2n_early_data_config_free"; "s2n_psk_size";
   "s2n_psk__identity"; "s2n_psk__secret"; "s2n_psk__early_secret";
   "s2n_psk__early_data_config"; "s2n_early_data_config_size";
   "s2n_early_data_config__application_protocol";
   "s2n_early_data_config__context"; "got_free"; "got_memset";
   "data_s2n_mem_free_cb"; "data_initialized"; "libs2n_data";
   "libs2n_data_size"];;

let () = assert
 (map layout ["s2n_psk_size"; "s2n_psk__identity"; "s2n_psk__secret";
              "s2n_psk__early_secret"; "s2n_psk__early_data_config";
              "s2n_early_data_config_size";
              "s2n_early_data_config__application_protocol";
              "s2n_early_data_config__context"] =
  [168; 8; 32; 72; 96; 64; 16; 40]);;

(* ------------------------------------------------------------------------- *)
(* The state of the allocator after the release of a blob v with s2n_free   *)
(* (h for an empty blob, otherwise h with its block freed), and after the    *)
(* release of a list of blobs in turn.                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_blob_free_heap = new_definition
 `s2n_blob_free_heap (free:H->int64->H) h v =
    if s2n_blobv_data v = word 0 then h else free h (s2n_blobv_data v)`;;

let s2n_blobs_free_heap = define
 `(s2n_blobs_free_heap (free:H->int64->H) h [] = h) /\
  (s2n_blobs_free_heap free h (CONS v vs) =
   s2n_blobs_free_heap free (s2n_blob_free_heap free h v) vs)`;;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_early_data_config_free (proved in the proof file).   *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_WIPE_EDCF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!config v1 v2 bl h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(config = word 0) /\
     ALL (s2n_blob_freeable (live h)) [v1; v2] /\
     s2n_blobs_distinct [v1; v2] /\
     (!x. MEM x bl
          ==> MEM x (live h) /\ ~MEM (FST x) (MAP s2n_blobv_data [v1; v2])) /\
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
     ALL (nonoverlapping (config,64)) regions /\
     ALL (nonoverlapping (config,64))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_early_data_config_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = config /\
               read (memory :> bytes(word_add config (word 16),24)) s = v1 /\
               read (memory :> bytes(word_add config (word 40),24)) s = v2 /\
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
               read (memory :> bytes(word_add config (word 16),24)) s = 0 /\
               read (memory :> bytes(word_add config (word 40),24)) s = 0 /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl /\
               heap_repr (s2n_blobs_free_heap free h [v1; v2]) s /\
               live (s2n_blobs_free_heap free h [v1; v2]) =
               FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [v1; v2]))
                      (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add config (word 16),48);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PSK_WIPE_EDCF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PSK_WIPE_EDCF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!psk b1 b2 b3 b4 b5 bl h cont pc returnaddress stackpointer regions align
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
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (!x. MEM x bl ==> MEM x (live h)) /\
     (~(psk = word 0)
      ==> ALL (nonoverlapping (psk,s2n_psk_size)) regions /\
          ALL (nonoverlapping (psk,s2n_psk_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 144)),sk + 144] /\
          ALL (s2n_blob_freeable (live h)) [b1; b2; b3; b4; b5] /\
          s2n_blobs_distinct [b1; b2; b3; b4; b5] /\
          ALL (\x. ~MEM (FST x) (MAP s2n_blobv_data [b1; b2; b3; b4; b5]))
              bl)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = psk /\
               (~(psk = word 0)
                ==> read (memory :> bytes(word_add psk
                           (word s2n_psk__early_secret),24)) s = b1 /\
                    read (memory :> bytes(word_add psk
                           (word s2n_psk__identity),24)) s = b2 /\
                    read (memory :> bytes(word_add psk
                           (word s2n_psk__secret),24)) s = b3 /\
                    read (memory :> bytes(word_add psk (word 112),24)) s =
                    b4 /\
                    read (memory :> bytes(word_add psk (word 136),24)) s =
                    b5) /\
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
               (if psk = word 0 then heap_repr h s
                else
                  read (memory :> bytes(word_add psk
                         (word s2n_psk__early_secret),24)) s = 0 /\
                  read (memory :> bytes(word_add psk
                         (word s2n_psk__identity),24)) s = 0 /\
                  read (memory :> bytes(word_add psk
                         (word s2n_psk__secret),24)) s = 0 /\
                  read (memory :> bytes(word_add psk (word 112),24)) s = 0 /\
                  read (memory :> bytes(word_add psk (word 136),24)) s = 0 /\
                  heap_repr (s2n_blobs_free_heap free h [b1; b2; b3; b4; b5])
                            s /\
                  live (s2n_blobs_free_heap free h [b1; b2; b3; b4; b5]) =
                  FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                           [b1; b2; b3; b4; b5]))
                         (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if psk = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(word_add psk (word 8),152);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 144)),sk + 144)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PSK_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PSK_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* A struct s2n_psk at the offset off of a block with the bytes c: its five  *)
(* blobs in the order in which s2n_psk_wipe releases them (early_secret,     *)
(* identity, secret, and application_protocol and context of the early data  *)
(* config; s2n_edcf_blobs for the two of an early data config at off), and  *)
(* the bytes of the block after the five blobs are zeroed (s2n_bytes_clear   *)
(* of s2n_psk_parameters_wipe_secrets_spec.ml).                              *)
(* ------------------------------------------------------------------------- *)

let s2n_psk_wipe_blobs = new_definition
 `s2n_psk_wipe_blobs (c:num) off =
    [c DIV 2 EXP (8 * (off + s2n_psk__early_secret)) MOD 2 EXP 192;
     c DIV 2 EXP (8 * (off + s2n_psk__identity)) MOD 2 EXP 192;
     c DIV 2 EXP (8 * (off + s2n_psk__secret)) MOD 2 EXP 192;
     c DIV 2 EXP (8 * (off + 112)) MOD 2 EXP 192;
     c DIV 2 EXP (8 * (off + 136)) MOD 2 EXP 192]`;;

let s2n_edcf_blobs = new_definition
 `s2n_edcf_blobs (c:num) off =
    [c DIV 2 EXP (8 * (off + 16)) MOD 2 EXP 192;
     c DIV 2 EXP (8 * (off + 40)) MOD 2 EXP 192]`;;

let s2n_psk_wiped = new_definition
 `s2n_psk_wiped (c:num) off =
    s2n_bytes_clear
     (s2n_bytes_clear
       (s2n_bytes_clear
         (s2n_bytes_clear
           (s2n_bytes_clear c (off + s2n_psk__early_secret) 24)
           (off + s2n_psk__identity) 24)
         (off + s2n_psk__secret) 24)
       (off + 112) 24)
     (off + 136) 24`;;

(* ------------------------------------------------------------------------- *)
(* s2n_early_data_config_free for a config at the offset off of a live block *)
(* (ad,an) of the list bl, whose contents cc give its blobs (at off + 16 and *)
(* off + 40): both are released with s2n_free, and the block has the bytes   *)
(* of the two blobs zeroed.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_WIPE_EDCF_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer regions
    align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea
    el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     off + s2n_early_data_config_size <= an /\ an < 2 EXP 32 /\
     MEM (ad,an) bl /\
     ALL (s2n_blob_freeable (live h)) (s2n_edcf_blobs (cc(ad,an)) off) /\
     s2n_blobs_distinct (s2n_edcf_blobs (cc(ad,an)) off) /\
     (!x. MEM x bl
          ==> MEM x (live h) /\
              ~MEM (FST x)
                   (MAP s2n_blobv_data (s2n_edcf_blobs (cc(ad,an)) off))) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_early_data_config_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add ad (word off) /\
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
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               ALL (\blk. read (memory :> bytes blk) s =
                          if blk = (ad,an)
                          then s2n_bytes_clear
                                (s2n_bytes_clear (cc blk) (off + 16) 24)
                                (off + 40) 24
                          else cc blk) bl /\
               heap_repr (s2n_blobs_free_heap free h
                           (s2n_edcf_blobs (cc(ad,an)) off)) s /\
               live (s2n_blobs_free_heap free h
                      (s2n_edcf_blobs (cc(ad,an)) off)) =
               FILTER (\(q,n). ~MEM q
                 (MAP s2n_blobv_data (s2n_edcf_blobs (cc(ad,an)) off)))
                (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PSK_WIPE_EDCF_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PSK_WIPE_EDCF_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* s2n_psk_wipe for a psk at the offset off of a live block (ad,an) of the   *)
(* list bl (an element of an array, or a block of its own), whose contents   *)
(* cc give its blobs: the five blobs are released, the block has their bytes *)
(* zeroed (s2n_psk_wiped), and the other blocks of bl keep their contents.   *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_WIPE_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer regions
    align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea
    el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     off + s2n_psk_size <= an /\ an < 2 EXP 32 /\ MEM (ad,an) bl /\
     ALL (s2n_blob_freeable (live h)) (s2n_psk_wipe_blobs (cc(ad,an)) off) /\
     s2n_blobs_distinct (s2n_psk_wipe_blobs (cc(ad,an)) off) /\
     (!x. MEM x bl
          ==> MEM x (live h) /\
              ~MEM (FST x)
                   (MAP s2n_blobv_data
                        (s2n_psk_wipe_blobs (cc(ad,an)) off))) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add ad (word off) /\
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
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               ALL (\blk. read (memory :> bytes blk) s =
                          if blk = (ad,an) then s2n_psk_wiped (cc blk) off
                          else cc blk) bl /\
               heap_repr (s2n_blobs_free_heap free h
                           (s2n_psk_wipe_blobs (cc(ad,an)) off)) s /\
               live (s2n_blobs_free_heap free h
                      (s2n_psk_wipe_blobs (cc(ad,an)) off)) =
               FILTER (\(q,n). ~MEM q
                 (MAP s2n_blobv_data (s2n_psk_wipe_blobs (cc(ad,an)) off)))
                (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 144)),
                                      sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PSK_WIPE_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PSK_WIPE_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
