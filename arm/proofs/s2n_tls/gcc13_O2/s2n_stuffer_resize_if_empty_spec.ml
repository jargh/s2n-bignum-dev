(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_resize_if_empty(stuffer, n) in the image: for the struct      *)
(* s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml; data, size,       *)
(* allocated and g are the data pointer, the size, the allocated size and    *)
(* the byte of the growable flag of its blob, and fl the byte of its flags)  *)
(* and a 32-bit unsigned n:                                                  *)
(*                                                                           *)
(*  - a NULL stuffer: the error S2N_ERR_NULL is reported and the result is   *)
(*    -1;                                                                    *)
(*  - otherwise, after s2n_blob_validate (which cannot fail here), if the    *)
(*    data pointer is not NULL nothing changes and the result is 0;          *)
(*  - a tainted stuffer (bit 2 of fl): the error                             *)
(*    S2N_ERR_RESIZE_TAINTED_STUFFER is reported and the result is -1;       *)
(*  - a stuffer that is not growable (bit 1 of fl clear): the error          *)
(*    S2N_ERR_RESIZE_STATIC_STUFFER is reported and the result is -1;        *)
(*  - otherwise s2n_realloc(blob, n) (see s2n_realloc_spec.ml) gives the     *)
(*    empty blob n bytes, and the result is 0 if it succeeds and -1 if it    *)
(*    fails: for n = 0 the 24 bytes of the blob become 0 and the result is   *)
(*    0; otherwise a block of n bytes is asked for from the allocation       *)
(*    callback, and either it fails, the callback has reported               *)
(*    S2N_ERR_ALLOC, the blob is unchanged and the result is -1, or the blob *)
(*    becomes the growable blob of the new block (p,val n), with size and    *)
(*    allocated n, and the result is 0.                                      *)
(*                                                                           *)
(* The statement assumes that the blob of an untainted growable stuffer with *)
(* a NULL data pointer is empty (size and allocated 0). It uses 32 bytes of  *)
(* stack for its frame and, below it, 16 bytes for s2n_blob_validate or the  *)
(* stack of s2n_realloc (sk + 160 bytes).                                    *)
(*                                                                           *)
(* The allocator is as in s2n_alloc_spec.ml: cont gives the contents of the  *)
(* live blocks of h, which keep them, and with alloc h (val n) = (p,h1) the  *)
(* allocator is in state h, except after a call of the callback, when it is  *)
(* in state h1, with the live blocks of h if p is NULL and otherwise with    *)
(* the new block (p,val n) in front of them. The frame has the 24 bytes of   *)
(* the blob only on the paths that call s2n_realloc; the stuffer, the        *)
(* thread-local block and the stack are outside the owned regions, and the   *)
(* frame includes the owned regions.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_resize_if_empty"; "S2N_ERR_NULL"; "S2N_ERR_ALLOC";
   "S2N_ERR_RESIZE_TAINTED_STUFFER"; "S2N_ERR_RESIZE_STATIC_STUFFER"];;

let S2N_STUFFER_RESIZE_IF_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer n data size allocated g fl h cont p h1 pc returnaddress
   stackpointer regions align (heap_repr:H->armstate->bool) live alloc free
   fm ff sk tga msf mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     alloc h (val n) = (p,h1) /\
     (~(stuffer = word 0) /\ data = word 0 /\ ~bit 2 fl /\ bit 1 fl
      ==> size = word 0 /\ allocated = word 0) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 192)),sk + 192]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 192)),sk + 192))
      [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_malloc),8; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_memmove),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el] /\
     (~(stuffer = word 0)
      ==> ALL (nonoverlapping (stuffer,40)) regions /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_malloc),8;
            word(pc + got_free),8; word(pc + got_memset),8;
            word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_malloc_cb),8;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 192)),sk + 192])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_resize_if_empty) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 12))) s =
               allocated /\
               read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if ~(data = word 0) then
                  read X0 s = word 0 /\ heap_repr h s
                else if bit 2 fl then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_RESIZE_TAINTED_STUFFER /\
                  heap_repr h s
                else if ~bit 1 fl then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_RESIZE_STATIC_STUFFER /\
                  heap_repr h s
                else if n = word 0 then
                  read X0 s = word 0 /\ heap_repr h s /\
                  read (memory :> bytes(stuffer,24)) s = 0
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64 stuffer) s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 8))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 12))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add stuffer (word 16))) s = g
                else
                  read X0 s = word 0 /\
                  heap_repr h1 s /\ live h1 = CONS (p,val n) (live h) /\
                  read (memory :> bytes64 stuffer) s = p /\
                  read (memory :> bytes32(word_add stuffer (word 8))) s = n /\
                  read (memory :> bytes32(word_add stuffer (word 12))) s = n /\
                  bit 0 (read (memory :> bytes8(word_add stuffer (word 16)))
                              s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if stuffer = word 0 \/ ~(data = word 0) \/ bit 2 fl \/ ~bit 1 fl
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 192)),sk + 192)]
            else MAYCHANGE [memory :> bytes(stuffer,24);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 192)),sk + 192)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_STUFFER_RESIZE_IF_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_RESIZE_IF_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
