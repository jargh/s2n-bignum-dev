(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_realloc(b, n) in the image: for the struct s2n_blob at b (as in       *)
(* s2n_free_without_wipe_spec.ml, with data, size, allocated and the byte g  *)
(* of its growable flag) and a 32-bit unsigned n, it checks that s2n-tls is  *)
(* initialized (the byte data_initialized, which the precondition takes to   *)
(* be 1). Then:                                                              *)
(*                                                                           *)
(*  - a NULL b: the error S2N_ERR_NULL is reported and the result is -1;     *)
(*  - a blob that is not growable, unless it is empty (data NULL, size and   *)
(*    allocated 0): the error S2N_ERR_RESIZE_STATIC_BLOB is reported and the *)
(*    result is -1;                                                          *)
(*  - otherwise, for n = 0: the blob's memory is zeroed and released by      *)
(*    s2n_blob_zero and s2n_free_without_wipe, the 24 bytes of b become 0    *)
(*    and the result is 0;                                                   *)
(*  - for 0 < n <= allocated: the size becomes n, after s2n_blob_slice and   *)
(*    s2n_blob_zero have zeroed the bytes of the data from n to size if n is *)
(*    smaller than size, and the result is 0;                                *)
(*  - for allocated < n: a block of n bytes is asked for from the allocation *)
(*    callback, called through the function pointer data_s2n_mem_malloc_cb,  *)
(*    which the precondition takes to be s2n_mem_malloc_no_mlock_impl (so    *)
(*    the deallocation callback of s2n_free_without_wipe is                  *)
(*    s2n_mem_free_no_mlock_impl). If the callback fails, it has reported    *)
(*    S2N_ERR_ALLOC, the blob is unchanged and the result is -1. Otherwise   *)
(*    the size bytes of the data are copied to the new block (by             *)
(*    s2n_ensure_memmove_trace, if size is not 0), the old memory, if any,   *)
(*    is zeroed and released as for n = 0, b becomes the growable blob of    *)
(*    the new block with size and allocated n, and the result is 0. The      *)
(*    checks that the code makes after a successful callback (of the         *)
(*    allocated size and the pointer it returned, of the result of the copy  *)
(*    and of the release) then succeed, so their error reports are not       *)
(*    reached.                                                               *)
(*                                                                           *)
(* It uses 80 bytes of stack for its frame and, below it, 80 bytes for       *)
(* s2n_blob_slice or the 48 bytes of the callbacks with the window of sk     *)
(* bytes of malloc or free below those (see s2n_mem_malloc_no_mlock_impl and *)
(* s2n_free_without_wipe), all in the sk + 160 bytes below the stack         *)
(* pointer.                                                                  *)
(*                                                                           *)
(* The allocator is abstract, as in utils/alloc_contract.ml, with malloc and *)
(* free at the addresses fm and ff read from the GOT. Neither the owned      *)
(* regions nor the stack contain the address 0 (the range word 0,1 in the    *)
(* lists of ranges disjoint from them). The statement covers the growable    *)
(* blobs that s2n-tls's allocation functions make (and any blob that is not  *)
(* growable): a growable blob with a NULL data pointer has size and          *)
(* allocated 0, and one with a data pointer owns the live block              *)
(* (data,allocated) of the allocator, with allocated not 0 and size at most  *)
(* allocated. v is the contents of the size bytes at data, and cont gives    *)
(* the contents of the other live blocks, which keep them. With              *)
(* alloc h (val n) = (p,h1), the allocator is then in state:                 *)
(*                                                                           *)
(*  - h after an error report of s2n_realloc or an in-place resize;          *)
(*  - h, or free h data if data is not NULL, for n = 0, with the live blocks *)
(*    of h other than the blob's;                                            *)
(*  - h1 if the callback fails, with the same live blocks as h;              *)
(*  - h1, or free h1 data if data is not NULL, if the callback succeeds,     *)
(*    with the live blocks of h other than the blob's and, in front, the new *)
(*    block (p,val n), whose first size bytes are v. After an in-place       *)
(*    resize the size bytes at data are v with the bytes from n on zeroed,   *)
(*    that is v MOD 2 EXP (8 * val n). So the blob that results satisfies    *)
(*    the conditions of the statement again, for the next call.              *)
(*                                                                           *)
(* Everything else that the function writes (the blob, the thread-local      *)
(* block for the error reports and the stack) is outside the owned regions,  *)
(* and the frame includes the owned regions.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_slice_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mem_malloc_no_mlock_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_without_wipe_spec.ml";;

let S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!b n data size allocated g v h cont p h1 pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk
   tga msf mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     alloc h (val n) = (p,h1) /\
     (bit 0 g
      ==> (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
          (~(data = word 0)
           ==> MEM (data,val allocated) (live h) /\
               ~(allocated = word 0) /\ val size <= val allocated)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 160)),sk + 160]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 160)),sk + 160))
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
     (~(b = word 0)
      ==> ALL (nonoverlapping (b,24)) regions /\
          ALL (nonoverlapping (b,24))
           [word pc,libs2n_size; word(pc + got_malloc),8;
            word(pc + got_free),8; word(pc + got_memset),8;
            word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_malloc_cb),8;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 160)),sk + 160])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_realloc) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\ read W1 s = n /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s = size /\
               read (memory :> bytes32(word_add b (word 12))) s = allocated /\
               read (memory :> bytes8(word_add b (word 16))) s = g /\
               read (memory :> bytes(data,val size)) s = v /\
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
                   (FILTER (\(q,m). ~(q = data)) (live h)))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,m). ~(q = data)) (live h)) /\
               (if b = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if ~bit 0 g /\
                        ~(data = word 0 /\ size = word 0 /\
                          allocated = word 0)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_RESIZE_STATIC_BLOB /\
                  heap_repr h s
                else if n = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes(b,24)) s = 0 /\
                  heap_repr (if data = word 0 then h else free h data) s /\
                  live (if data = word 0 then h else free h data) =
                  FILTER (\(q,m). ~(q = data)) (live h)
                else if val n <= val allocated then
                  read X0 s = word 0 /\
                  heap_repr h s /\
                  read (memory :> bytes64 b) s = data /\
                  read (memory :> bytes32(word_add b (word 8))) s = n /\
                  read (memory :> bytes32(word_add b (word 12))) s =
                  allocated /\
                  read (memory :> bytes8(word_add b (word 16))) s = g /\
                  read (memory :> bytes(data,val size)) s =
                  v MOD 2 EXP (8 * val n)
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64 b) s = data /\
                  read (memory :> bytes32(word_add b (word 8))) s = size /\
                  read (memory :> bytes32(word_add b (word 12))) s =
                  allocated /\
                  read (memory :> bytes8(word_add b (word 16))) s = g /\
                  read (memory :> bytes(data,val size)) s = v
                else
                  read X0 s = word 0 /\
                  heap_repr (if data = word 0 then h1 else free h1 data) s /\
                  live (if data = word 0 then h1 else free h1 data) =
                  CONS (p,val n) (FILTER (\(q,m). ~(q = data)) (live h)) /\
                  read (memory :> bytes64 b) s = p /\
                  read (memory :> bytes32(word_add b (word 8))) s = n /\
                  read (memory :> bytes32(word_add b (word 12))) s = n /\
                  bit 0 (read (memory :> bytes8(word_add b (word 16))) s) /\
                  read (memory :> bytes(p,val size)) s = v))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 160)),
                                      sk + 160)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
