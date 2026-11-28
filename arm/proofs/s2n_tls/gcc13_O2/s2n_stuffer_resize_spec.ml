(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_resize(stuffer, n) in the image: for the struct s2n_stuffer   *)
(* at stuffer (as in s2n_stuffer_init_spec.ml; data, size, allocated and g   *)
(* are the data pointer, the size, the allocated size and the byte of the    *)
(* growable flag of its blob, rc, wc and hwm its read cursor, write cursor   *)
(* and high water mark, and fl the byte of its flags) and a 32-bit unsigned  *)
(* n:                                                                        *)
(*                                                                           *)
(*  - a NULL stuffer: the error S2N_ERR_NULL is reported and the result is   *)
(*    -1;                                                                    *)
(*  - otherwise, after s2n_blob_validate (which cannot fail here), a tainted *)
(*    stuffer (bit 2 of fl) or one that is not growable (bit 1 of fl clear): *)
(*    the error S2N_ERR_RESIZE_TAINTED_STUFFER or                            *)
(*    S2N_ERR_RESIZE_STATIC_STUFFER is reported and the result is -1;        *)
(*  - n = size: nothing changes and the result is 0;                         *)
(*  - n = 0: s2n_stuffer_wipe overwrites the hwm bytes at data with 0x77 and *)
(*    makes the cursors and the high water mark 0, then s2n_free (a tail     *)
(*    call) zeroes and releases the blob's memory and makes its 24 bytes 0;  *)
(*    the result is 0;                                                       *)
(*  - 0 < n < size: the size - n bytes of the data from n on are overwritten *)
(*    with 0x77 (by memset through the PLT), the cursors and the high water  *)
(*    mark that exceed n become n, the size becomes n, and the result is 0;  *)
(*  - size < n: s2n_realloc(blob, n) (see s2n_realloc_spec.ml), with the     *)
(*    result 0 if it succeeds and -1 if it fails: for n at most allocated    *)
(*    the size becomes n in place; otherwise a block of n bytes is asked for *)
(*    from the allocation callback, and either it fails, the callback has    *)
(*    reported S2N_ERR_ALLOC and the blob is unchanged, or the size bytes of *)
(*    the data are copied to the new block, the old memory, if any, is       *)
(*    zeroed and released, and the blob becomes the growable blob of the new *)
(*    block (p,val n), with size and allocated n.                            *)
(*                                                                           *)
(* The statement covers the stuffers that s2n-tls's allocation functions     *)
(* make: for an untainted growable stuffer, the blob with a NULL data        *)
(* pointer has size and allocated 0, and otherwise it is growable, its       *)
(* memory is the live block (data,allocated) of the allocator, allocated is  *)
(* not 0 and size is at most allocated; and the high water mark is at most   *)
(* the size. v is the contents of the size bytes at data, and cont gives the *)
(* contents of the other live blocks, which keep them. With alloc h (val n)  *)
(* = (p,h1), the allocator is then in state h, except after the release for  *)
(* n = 0 (free h data, whose live blocks are those of h other than the       *)
(* blob's) and after a call of the callback (as for s2n_realloc).            *)
(*                                                                           *)
(* It uses 48 bytes of stack for its frame and, below it, the stack of its   *)
(* callees: 16 bytes for s2n_blob_validate, 48 for s2n_stuffer_wipe, sk +    *)
(* 160 for s2n_realloc, and sk + 80 for s2n_free, which runs in the frame of *)
(* the caller. The frame has no range of the stuffer on the paths that do    *)
(* not change it, its 40 bytes for n = 0 or 0 < n < size, and its 24 bytes   *)
(* of blob for size < n. The stuffer, the thread-local block and the stack   *)
(* are outside the owned regions, and the frame includes the owned regions,  *)
(* which contain the blocks whose bytes are overwritten.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_resize"; "S2N_ERR_NULL"; "S2N_ERR_ALLOC";
   "S2N_ERR_RESIZE_TAINTED_STUFFER"; "S2N_ERR_RESIZE_STATIC_STUFFER"];;

let S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer n data size allocated g rc wc hwm fl v h cont p h1 pc
   returnaddress stackpointer regions align (heap_repr:H->armstate->bool)
   live alloc free fm ff sk tga msf mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     alloc h (val n) = (p,h1) /\
     (~(stuffer = word 0) /\ ~bit 2 fl /\ bit 1 fl
      ==> (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
          (~(data = word 0)
           ==> bit 0 g /\ MEM (data,val allocated) (live h) /\
               ~(allocated = word 0) /\ val size <= val allocated) /\
          val hwm <= val size) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 208)),sk + 208]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 208)),sk + 208))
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
            word_sub stackpointer (word(sk + 208)),sk + 208])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_resize) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 12))) s =
               allocated /\
               read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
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
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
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
                else if n = size then
                  read X0 s = word 0 /\ heap_repr h s
                else if n = word 0 then
                  read X0 s = word 0 /\
                  heap_repr (free h data) s /\
                  live (free h data) = FILTER (\(q,m). ~(q = data)) (live h) /\
                  read (memory :> bytes(stuffer,24)) s = 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s = fl
                else if val n < val size then
                  read X0 s = word 0 /\ heap_repr h s /\
                  read (memory :> bytes64 stuffer) s = data /\
                  read (memory :> bytes32(word_add stuffer (word 8))) s = n /\
                  read (memory :> bytes32(word_add stuffer (word 12))) s =
                  allocated /\
                  read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word(MIN (val rc) (val n)) /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word(MIN (val wc) (val n)) /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word(MIN (val hwm) (val n)) /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
                  read (memory :> bytes(data,val n)) s =
                  v MOD 2 EXP (8 * val n) /\
                  read (memory :> bytelist
                         (word_add data (word(val n)),val size - val n)) s =
                  REPLICATE (val size - val n) (word 0x77)
                else if val n <= val allocated then
                  read X0 s = word 0 /\ heap_repr h s /\
                  read (memory :> bytes64 stuffer) s = data /\
                  read (memory :> bytes32(word_add stuffer (word 8))) s = n /\
                  read (memory :> bytes32(word_add stuffer (word 12))) s =
                  allocated /\
                  read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
                  read (memory :> bytes(data,val size)) s = v
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64 stuffer) s = data /\
                  read (memory :> bytes32(word_add stuffer (word 8))) s =
                  size /\
                  read (memory :> bytes32(word_add stuffer (word 12))) s =
                  allocated /\
                  read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
                  read (memory :> bytes(data,val size)) s = v
                else
                  read X0 s = word 0 /\
                  heap_repr (if data = word 0 then h1 else free h1 data) s /\
                  live (if data = word 0 then h1 else free h1 data) =
                  CONS (p,val n) (FILTER (\(q,m). ~(q = data)) (live h)) /\
                  read (memory :> bytes64 stuffer) s = p /\
                  read (memory :> bytes32(word_add stuffer (word 8))) s = n /\
                  read (memory :> bytes32(word_add stuffer (word 12))) s = n /\
                  bit 0 (read (memory :> bytes8(word_add stuffer (word 16)))
                              s) /\
                  read (memory :> bytes(p,val size)) s = v))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if stuffer = word 0 \/ bit 2 fl \/ ~bit 1 fl \/ n = size
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 208)),sk + 208)]
            else if n = word 0 \/ val n < val size
            then MAYCHANGE [memory :> bytes(stuffer,40);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 208)),sk + 208)]
            else MAYCHANGE [memory :> bytes(stuffer,24);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 208)),sk + 208)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
