(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_array_enlarge(array, c) in the image: for the struct s2n_array at     *)
(* array (32 bytes: the struct s2n_blob of its memory at 0, as in            *)
(* s2n_realloc_spec.ml, with data, size, allocated and the byte g of its     *)
(* growable flag; the 32-bit length len at 24 and element size es at 28) and *)
(* a 32-bit unsigned capacity c, it resizes the memory to es * c bytes and   *)
(* zeroes the bytes after the len elements:                                  *)
(*                                                                           *)
(*  - a NULL array: the error S2N_ERR_NULL is reported and the result is -1; *)
(*  - es * c of 2^32 or more: s2n_mul_overflow reports                       *)
(*    S2N_ERR_INTEGER_OVERFLOW and the result is -1;                         *)
(*  - otherwise s2n_realloc(blob, es * c) (see s2n_realloc_spec.ml): if it   *)
(*    fails (a blob that is not growable unless it is empty,                 *)
(*    S2N_ERR_RESIZE_STATIC_BLOB, or a failed allocation, S2N_ERR_ALLOC,     *)
(*    with the blob unchanged) the result is -1; otherwise the blob has the  *)
(*    size es * c (its memory released for 0, resized in place up to         *)
(*    allocated, or moved to a new block (p, es * c) of the allocator with   *)
(*    its size bytes copied), and then the bytes from es * len to es * c are *)
(*    set to 0 (by memset through the PLT, if there are any), so that the    *)
(*    es * c bytes of the blob are the first es * len bytes of the old ones, *)
(*    followed by zeros, and the result is 0. The code computes es * len     *)
(*    with s2n_mul_overflow and tests the address of the bytes to zero for   *)
(*    NULL; neither can fail here.                                           *)
(*                                                                           *)
(* The statement assumes the invariants of an array that the code needs: the *)
(* new capacity is at least len, and the len elements are in the blob        *)
(* (es * len is at most size). As for s2n_realloc, the allocator is          *)
(* abstract (utils/alloc_contract.ml), with alloc h (es * c) = (p,h1), and   *)
(* the blob is one that s2n-tls's allocation functions make (or is not       *)
(* growable); the allocator is then in state h after an error before the     *)
(* resize or an in-place resize, h or free h data after a release, h1 after  *)
(* a failed allocation, and h1 or free h1 data after a new block, with the   *)
(* live blocks as for s2n_realloc. It uses 48 bytes of stack for its frame   *)
(* and, below it, those of s2n_mul_overflow (16) and s2n_realloc (sk + 160), *)
(* all in the sk + 208 bytes below the stack pointer.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mul_overflow_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_spec.ml";;

(* The struct s2n_array, which offsets.ml does not list on its own (the      *)
(* values from the debug information of the build, by gen_offsets.py)        *)

install_layout [
  "s2n_array_size",32;
  "s2n_array__mem",0;
  "s2n_array__len",24;
  "s2n_array__element_size",28];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_array_enlarge"; "S2N_ERR_NULL"; "S2N_ERR_INTEGER_OVERFLOW";
   "S2N_ERR_ALLOC"; "S2N_ERR_RESIZE_STATIC_BLOB"; "s2n_array_size";
   "s2n_array__len"; "s2n_array__element_size"];;

let S2N_ARRAY_ENLARGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!array c data size allocated g len es v h cont p h1 pc returnaddress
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
     alloc h (val es * val c) = (p,h1) /\
     (bit 0 g
      ==> (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
          (~(data = word 0)
           ==> MEM (data,val allocated) (live h) /\
               ~(allocated = word 0) /\ val size <= val allocated)) /\
     (~(array = word 0)
      ==> val len <= val c /\ val es * val len <= val size) /\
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
     (~(array = word 0)
      ==> ALL (nonoverlapping (array,s2n_array_size)) regions /\
          ALL (nonoverlapping (array,s2n_array_size))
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
               read PC s = word(pc + s2n_array_enlarge) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = array /\ read W1 s = c /\
               read (memory :> bytes64 array) s = data /\
               read (memory :> bytes32(word_add array (word 8))) s = size /\
               read (memory :> bytes32(word_add array (word 12))) s =
               allocated /\
               read (memory :> bytes8(word_add array (word 16))) s = g /\
               read (memory :> bytes32
                      (word_add array (word s2n_array__len))) s = len /\
               read (memory :> bytes32
                      (word_add array (word s2n_array__element_size))) s =
               es /\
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
               (if array = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if 2 EXP 32 <= val es * val c then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW /\
                  heap_repr h s
                else if ~bit 0 g /\
                        ~(data = word 0 /\ size = word 0 /\
                          allocated = word 0)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_RESIZE_STATIC_BLOB /\
                  heap_repr h s
                else if val es * val c = 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes(array,24)) s = 0 /\
                  heap_repr (if data = word 0 then h else free h data) s /\
                  live (if data = word 0 then h else free h data) =
                  FILTER (\(q,m). ~(q = data)) (live h)
                else if val es * val c <= val allocated then
                  read X0 s = word 0 /\
                  heap_repr h s /\
                  read (memory :> bytes64 array) s = data /\
                  read (memory :> bytes32(word_add array (word 8))) s =
                  word(val es * val c) /\
                  read (memory :> bytes32(word_add array (word 12))) s =
                  allocated /\
                  read (memory :> bytes8(word_add array (word 16))) s = g /\
                  read (memory :> bytes(data,val es * val c)) s =
                  v MOD 2 EXP (8 * (val es * val len))
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64 array) s = data /\
                  read (memory :> bytes32(word_add array (word 8))) s = size /\
                  read (memory :> bytes32(word_add array (word 12))) s =
                  allocated /\
                  read (memory :> bytes8(word_add array (word 16))) s = g /\
                  read (memory :> bytes(data,val size)) s = v
                else
                  read X0 s = word 0 /\
                  heap_repr (if data = word 0 then h1 else free h1 data) s /\
                  live (if data = word 0 then h1 else free h1 data) =
                  CONS (p,val es * val c)
                       (FILTER (\(q,m). ~(q = data)) (live h)) /\
                  read (memory :> bytes64 array) s = p /\
                  read (memory :> bytes32(word_add array (word 8))) s =
                  word(val es * val c) /\
                  read (memory :> bytes32(word_add array (word 12))) s =
                  word(val es * val c) /\
                  bit 0 (read (memory :> bytes8(word_add array (word 16)))
                              s) /\
                  read (memory :> bytes(p,val es * val c)) s =
                  v MOD 2 EXP (8 * (val es * val len))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(array,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 208)),
                                      sk + 208)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_ARRAY_ENLARGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ARRAY_ENLARGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
