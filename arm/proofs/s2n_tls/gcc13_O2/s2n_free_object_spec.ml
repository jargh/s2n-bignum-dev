(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_free_object(pdata, size) in the image: the release of an object of    *)
(* the 32-bit size size whose address is the pointer data at pdata. If pdata *)
(* is NULL, the error S2N_ERR_NULL is reported and the result is -1. If data *)
(* is NULL, nothing is done and the result is 0. Otherwise, if s2n-tls is    *)
(* not initialized (the byte ini at data_initialized is 0), the error        *)
(* S2N_ERR_NOT_INITIALIZED is reported and the result is -1. Otherwise the   *)
(* pointer at pdata becomes NULL, and the object is released through a blob  *)
(* in the frame (data pointer data, size and allocated size size, growable): *)
(* s2n_blob_zero zeroes its size bytes and s2n_free_without_wipe frees the   *)
(* block, and the result is 0.                                               *)
(*                                                                           *)
(* The statement covers the objects that s2n-tls's allocation functions      *)
(* make: data is the live block (data,size) of the allocator, so neither     *)
(* callee fails (the code returns -1 if s2n_free_without_wipe fails, and the *)
(* result of s2n_blob_zero otherwise). It assumes that the byte ini is 0 or  *)
(* 1 (the callee requires 1). The function uses 64 bytes of stack for its    *)
(* frame and, below it, the stack of s2n_blob_zero (16 bytes) or that of     *)
(* s2n_free_without_wipe (sk + 48 bytes); the stack must not contain the     *)
(* address 0, as the callees test the address of the blob for NULL.          *)
(*                                                                           *)
(* The allocator is as in s2n_free_without_wipe_spec.ml: the state after the *)
(* call is h' (free h data if the block is freed, otherwise h), and the live *)
(* blocks of h' keep their contents cont. The pointer at pdata, the          *)
(* thread-local block and the stack are outside the owned regions.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_without_wipe_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_free_object"; "data_initialized"; "S2N_ERR_NULL";
   "S2N_ERR_NOT_INITIALIZED"];;

let S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pdata size data ini h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     (ini = word 0 \/ ini = word 1) /\
     h' = (if ~(pdata = word 0) /\ ~(data = word 0) /\ ini = word 1
           then free h data else h) /\
     (~(pdata = word 0) /\ ~(data = word 0) /\ ini = word 1
      ==> MEM (data,val size) (live h)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word 0,1; word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el] /\
     (~(pdata = word 0)
      ==> ALL (nonoverlapping (pdata,8)) regions /\
          ALL (nonoverlapping (pdata,8))
           [word pc,libs2n_size; word(pc + got_free),8;
            word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 112)),sk + 112])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free_object) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pdata /\ read W1 s = size /\
               (~(pdata = word 0)
                ==> read (memory :> bytes64 pdata) s = data) /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s = ini /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h'))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h') /\
               (if pdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if data = word 0 then
                  read X0 s = word 0
                else if ini = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NOT_INITIALIZED
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 pdata) s = word 0 /\
                  live h' = FILTER (\(q,n). ~(q = data)) (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if pdata = word 0 \/ ~(data = word 0) /\ ini = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]
            else if data = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]
            else MAYCHANGE [memory :> bytes(pdata,8);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
