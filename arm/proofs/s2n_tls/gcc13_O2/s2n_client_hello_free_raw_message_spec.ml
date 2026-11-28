(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_hello_free_raw_message(client_hello) in the image: the release *)
(* of the raw message of the struct s2n_client_hello at client_hello, the    *)
(* struct s2n_blob at s2n_client_hello__raw_message (which is 0; data, size, *)
(* allocated and g are its data pointer, its size, its allocated size and    *)
(* the byte of its growable flag, as in s2n_free_spec.ml). If client_hello   *)
(* is NULL, the error S2N_ERR_NULL is reported and the result is -1.         *)
(* Otherwise the blob is zeroed and released by s2n_free (see                *)
(* s2n_free_spec.ml), and the data pointers of the blobs of the extensions   *)
(* (at s2n_client_hello__extensions__raw__data) and of the cipher suites (at *)
(* s2n_client_hello__cipher_suites__data), which point into the raw message, *)
(* become NULL; the result is 0. (The code returns -1 without clearing the   *)
(* pointers if s2n_free fails, which it does not for the blobs that the      *)
(* statement covers.)                                                        *)
(*                                                                           *)
(* The statement covers the raw messages that s2n-tls's allocation functions *)
(* make, as s2n_free_spec.ml does: with a NULL data pointer the size and the *)
(* allocated size are 0, and otherwise the blob is growable, its memory is   *)
(* the live block (data,allocated) of the allocator and the size is at most  *)
(* the allocated size. The function uses 32 bytes of stack for its frame     *)
(* and, below it, the stack of s2n_free (sk + 80 bytes).                     *)
(*                                                                           *)
(* The allocator is as in s2n_free_spec.ml: the state after the call is h'   *)
(* (free h data if a block is freed, otherwise h), and the live blocks of h' *)
(* keep their contents cont. The struct, the thread-local block and the      *)
(* stack are outside the owned regions; the frame includes the owned regions *)
(* (and the fields of the struct only if it is not NULL).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_hello_free_raw_message"; "s2n_client_hello_size";
   "s2n_client_hello__extensions__raw__data";
   "s2n_client_hello__cipher_suites__data"; "S2N_ERR_NULL"];;

let S2N_CLIENT_HELLO_FREE_RAW_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!client_hello data size allocated g h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     h' = (if ~(client_hello = word 0) /\ ~(data = word 0)
           then free h data else h) /\
     (~(client_hello = word 0)
      ==> (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
          (~(data = word 0)
           ==> bit 0 g /\ MEM (data,val allocated) (live h) /\
               val size <= val allocated)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word pc,libs2n_size; word(pc + got_free),8;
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
     (~(client_hello = word 0)
      ==> ALL (nonoverlapping (client_hello,s2n_client_hello_size))
           regions /\
          ALL (nonoverlapping (client_hello,s2n_client_hello_size))
           [word pc,libs2n_size; word(pc + got_free),8;
            word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 112)),sk + 112])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_free_raw_message) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = client_hello /\
               read (memory :> bytes64 client_hello) s = data /\
               read (memory :> bytes32(word_add client_hello (word 8))) s =
               size /\
               read (memory :> bytes32(word_add client_hello (word 12))) s =
               allocated /\
               read (memory :> bytes8(word_add client_hello (word 16))) s =
               g /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h'))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h') /\
               (if client_hello = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(client_hello,24)) s = 0 /\
                  read (memory :> bytes64(word_add client_hello
                         (word s2n_client_hello__extensions__raw__data))) s =
                  word 0 /\
                  read (memory :> bytes64(word_add client_hello
                         (word s2n_client_hello__cipher_suites__data))) s =
                  word 0 /\
                  (~(data = word 0)
                   ==> live h' = FILTER (\(q,n). ~(q = data)) (live h))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if client_hello = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]
            else MAYCHANGE [memory :> bytes(client_hello,24);
                            memory :> bytes(word_add client_hello
                              (word s2n_client_hello__extensions__raw__data),
                              8);
                            memory :> bytes(word_add client_hello
                              (word s2n_client_hello__cipher_suites__data),
                              8);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CLIENT_HELLO_FREE_RAW_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_HELLO_FREE_RAW_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
