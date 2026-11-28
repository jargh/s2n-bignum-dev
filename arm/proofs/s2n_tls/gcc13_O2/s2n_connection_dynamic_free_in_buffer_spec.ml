(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_dynamic_free_in_buffer(conn) in the image: the release of  *)
(* the memory of the input buffer of the struct s2n_connection at conn, the  *)
(* struct s2n_stuffer at s2n_connection__buffer_in (1672; stuffer below,     *)
(* with the fields of its blob data, size, allocated and the byte g of its   *)
(* growable flag, its read and write cursors rc and wc, and fl the byte of   *)
(* its flags, as in s2n_stuffer_free_without_wipe_spec.ml), when the         *)
(* connection uses dynamic buffers and the buffer has been read. If conn is  *)
(* NULL, the error S2N_ERR_NULL is reported and the result is -1. Nothing is *)
(* done and the result is 0 if the flag dynamic_buffers of the connection is *)
(* clear (bit 7 of the byte at s2n_connection__dynamic_buffers, which is 1:  *)
(* bit 15 of the 32-bit word w at conn), or if the stuffer is not consumed,  *)
(* as s2n_stuffer_is_consumed_spec.ml says (rc is not wc, or it is tainted). *)
(* Otherwise the stuffer is released by s2n_stuffer_free_without_wipe (see   *)
(* its spec: the memory of a growable blob is freed without being zeroed;    *)
(* for an alloced stuffer whose blob is static and not empty it fails with   *)
(* S2N_ERR_FREE_STATIC_BLOB, and the result is then -1), and it is made an   *)
(* empty growable stuffer again by s2n_stuffer_growable_alloc(stuffer, 0),   *)
(* which allocates nothing and cannot fail: its blob and cursors are 0 and   *)
(* its flags byte is 3 (alloced and growable); the result is 0.              *)
(*                                                                           *)
(* The function uses 32 bytes of stack for its frame and, below it, the      *)
(* stack of s2n_stuffer_free_without_wipe (sk + 80 bytes) or that of         *)
(* s2n_stuffer_growable_alloc (sk + 240 bytes). The allocator and the        *)
(* conditions on it are as in s2n_stuffer_free_without_wipe_spec.ml and      *)
(* s2n_stuffer_growable_alloc_spec.ml (whose malloc contract the statement   *)
(* needs, although malloc is not called): the state after the call is h'     *)
(* (free h data if a block is freed, otherwise h), and the live blocks of h' *)
(* keep their contents cont. The stuffer, the thread-local block and the     *)
(* stack are outside the owned regions, and, as the callees test them for    *)
(* NULL, the stuffer and the stack do not contain the address 0; the word at *)
(* conn is read after the frame is stored.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_is_consumed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_free_without_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_growable_alloc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_dynamic_free_in_buffer"; "s2n_connection__buffer_in";
   "S2N_ERR_NULL"; "S2N_ERR_FREE_STATIC_BLOB"];;

let S2N_CONNECTION_DYNAMIC_FREE_IN_BUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stuffer w data size allocated g rc wc fl h cont h' pc returnaddress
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
     word_add conn (word s2n_connection__buffer_in) = stuffer /\
     h' = (if ~(conn = word 0) /\ bit 15 w /\ rc = wc /\ ~bit 2 fl /\
              bit 0 fl /\ bit 0 g /\ ~(data = word 0)
           then free h data else h) /\
     (~(conn = word 0) /\ bit 15 w /\ rc = wc /\ ~bit 2 fl /\
      bit 0 fl /\ bit 0 g /\ ~(data = word 0)
      ==> ?n. MEM (data,n) (live h)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_free),8; word(pc + got_memset),8;
       word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_malloc_cb),8;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 272)),sk + 272]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 272)),sk + 272))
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
     (~(conn = word 0)
      ==> nonoverlapping (conn,4)
           (word_sub stackpointer (word(sk + 272)),sk + 272) /\
          ALL (nonoverlapping (stuffer,40)) regions /\
          ALL (nonoverlapping (stuffer,40))
           [word 0,1; word pc,libs2n_size; word(pc + got_malloc),8;
            word(pc + got_free),8; word(pc + got_memset),8;
            word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_malloc_cb),8;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 272)),sk + 272])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_dynamic_free_in_buffer) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = w /\
                    read (memory :> bytes64 stuffer) s = data /\
                    read (memory :> bytes32(word_add stuffer (word 8))) s =
                    size /\
                    read (memory :> bytes32(word_add stuffer (word 12))) s =
                    allocated /\
                    read (memory :> bytes8(word_add stuffer (word 16))) s =
                    g /\
                    read (memory :> bytes32(word_add stuffer (word 24))) s =
                    rc /\
                    read (memory :> bytes32(word_add stuffer (word 28))) s =
                    wc /\
                    read (memory :> bytes8(word_add stuffer (word 36))) s =
                    fl) /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h'))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h') /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~bit 15 w \/ ~(rc = wc) \/ bit 2 fl then
                  read X0 s = word 0
                else if bit 0 fl /\ ~bit 0 g /\
                        ~(data = word 0 /\ size = word 0 /\
                          allocated = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_FREE_STATIC_BLOB
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 stuffer) s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 8))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 12))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add stuffer (word 16))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word 3 /\
                  (bit 0 fl /\ bit 0 g /\ ~(data = word 0)
                   ==> live h' = FILTER (\(q,n). ~(q = data)) (live h))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 272)),sk + 272)]
            else if ~bit 15 w \/ ~(rc = wc) \/ bit 2 fl
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 272)),sk + 272)]
            else MAYCHANGE [memory :> bytes(stuffer,40);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 272)),sk + 272)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CONNECTION_DYNAMIC_FREE_IN_BUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_DYNAMIC_FREE_IN_BUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
