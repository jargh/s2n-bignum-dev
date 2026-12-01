(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kem_recv_public_key(stuffer, kem_params) in the image: the reading of *)
(* the public key of a KEM from the struct s2n_stuffer at stuffer (as in     *)
(* s2n_stuffer_read_bytes_spec.ml: blob data bdata and size bsize, read and  *)
(* write cursors rc and wc) into the struct s2n_kem_params at kem_params     *)
(* (the KEM pointer kem at s2n_kem_params__kem, 0, and the struct s2n_blob   *)
(* of the public key at s2n_kem_params__public_key, 8), whose KEM has the    *)
(* 16-bit public key length pklen (at s2n_kem__public_key_length). The key   *)
(* is not checked here (this build does not call the library): its bytes    *)
(* are copied into a new block of the allocator.                             *)
(*                                                                           *)
(* For a NULL stuffer, kem_params or kem the error S2N_ERR_NULL is reported  *)
(* and the result is -1. Otherwise the blob of the public key gets pklen     *)
(* bytes with s2n_alloc (see s2n_alloc_spec.ml), with alloc h (val pklen) =  *)
(* (p,h1): for pklen = 0 the blob becomes empty (its 24 bytes 0), and then   *)
(* s2n_stuffer_read_bytes fails with S2N_ERR_NULL for its NULL data; if the  *)
(* allocation fails (p NULL) the error is S2N_ERR_ALLOC and the blob has its *)
(* data pointer, size, allocated size and flags byte 0; otherwise the blob   *)
(* is the growable blob of the new block (p,val pklen), and                  *)
(* s2n_stuffer_read_bytes copies the pklen bytes x at the read cursor into   *)
(* it and advances the read cursor (S2N_ERR_STUFFER_OUT_OF_DATA if fewer     *)
(* bytes are left, which leaves the block in place, and S2N_ERR_NULL for a  *)
(* NULL bdata, after the cursor has advanced); the result is then 0, and -1 *)
(* after an error.                                                           *)
(*                                                                           *)
(* The allocator is as in s2n_alloc_spec.ml: the live blocks of h keep their *)
(* contents cont, and the allocator is in state h, or in state h1 after a    *)
(* call of the allocation callback (pklen not 0), with the new block in      *)
(* front of the live blocks of h if p is not NULL. The structures, the bytes *)
(* of the stuffer, the stack and the thread-local block are apart from the   *)
(* owned regions. The statement assumes the invariants of a valid stuffer    *)
(* that s2n_stuffer_read_bytes needs. The function uses 48 bytes of stack    *)
(* for its frame and, below it, the stack of s2n_alloc (sk + 176 bytes) or   *)
(* of s2n_stuffer_read_bytes (64 bytes).                                     *)
(*                                                                           *)
(* The fields of the struct s2n_kem_params come from                         *)
(* s2n_kem_encapsulate_spec.ml.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_encapsulate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_kem_recv_public_key"; "s2n_alloc"; "s2n_stuffer_read_bytes";
   "s2n_kem__public_key_length"; "got_malloc"; "got_free"; "got_memset";
   "got_memmove"; "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb";
   "data_initialized"; "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL";
   "S2N_ERR_ALLOC"; "S2N_ERR_STUFFER_OUT_OF_DATA"];;

let () = assert (layout "s2n_kem_params__kem" = 0 &&
                 layout "s2n_kem_params__public_key" = 8 &&
                 layout "s2n_kem__public_key_length" = 14);;

let S2N_KEM_RECV_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer kem_params kem pklen bdata bsize rc wc x h cont p h1 pc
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
     alloc h (val pklen) = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 224)),sk + 224]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 224)),sk + 224))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(stuffer = word 0) /\ ~(kem_params = word 0)
      ==> ALL (nonoverlapping (kem_params,32)) regions /\
          ALL (nonoverlapping (kem_params,32))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 224)),sk + 224] /\
          (~(kem = word 0)
           ==> val rc <= val wc /\ val wc <= val bsize /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping
                     (word_add kem (word s2n_kem__public_key_length),2))
                regions /\
               ALL (nonoverlapping
                     (word_add kem (word s2n_kem__public_key_length),2))
                [word_add kem_params (word 8),24; tlsb,libs2n_tls_size;
                 word_sub stackpointer (word(sk + 224)),sk + 224] /\
               ALL (nonoverlapping (stuffer,40)) regions /\
               ALL (nonoverlapping (stuffer,40))
                [word pc,libs2n_size;
                 word(pc + libs2n_data),libs2n_data_size; ea,el;
                 tlsb,libs2n_tls_size;
                 word_sub stackpointer (word(sk + 224)),sk + 224;
                 kem_params,32; bdata,val bsize] /\
               ALL (nonoverlapping (bdata,val bsize)) regions /\
               ALL (nonoverlapping (bdata,val bsize))
                [tlsb,libs2n_tls_size;
                 word_sub stackpointer (word(sk + 224)),sk + 224;
                 kem_params,32]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_recv_public_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = kem_params /\
               (~(kem_params = word 0)
                ==> read (memory :> bytes64 kem_params) s = kem) /\
               (~(kem = word 0)
                ==> read (memory :> bytes16(word_add kem
                           (word s2n_kem__public_key_length))) s = pklen) /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes(word_add bdata (word(val rc)),val pklen))
                    s = x /\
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
               (if stuffer = word 0 \/ kem_params = word 0 \/ kem = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if pklen = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s /\
                  read (memory :> bytes(word_add kem_params (word 8),24)) s = 0
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64(word_add kem_params (word 8))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add kem_params (word 16))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add kem_params (word 20))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add kem_params (word 24))) s =
                  word 0
                else
                  heap_repr h1 s /\ live h1 = CONS (p,val pklen) (live h) /\
                  read (memory :> bytes64(word_add kem_params (word 8))) s =
                  p /\
                  read (memory :> bytes32(word_add kem_params (word 16))) s =
                  word_zx pklen /\
                  read (memory :> bytes32(word_add kem_params (word 20))) s =
                  word_zx pklen /\
                  bit 0 (read (memory :> bytes8(word_add kem_params (word 24)))
                              s) /\
                  (if val wc < val rc + val pklen then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_STUFFER_OUT_OF_DATA
                   else
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     word(val rc + val pklen) /\
                     (if bdata = word 0 then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL
                      else
                        read X0 s = word 0 /\
                        read (memory :> bytes(p,val pklen)) s = x))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if stuffer = word 0 \/ kem_params = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 224)),sk + 224)]
            else MAYCHANGE [memory :> bytes(word_add kem_params (word 8),24);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 224)),sk + 224)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_KEM_RECV_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_KEM_RECV_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
