(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_collect_client_hello(ch, stuffer) in the image: for the struct        *)
(* s2n_client_hello at ch, whose first 24 bytes are the struct s2n_blob of   *)
(* its raw message (cdata, csize, calloc and cg are its data pointer, size,  *)
(* allocated size and the byte of its growable flag, and v the contents of   *)
(* its size bytes), and the struct s2n_stuffer at stuffer (bdata and bsize   *)
(* the data pointer and size of its blob, rc and wc its read and write       *)
(* cursors), it copies the unread bytes of the stuffer, the m = wc - rc      *)
(* bytes at bdata + rc whose contents are x, into the raw message:           *)
(*                                                                           *)
(*  - a NULL ch or stuffer: the error S2N_ERR_NULL is reported and the       *)
(*    result is -1;                                                          *)
(*  - no unread bytes (wc = rc): the error S2N_ERR_BAD_MESSAGE is reported   *)
(*    and the result is -1;                                                  *)
(*  - otherwise s2n_realloc gives the blob m bytes (see s2n_realloc_spec.ml) *)
(*    and, if that succeeds, s2n_stuffer_read (see s2n_stuffer_read_spec.ml) *)
(*    copies the m bytes to the data of the blob and advances the read       *)
(*    cursor to wc; the result is 0 if both succeed and -1 otherwise. So: a  *)
(*    blob that is not growable and not empty gives the error                *)
(*    S2N_ERR_RESIZE_STATIC_BLOB; for m at most calloc the size of the blob  *)
(*    becomes m in place; otherwise a block of m bytes is asked for from the *)
(*    allocation callback, and either it fails, the callback has reported    *)
(*    S2N_ERR_ALLOC and the blob is unchanged, or the blob becomes the       *)
(*    growable blob of the new block (p,val m), with size and allocated m    *)
(*    (and the old memory, if any, is zeroed and released). After a          *)
(*    successful resize the first m bytes of the data are x.                 *)
(*                                                                           *)
(* The statement covers the blobs and stuffers that s2n-tls's allocation     *)
(* functions make: the blob is as in s2n_realloc_spec.ml (a growable blob    *)
(* with a NULL data pointer has size and allocated 0, one with a data        *)
(* pointer owns the live block (data,allocated), with allocated not 0 and    *)
(* size at most allocated), and the stuffer, if it has unread bytes, has     *)
(* rc <= wc <= bsize and its bytes in a live block other than the blob's;    *)
(* its data do not wrap around the end of the address space. cont gives the  *)
(* contents of the live blocks other than the blob's, which keep them. With  *)
(* alloc h (val m) = (p,h1), the allocator is in state h after an error      *)
(* before s2n_realloc or an in-place resize, and otherwise as after          *)
(* s2n_realloc.                                                              *)
(*                                                                           *)
(* It uses 32 bytes of stack for its frame and, below it, the stack of       *)
(* s2n_realloc (sk + 160 bytes) or of s2n_stuffer_read (64 bytes). The frame *)
(* has the blob of ch, the read cursor of the stuffer and the data that the  *)
(* allocator owns only on the paths that call s2n_realloc.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_collect_client_hello"; "S2N_ERR_NULL"; "S2N_ERR_BAD_MESSAGE";
   "S2N_ERR_RESIZE_STATIC_BLOB"; "S2N_ERR_ALLOC"];;

let S2N_COLLECT_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ch stuffer cdata csize calloc cg v bdata bsize rc wc x h cont p h1 pc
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
     alloc h (val(word_sub wc rc)) = (p,h1) /\
     (bit 0 cg
      ==> (cdata = word 0 ==> csize = word 0 /\ calloc = word 0) /\
          (~(cdata = word 0)
           ==> MEM (cdata,val calloc) (live h) /\
               ~(calloc = word 0) /\ val csize <= val calloc)) /\
     (~(ch = word 0) /\ ~(stuffer = word 0) /\ ~(wc = rc)
      ==> val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          EX (contained (bdata,val bsize))
             (FILTER (\(q,m). ~(q = cdata)) (live h))) /\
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
     (~(ch = word 0) /\ ~(stuffer = word 0)
      ==> ALL (nonoverlapping (ch,24)) regions /\
          ALL (nonoverlapping (stuffer,40)) regions /\
          ALLPAIRS nonoverlapping [ch,24; stuffer,40]
           [word pc,libs2n_size; word(pc + got_malloc),8;
            word(pc + got_free),8; word(pc + got_memset),8;
            word(pc + got_memmove),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_malloc_cb),8;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 192)),sk + 192] /\
          nonoverlapping (ch,24) (stuffer,40))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_collect_client_hello) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ch /\ read X1 s = stuffer /\
               read (memory :> bytes64 ch) s = cdata /\
               read (memory :> bytes32(word_add ch (word 8))) s = csize /\
               read (memory :> bytes32(word_add ch (word 12))) s = calloc /\
               read (memory :> bytes8(word_add ch (word 16))) s = cg /\
               read (memory :> bytes(cdata,val csize)) s = v /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes(word_add bdata (word(val rc)),
                                     val(word_sub wc rc))) s = x /\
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
                   (FILTER (\(q,m). ~(q = cdata)) (live h)))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,m). ~(q = cdata)) (live h)) /\
               (if ch = word 0 \/ stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if wc = rc then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE /\
                  heap_repr h s
                else if ~bit 0 cg /\
                        ~(cdata = word 0 /\ csize = word 0 /\
                          calloc = word 0)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_RESIZE_STATIC_BLOB /\
                  heap_repr h s
                else if val(word_sub wc rc) <= val calloc then
                  read X0 s = word 0 /\
                  heap_repr h s /\
                  read (memory :> bytes64 ch) s = cdata /\
                  read (memory :> bytes32(word_add ch (word 8))) s =
                  word_sub wc rc /\
                  read (memory :> bytes32(word_add ch (word 12))) s = calloc /\
                  read (memory :> bytes8(word_add ch (word 16))) s = cg /\
                  read (memory :> bytes(cdata,val(word_sub wc rc))) s = x /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s = wc
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64 ch) s = cdata /\
                  read (memory :> bytes32(word_add ch (word 8))) s = csize /\
                  read (memory :> bytes32(word_add ch (word 12))) s = calloc /\
                  read (memory :> bytes8(word_add ch (word 16))) s = cg /\
                  read (memory :> bytes(cdata,val csize)) s = v
                else
                  read X0 s = word 0 /\
                  heap_repr (if cdata = word 0 then h1 else free h1 cdata) s /\
                  live (if cdata = word 0 then h1 else free h1 cdata) =
                  CONS (p,val(word_sub wc rc))
                       (FILTER (\(q,m). ~(q = cdata)) (live h)) /\
                  read (memory :> bytes64 ch) s = p /\
                  read (memory :> bytes32(word_add ch (word 8))) s =
                  word_sub wc rc /\
                  read (memory :> bytes32(word_add ch (word 12))) s =
                  word_sub wc rc /\
                  bit 0 (read (memory :> bytes8(word_add ch (word 16))) s) /\
                  read (memory :> bytes(p,val(word_sub wc rc))) s = x /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  wc))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if ch = word 0 \/ stuffer = word 0 \/ wc = rc
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 192)),sk + 192)]
            else MAYCHANGE [memory :> bytes(ch,24);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 192)),sk + 192)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_COLLECT_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_COLLECT_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
